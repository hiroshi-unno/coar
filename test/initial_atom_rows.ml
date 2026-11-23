(* Does the mixed-sort selection's offer of further initial rows keep its
   contract?

   A strategy-synthesis refinement that is a pure existential over integer and
   real keys together is solved by constants read off one Z3 model.  A key
   with no argument is the side's choice of an initial state, and where the
   formula only excludes some values the model sets such a key to whatever the
   solver completes it with, so whether the initial state sits on a boundary
   the game tests (a flag equal to 1) is a draw.  With rows requested, the
   selection also returns, for each atom over those keys' results, one more
   model in which the atom takes the other truth value than in the first
   model, every key with arguments kept at its first value.

   Checked on hand-built problems of the shape the solver produces

     not C_1(s_1) \/ ... \/ not C_n(s_n) \/ (phi /\ K_1(.., r_1) /\ ...)

   (each universal defined by a nullary constant, every unknown of kind FN):
   - without rows requested, none is returned;
   - every row maps exactly the keys with no argument and the constants
     defining the universals (which move with it), holds a value tuple
     different from the first solution's and from every other row's, and the
     first solution with the row substituted is valid (the solver's own Z3
     check, repeated here);
   - coverage: every atom over the keys' results that is satisfiable together
     with phi (and the first values of the keys with arguments) is true at the
     first solution's values or at some row's -- the property the offer
     exists for -- while an atom phi excludes is true at none;
   - a problem with no key without arguments gets no row.

   The problems are built directly because the shape is produced several
   stages inside a strategy-synthesis run and no input states it. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s
let ivar s = Term.mk_var (tv s) T_int.SInt
let rvar s = Term.mk_var (tv s) T_real.SReal
let int n = T_int.mk_int (Z.of_int n)
let real q = T_real.mk_real (Q.of_string q)

(* A problem of one formula over the universals [vars] (name, sort), each
   defined by a constant [C_name]; [keys] are (key, arguments, result
   universal), applied positively under [phi]. *)
let problem ~vars ~phi ~keys =
  let lsort = function
    | `Int -> Logic.IntTerm.SInt
    | `Real -> Logic.RealTerm.SReal
  in
  let osort s = Logic.ExtTerm.to_old_sort (lsort s) in
  let sort_of v = List.Assoc.find_exn vars v ~equal:String.equal in
  let skolem_lits =
    List.map vars ~f:(fun (s, so) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv ("C_" ^ s)) [ osort so ]
             [ Term.mk_var (tv s) (osort so) ])
  in
  let key_atoms =
    List.map keys ~f:(fun (k, args, r) ->
        let ts = args @ [ Term.mk_var (tv r) (osort (sort_of r)) ] in
        Formula.mk_atom
        @@ Atom.mk_pvar_app (pv k)
             (List.map ts ~f:Term.sort_of)
             ts)
  in
  let body = Formula.or_of (skolem_lits @ [ Formula.and_of (phi :: key_atoms) ]) in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vars ~f:(fun (s, so) -> (tv s, lsort so)))
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map vars ~f:(fun (s, so) ->
           (tv ("C_" ^ s), Logic.Sort.mk_fun [ lsort so; Logic.BoolTerm.SBool ]))
      @ List.map keys ~f:(fun (k, args, r) ->
          ( tv k,
            Logic.Sort.mk_fun
              (List.map args ~f:(fun a ->
                   Logic.ExtTerm.of_old_sort (Term.sort_of a))
              @ [ lsort (sort_of r); Logic.BoolTerm.SBool ]) )))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  let params = PCSP.Params.make ~kind_map senv in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas ~params
       (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body))

(* the check the solver makes before it uses a solution *)
let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi =
        Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
        @@ Logic.ExtTerm.subst sol phi
      in
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
          (LogicOld.get_fenv ()) phi
      with
      | `Valid -> true
      | _ -> false)

(* the constant [c] of a constant function [fun .. y -> y = c] *)
let const_of f =
  let params, body = Logic.Term.let_lam f in
  match
    Logic.ExtTerm.to_old_fml Map.Poly.empty
      (Map.Poly.of_alist_exn params)
      body
  with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ _; c ], _), _) -> c
  | phi -> failwith ("not a constant function: " ^ Formula.str_of phi)

(* is [atom] true when each result universal [r] takes the value of the key
   defining it in [sol]?  [results] pairs each key with its result. *)
let true_at ~results sol atom =
  let sub =
    Map.Poly.of_alist_exn
      (List.filter_map results ~f:(fun (k, r) ->
           Option.map (Map.Poly.find sol (tv k)) ~f:(fun f -> (tv r, const_of f))))
  in
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
      (LogicOld.get_fenv ())
      (Formula.subst sub atom)
  with
  | `Valid -> true
  | _ -> false

let solve ?(atom_rows = 0) pfwcsp =
  let rows_out = ref [] in
  let sol, _, _ =
    MuStrat.Solver.SkolemTerms.solve ~mixed_sorts:true ~atom_rows ~rows_out
      pfwcsp
  in
  (sol, !rows_out)

let case name ~nullary ~results ~satisfiable ~excluded pfwcsp =
  match solve pfwcsp, solve ~atom_rows:8 pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | (_, rows0), (sol, rows) ->
      if List.is_empty rows0 then pass (name ^ ": no row without the request")
      else fail (name ^ ": rows without the request");
      if valid pfwcsp sol then pass (name ^ ": the first solution is valid")
      else fail (name ^ ": the first solution is not valid");
      let key_set =
        Set.Poly.of_list
          (List.map nullary ~f:tv
          @ List.filter_map (Map.Poly.keys sol) ~f:(fun k ->
              if String.is_prefix (Ident.name_of_tvar k) ~prefix:"C_" then
                Some k
              else None))
      in
      let tuple s =
        List.map nullary ~f:(fun k ->
            Term.str_of (const_of (Map.Poly.find_exn s (tv k))))
      in
      let merged row =
        Map.Poly.fold row ~init:sol ~f:(fun ~key ~data s ->
            Map.Poly.set s ~key ~data)
      in
      List.iteri rows ~f:(fun i row ->
          if Set.equal (Map.Poly.key_set row) key_set then
            pass
              (sprintf
                 "%s: row %d maps exactly the keys with no argument and the \
                  constants"
                 name i)
          else fail (sprintf "%s: row %d maps other keys" name i);
          if valid pfwcsp (merged row) then
            pass (sprintf "%s: row %d is valid" name i)
          else fail (sprintf "%s: row %d is not valid" name i));
      let tuples = tuple sol :: List.map rows ~f:(fun r -> tuple (merged r)) in
      if
        List.contains_dup tuples ~compare:(List.compare String.compare)
      then fail (sprintf "%s: two rows hold the same values" name)
      else pass (sprintf "%s: %d row(s), all value tuples distinct" name (List.length rows));
      let all = sol :: List.map rows ~f:merged in
      List.iter satisfiable ~f:(fun (what, atom) ->
          if List.exists all ~f:(fun s -> true_at ~results s atom) then
            pass (sprintf "%s: %s holds at some row" name what)
          else fail (sprintf "%s: %s holds at no row" name what));
      List.iter excluded ~f:(fun (what, atom) ->
          if List.exists all ~f:(fun s -> true_at ~results s atom) then
            fail (sprintf "%s: the excluded %s holds at a row" name what)
          else pass (sprintf "%s: the excluded %s holds at no row" name what))

let () =
  let eq1 v = Formula.eq (ivar v) (int 1) in
  (* Four flags, a selector and an energy, the shape of a warehouse game's
     initial state: the formula excludes two flags at 1 together and a flag
     at 1 with a low energy, so each single flag at 1 is allowed and the
     first model need not take any.  Seven atoms over the results, under the
     cap of eight rows. *)
  let flags = [ "h0"; "h1"; "h2"; "h3" ] in
  let vars = List.map flags ~f:(fun f -> (f, `Int)) @ [ ("sel", `Int); ("e", `Real) ] in
  let phi =
    Formula.and_of
      ([
         Formula.geq (rvar "e") (real "0");
         Formula.mk_neg (Formula.and_of [ eq1 "h0"; eq1 "h1" ]);
         (* an atom over a key's result, never true *)
         Formula.or_of [ Formula.mk_neg (Formula.eq (ivar "sel") (int 7)); Formula.mk_false () ];
       ]
      @ [
          Formula.or_of
            (List.map flags ~f:(fun f -> Formula.mk_neg (eq1 f))
            @ [ Formula.geq (rvar "e") (real "1") ]);
        ])
  in
  let nullary = List.map vars ~f:(fun (v, _) -> "K_" ^ v) in
  let keys = List.map vars ~f:(fun (v, _) -> ("K_" ^ v, [], v)) in
  let results = List.map vars ~f:(fun (v, _) -> ("K_" ^ v, v)) in
  case "six initial keys" ~nullary ~results
    ~satisfiable:
      (List.map flags ~f:(fun f -> (f ^ " = 1", eq1 f))
      @ [ ("e >= 1", Formula.geq (rvar "e") (real "1")) ])
    ~excluded:[ ("sel = 7", Formula.eq (ivar "sel") (int 7)) ]
    (problem ~vars ~phi ~keys);
  (* A key with an argument beside two initial keys: the rows keep it at its
     first value and vary the initial keys only. *)
  let vars2 = [ ("a", `Int); ("b", `Int); ("x", `Real); ("y", `Real) ] in
  let phi2 =
    Formula.and_of
      [
        Formula.geq (ivar "a") (int 0);
        Formula.geq (ivar "b") (int 0);
        Formula.or_of [ Formula.mk_neg (eq1 "a"); Formula.mk_neg (eq1 "b") ];
        Formula.geq (rvar "y") (rvar "x");
      ]
  in
  case "initial keys beside a key with an argument"
    ~nullary:[ "K_a"; "K_b" ]
    ~results:[ ("K_a", "a"); ("K_b", "b") ]
    ~satisfiable:[ ("a = 1", eq1 "a"); ("b = 1", eq1 "b") ]
    ~excluded:[ ("a = 1 /\\ b = 1", Formula.and_of [ eq1 "a"; eq1 "b" ]) ]
    (problem ~vars:vars2 ~phi:phi2
       ~keys:
         [ ("K_a", [], "a"); ("K_b", [], "b"); ("K_y", [ rvar "x" ], "y") ]);
  (* No key without arguments: nothing to offer. *)
  (match
     solve ~atom_rows:8
       (problem
          ~vars:[ ("p", `Int); ("q", `Real) ]
          ~phi:
            (Formula.and_of
               [ Formula.geq (ivar "p") (int 0); Formula.geq (rvar "q") (real "0") ])
          ~keys:[ ("K_q", [ ivar "p" ], "q") ])
   with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail ("no key without arguments: no solution (" ^ reason ^ ")")
  | _, [] -> pass "no key without arguments: no row"
  | _, _ -> fail "no key without arguments: a row");
  printf "SUMMARY %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
