(* Does the preprocessing reduction [drop_constant_args]
 * ([DimReducer.constant_args], [rewrite_constant_args],
 * [drop_constant_args]) drop exactly the arguments of an ordinary unknown it
 * may, and is the reduced problem equisatisfiable with the original under the
 * read-back [P(r, x) := P'(r) /\ x = c]?
 *
 * An argument [k] of [P] may go when every clause with [P] in its head has it
 * as its only head atom and, after the clause's own definitions [x = t], the
 * head's argument [k] is one closed constant [c] (the same at every such
 * head, at least one head of this kind) or a copy of argument [k] of an
 * occurrence of [P] in the same body.  Checked on hand cases: a constant fixed
 * by the fact and passed on by the step is dropped (through a definition
 * too); a constant that differs between facts, a step that changes the
 * argument, an occurrence in a pure part, a second head atom and no fact at
 * all keep it.  And the two directions of the equisatisfiability, asked of
 * Z3 clause by clause on integer examples: with [P := P' /\ x = c] each
 * original clause is equivalent to its reduced one, and with [P' := S(., c)]
 * each original clause implies its reduced one, for several [S]; a wrong drop
 * (an argument the step changes) fails the first test.  On
 * [benchmarks/upstream/chc-comp19/lia-lin-arr/chc-lia-lin-arr-0016.smt2] (run from the repository root)
 * the whole pass drops [defval] and [fixval] (positions 3 and 4) and records
 * the definition, and does nothing when the unknown is given another kind.
 *
 * With file arguments it is a census instead: each file is preprocessed with
 * [config/pcsat/preprocessor/enable.json] and the pass switched on, and one
 * line per file says which positions of which unknowns the pass dropped (the
 * predicate elimination before it may ask Z3; no synthesis runs).
 *
 * Build and run with
 *   dune build test/drop_constant_args.exe && ./_build/default/test/drop_constant_args.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext
module DR = Preprocessing.DimReducer.Make ((val Common.Debug.Config.disable))

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt
let ci n = T_int.mk_int (Z.of_int n)
let pv = Ident.Pvar "P"
let qv = Ident.Pvar "Q"
let sorts = [ T_int.SInt; T_int.SInt; T_int.SInt ]
let app ts = Atom.mk_pvar_app pv sorts ts
let qapp ts = Atom.mk_pvar_app qv [ T_int.SInt ] ts
let neq a b = Formula.mk_atom (T_bool.mk_neq a b)
let gt a b = Formula.mk_atom (T_int.mk_gt a b)
let ordpvs = Set.Poly.of_list [ pv; qv ]
let add a b = T_int.mk_add a b

(* clause [ns => ps \/ phi], built from lists *)
let cl ps ns phi = (Set.Poly.of_list ps, Set.Poly.of_list ns, Formula.or_of phi)

(* the fact: a > 0, i = 1, d = 0 => P(a, i, d) *)
let fact =
  cl [ app [ vi "a"; vi "i"; vi "d" ] ] []
    [ Formula.mk_neg (gt (vi "a") (ci 0)); neq (vi "i") (ci 1); neq (vi "d") (ci 0) ]

(* the step: P(a, i, d), i' = i + 1, a' = a + d => P(a', i', d) *)
let step =
  cl
    [ app [ vi "a'"; vi "i'"; vi "d" ] ]
    [ app [ vi "a"; vi "i"; vi "d" ] ]
    [ neq (vi "i'") (add (vi "i") (ci 1)); neq (vi "a'") (add (vi "a") (vi "d")) ]

(* the goal: P(a, i, d) => a > i - 5 *)
let goal = cl [] [ app [ vi "a"; vi "i"; vi "d" ] ] [ gt (vi "a") (vi "i") ]

let dropped cls =
  match Map.Poly.find (DR.constant_args ordpvs cls) pv with
  | None -> []
  | Some ks -> List.map ks ~f:(fun (k, c) -> (k, Term.str_of c))

let show l =
  String.concat ~sep:","
    (List.map l ~f:(fun (k, c) -> sprintf "%d=%s" k c))

let expect name cls want =
  let got = dropped cls in
  check
    (sprintf "%s (dropped: %s)" name (show got))
    (List.equal Int.equal (List.map got ~f:fst) want)

(* Scope controls also run alone, without integration or corpus work. *)
let scope_controls () =
  let x = Ident.Tvar "constant_scope_x" and y = Ident.Tvar "constant_scope_y" in
  let xi = Term.mk_var x T_int.SInt and yi = Term.mk_var y T_int.SInt in
  let fx = Term.mk_fvar_app x [T_int.SInt] T_int.SInt [ci 0] in
  let fy = Term.mk_fvar_app y [T_int.SInt] T_int.SInt [ci 0] in
  let fact = cl [app [vi "constant_scope_a"; ci 0; vi "constant_scope_r"]] [] [] in
  let step = cl [app [vi "constant_scope_a"; fy; vi "constant_scope_r"]]
    [app [vi "constant_scope_a"; fx; vi "constant_scope_r"]] [neq xi yi] in
  check "scalar equality does not preserve independent function arguments"
    (not (List.mem (List.map (dropped [fact;step]) ~f:fst) 1 ~equal:Int.equal));
  let bp = Ident.Pvar "constant_scope_bool" in
  let b = Ident.Pvar "constant_scope_alias" in
  let alias = Term.mk_fsym_app
    (T_bool.Formula (Formula.mk_atom (Atom.mk_pvar_app b [] []))) [] in
  let ss = [T_bool.SBool; T_int.SInt] in
  let cls = [cl [Atom.mk_pvar_app bp ss [alias;vi "constant_scope_r"]] [] []] in
  check "Boolean alias head is not a closed constant"
    (Map.Poly.is_empty (DR.constant_args (Set.Poly.singleton bp) cls));
  let value = T_bool.mk_if_then_else alias (ci 0) (ci 1) in
  check "arithmetic pin cannot close over a free Boolean alias"
    (not (Map.Poly.mem (DR.constant_pins (neq xi value)) x));
  check "literal arithmetic pin remains available"
    (Map.Poly.mem (DR.constant_pins (neq xi (ci 1))) x)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    scope_controls ();
    printf "drop_constant_args scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

let hand_cases () =
  expect "constant in the fact, copied by the step: dropped" [ fact; step; goal ]
    [ 2 ];
  (* the head argument is a closed term directly *)
  let fact' =
    cl [ app [ vi "a"; ci 1; ci 0 ] ] [] [ Formula.mk_neg (gt (vi "a") (ci 0)) ]
  in
  expect "a literal head argument counts as the constant" [ fact'; step; goal ]
    [ 2 ];
  (* the step copies through a definition d' = d *)
  let step2 =
    cl
      [ app [ vi "a'"; vi "i'"; vi "d'" ] ]
      [ app [ vi "a"; vi "i"; vi "d" ] ]
      [
        neq (vi "i'") (add (vi "i") (ci 1));
        neq (vi "a'") (add (vi "a") (vi "d"));
        neq (vi "d'") (vi "d");
      ]
  in
  expect "a copy through a definition is followed" [ fact; step2; goal ] [ 2 ];
  (* the arithmetic normal form writes the fact's d = 10 as 0 != 10 - d *)
  let fact10 =
    cl [ app [ vi "a"; vi "i"; vi "d" ] ] []
      [ neq (vi "i") (ci 1); neq (ci 0) (T_int.mk_sub (ci 10) (vi "d")) ]
  in
  check
    (sprintf "a premise 0 != 10 - d pins d to 10 (dropped: %s)"
       (show (dropped [ fact10; step; goal ])))
    Stdlib.(dropped [ fact10; step; goal ] = [ (2, "10") ]);
  check "pins 10 and 0 disagree: kept"
    (List.is_empty (dropped [ fact; fact10; step; goal ]));
  let fact1 =
    cl [ app [ vi "a"; vi "i"; vi "d" ] ] []
      [ neq (vi "i") (ci 1); neq (vi "d") (ci 1) ]
  in
  expect "a constant that differs between facts is kept"
    [ fact; fact1; step; goal ] [];
  let step3 =
    cl
      [ app [ vi "a"; vi "i"; vi "d'" ] ]
      [ app [ vi "a"; vi "i"; vi "d" ] ]
      [ neq (vi "d'") (add (vi "d") (ci 1)) ]
  in
  expect "a step changing the argument keeps it" [ fact; step; step3; goal ] [];
  let pure =
    ( Set.Poly.empty,
      Set.Poly.empty,
      Formula.mk_atom (app [ vi "a"; vi "i"; ci 0 ]) )
  in
  expect "an occurrence in a pure part keeps every argument"
    [ fact; step; goal; pure ] [];
  let two_heads =
    cl [ app [ vi "a"; vi "i"; vi "d" ]; qapp [ vi "a" ] ] []
      [ neq (vi "d") (ci 0) ]
  in
  expect "a second head atom keeps every argument" [ fact; step; two_heads ] [];
  expect "no fact: nothing is dropped" [ step; goal ] [];
  check "another kind (not among the ordinary unknowns) is left alone"
    (Map.Poly.is_empty
       (DR.constant_args (Set.Poly.singleton qv) [ fact; step; goal ]));
  (* a step whose head copies a second body occurrence's argument *)
  let join =
    cl
      [ app [ vi "a"; vi "i"; vi "e" ] ]
      [ app [ vi "a"; vi "i"; vi "d" ]; app [ vi "b"; vi "j"; vi "e" ] ]
      []
  in
  expect "a copy of any body occurrence of the unknown counts"
    [ fact; step; join; goal ] [ 2 ];
  (* the rewrite: the body occurrence gains the premise d = 0 *)
  let q = Ident.Pvar "P'" in
  let e = Map.Poly.singleton pv (q, [ (2, ci 0) ]) in
  let ps, ns, phi = DR.rewrite_constant_args e step in
  check "the rewrite drops the argument in head and body"
    (Set.for_all (Set.union ps ns) ~f:(function
      | Atom.App (Predicate.Var (q', ss), ts, _) ->
          Stdlib.(q' = q) && List.length ts = 2 && List.length ss = 2
      | _ -> false));
  check "the rewrite adds the premise d = 0 to the body"
    (List.exists (Formula.disjuncts_list_of phi) ~f:(fun d ->
         Stdlib.(d = neq (vi "d") (ci 0))));
  (* the two directions, asked of Z3 *)
  let inst interp (ps, ns, phi) =
    Formula.or_of
      (phi
      :: (List.map (Set.to_list ps) ~f:interp
         @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (interp a))))
  in
  let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi in
  let interps =
    [
      ("a + 2i > 5", fun a i -> gt (add a (T_int.mk_mul (ci 2) i)) (ci 5));
      ("a > i", fun a i -> gt a i);
      ("a = i", fun a i -> Formula.eq a i);
    ]
  in
  (* [S(a, i, d)] for direction (1): depends on d *)
  let sinterps =
    [
      ("a + d > i", fun a i d -> gt (add a d) i);
      ("a > 3d \\/ i > 0", fun a i d ->
          Formula.or_of [ gt a (T_int.mk_mul (ci 3) d); gt i (ci 0) ]);
    ]
  in
  let cls = [ fact; step; step2; join; goal ] in
  let e2 = Map.Poly.singleton pv (q, [ (2, ci 0) ]) in
  List.iter interps ~f:(fun (name, f) ->
      (* (2): P := P' /\ d = 0, P' := f *)
      let orig = function
        | Atom.App (Predicate.Var (_, _), [ a; i; d ], _) ->
            Formula.and_of [ f a i; Formula.eq d (ci 0) ]
        | _ -> assert false
      in
      let red = function
        | Atom.App (Predicate.Var (_, _), [ a; i ], _) -> f a i
        | _ -> assert false
      in
      List.iteri cls ~f:(fun k c ->
          check
            (sprintf "P' := %s: clause %d equivalent to its reduced one" name k)
            (valid
               (Formula.mk_iff (inst orig c)
                  (inst red (DR.rewrite_constant_args e2 c))))));
  List.iter sinterps ~f:(fun (name, s) ->
      (* (1): S arbitrary, P' := S(., 0) *)
      let orig = function
        | Atom.App (Predicate.Var (_, _), [ a; i; d ], _) -> s a i d
        | _ -> assert false
      in
      let red = function
        | Atom.App (Predicate.Var (_, _), [ a; i ], _) -> s a i (ci 0)
        | _ -> assert false
      in
      List.iteri cls ~f:(fun k c ->
          check
            (sprintf "S := %s: clause %d implies its reduced one" name k)
            (valid
               (Formula.mk_imply (inst orig c)
                  (inst red (DR.rewrite_constant_args e2 c))))));
  (* a wrong drop: position 1 (the counter) at its initial value 1 *)
  let wrong = Map.Poly.singleton pv (q, [ (1, ci 1) ]) in
  let f a d = gt (add a d) (ci 0) in
  let orig = function
    | Atom.App (Predicate.Var (_, _), [ a; i; d ], _) ->
        Formula.and_of [ f a d; Formula.eq i (ci 1) ]
    | _ -> assert false
  in
  let red = function
    | Atom.App (Predicate.Var (_, _), [ a; d ], _) -> f a d
    | _ -> assert false
  in
  check "a wrong drop fails the same test"
    (not
       (valid
          (Formula.mk_iff (inst orig step)
             (inst red (DR.rewrite_constant_args wrong step)))))

let parse file =
  PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let integration () =
  let file = "benchmarks/upstream/chc-comp19/lia-lin-arr/chc-lia-lin-arr-0016.smt2" in
  if Sys_unix.file_exists_exn file then (
    let pcsp = PCSP.Problem.normalize (parse file) in
    let pcsp', added = DR.drop_constant_args pcsp in
    check
      (sprintf "chc-lia-lin-arr-0016: one unknown added (%d)" (List.length added))
      (List.length added = 1);
    let lg = Atomic.get Preprocessing.DimReducer.constant_args_log in
    check
      (sprintf "chc-lia-lin-arr-0016: positions 3 and 4 of inv dropped (%s)"
         (String.concat ~sep:"; "
            (List.map lg ~f:(fun (p, ks) ->
                 sprintf "%s:%s" p
                   (String.concat ~sep:"," (List.map ks ~f:string_of_int))))))
      Stdlib.(lg = [ ("inv", [ 3; 4 ]) ]);
    let i = Ident.Tvar "inv" in
    check "chc-lia-lin-arr-0016: inv left the signature and has a recorded definition"
      ((not (Map.Poly.mem (PCSP.Problem.senv_of pcsp') i))
      && Map.Poly.mem (PCSP.Problem.sol_for_eliminated_of pcsp') i);
    check "chc-lia-lin-arr-0016: the new unknown is ordinary, of arity 3"
      (List.for_all added ~f:(fun (q, s) ->
           List.length (Logic.Sort.args_of s) = 3
           && Kind.is_ord (PCSP.Problem.kind_of pcsp' q)));
    let params = PCSP.Problem.params_of pcsp in
    let fn =
      PCSP.Problem.update_params pcsp
        { params with kind_map = Map.Poly.set params.kind_map ~key:i ~data:Kind.FN }
    in
    check "chc-lia-lin-arr-0016: nothing dropped when inv is of another kind"
      (List.is_empty (snd (DR.drop_constant_args fn))))
  else printf "skip chc-lia-lin-arr-0016 (run from the repository root, with the chc-comp19 submodule checked out)\n"

let config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) ->
      {
        c with
        argument_reduction = { c.argument_reduction with drop_constant_args = true };
      }
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let census files =
  List.iter files ~f:(fun file ->
      match parse file with
      | exception exn ->
          printf "CENSUS %s unreadable %s\n%!" file
            (String.prefix (Exn.to_string exn) 80)
      | pcsp ->
          let (module P) = Preprocessing.Preprocessor.make (config ()) in
          Atomic.set Preprocessing.DimReducer.constant_args_log [];
          (match P.preprocess pcsp with
          | _ -> ()
          | exception exn ->
              printf "CENSUS %s raised %s\n%!" file
                (String.prefix (Exn.to_string exn) 80));
          let log = Atomic.get Preprocessing.DimReducer.constant_args_log in
          printf "CENSUS %s positions=%d %s\n%!" file
            (List.sum (module Int) log ~f:(fun (_, ks) -> List.length ks))
            (String.concat ~sep:" "
               (List.map log ~f:(fun (p, ks) ->
                    sprintf "%s:%s" p
                      (String.concat ~sep:"," (List.map ks ~f:string_of_int))))))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] ->
      scope_controls ();
      hand_cases ();
      integration ();
      printf "%d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | files -> census files
