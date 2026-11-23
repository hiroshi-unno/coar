(* Does [Evaluator.split_single_cons_free_vars] -- the single-constructor split
 * applied to a clause's own universally quantified variables, which the
 * preprocessor runs behind [split_single_cons_clause_vars] -- keep each clause
 * equivalent, and leave alone what it must?
 *
 * Equivalence of the universal closures is checked as ONE quantifier-free
 * validity question per case.  Write [t_v] for the constructor term that
 * replaced a split variable [v] (read back from a marker equation [v = m_v]
 * conjoined to the input, [m_v] a variable outside the environment, which the
 * pass therefore does not split).  Then
 *     (v = t_v for every split v)  =>  (input <=> output)
 * valid, with every variable free, gives both directions of the closure: from
 * the input's closure to the output's by instantiating [v := t_v], and back
 * because every value of a single-constructor datatype is [t_v] at its
 * selectors -- the eta identity, which is asked of Z3 separately.
 *
 * The cases the pass must leave alone: a datatype with two constructors, a
 * single-constructor datatype that mentions itself, a variable that does not
 * occur free, and a clause with a [let].  A variable shadowed by a binder of
 * the formula must keep its inner binding.  And the switch: the shipped
 * preprocessor configuration, which does not mention it, reads it as PCSat's
 * code default (the selected-only split, kept out of the upper-bound probe's
 * problem), and [Config.make], which the engines converting through it use,
 * pins it off.
 *
 * Build and run with
 *   dune build test/split_clause_vars.exe && ./_build/default/test/split_clause_vars.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let iv name = Ident.Tvar name
let int n = T_int.from_int n

let mk_single name cons sels =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons cons
       ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt)))

let pair_dt = mk_single "P2" "p2" [ ("p2.0", T_int.SInt); ("p2.1", T_int.SInt) ]
let pair_sort = T_dt.SDT pair_dt
let nest_dt = mk_single "N2" "n2" [ ("n2.0", pair_sort); ("n2.1", T_int.SInt) ]
let nest_sort = T_dt.SDT nest_dt

let result_dt =
  let dt = Datatype.make "Res" [ Datatype.mk_dt "Res" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc =
    Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ]
  in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let result_sort = T_dt.SDT result_dt

(* a single constructor whose second field is the datatype itself *)
let rec_dt =
  let dt = Datatype.make "Rec" [ Datatype.mk_dt "Rec" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "r"
       ~sels:[ Datatype.mk_sel "r.0" T_int.SInt; Datatype.mk_insel "r.1" "Rec" [] ])

let rec_sort = T_dt.SDT rec_dt
let sel dt name t = T_dt.mk_sel dt name t
let var name sort = Term.mk_var (iv name) sort
let split = Evaluator.split_single_cons_free_vars
let marker v = iv ("marker_" ^ Ident.name_of_tvar v)

(* [phi] split with a marker equation per variable of [vs]; returns the
   output, the output environment, the count, and the term each variable of
   [vs] became *)
let split_marked senv vs phi =
  let marked =
    Formula.and_of
      (phi
      :: List.map vs ~f:(fun (v, s) ->
          Formula.eq (Term.mk_var v s) (Term.mk_var (marker v) s)))
  in
  let senv', out, n = split senv marked in
  let term_of v =
    List.find_map (Set.to_list (Formula.atoms_of out |> fst)) ~f:(function
      | Atom.App (Predicate.Psym T_bool.Eq, [ t; Term.Var (m, _, _) ], _)
        when Ident.tvar_equal m (marker v) ->
          Some t
      | _ -> None)
  in
  (marked, senv', out, n, List.map vs ~f:(fun (v, s) -> (v, s, term_of v)))

let equivalent_case name senv vs phi =
  let marked, senv', out, n, terms = split_marked senv vs phi in
  check (name ^ ": every candidate split") (n = List.length vs);
  check
    (name ^ ": no split variable left in the environment")
    (List.for_all vs ~f:(fun (v, _) -> not (Map.Poly.mem senv' v)));
  check
    (name ^ ": every free variable of the output is in its environment")
    (Set.for_all (Formula.tvs_of out) ~f:(fun x ->
         Map.Poly.mem senv' x
         || List.exists vs ~f:(fun (v, _) -> Ident.tvar_equal x (marker v))));
  match
    Option.all
      (List.map terms ~f:(fun (v, s, t) ->
           Option.map t ~f:(fun t -> Formula.eq (Term.mk_var v s) t)))
  with
  | None -> check (name ^ ": replacement term found") false
  | Some links -> (
      match
        valid (Formula.mk_imply (Formula.and_of links) (Formula.mk_iff marked out))
      with
      | `Valid ->
          incr ok;
          printf "ok   %s: equivalent\n" name
      | `Invalid ->
          incr bad;
          printf "FAIL %s: NOT equivalent\n  in:  %s\n  out: %s\n" name
            (Formula.str_of marked) (Formula.str_of out)
      | `Undecided ->
          incr undecided;
          printf "UNDECIDED %s\n  out: %s\n" name (Formula.str_of out))

let untouched name senv phi =
  let senv', out, n = split senv phi in
  check (name ^ ": nothing split") (n = 0);
  check (name ^ ": formula unchanged") (Stdlib.( == ) out phi);
  check (name ^ ": environment unchanged") (Map.Poly.equal Stdlib.( = ) senv senv')

let rec has_sel_of_var_term = function
  | Term.FunApp (T_dt.DTSel _, [ Term.Var _ ], _) -> true
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:has_sel_of_var_term
  | _ -> false

let () =
  (* the identity the rewrite rests on, for a pair *)
  let v = var "v" pair_sort in
  (match
     valid
       (Formula.eq v
          (T_dt.mk_cons pair_dt "p2"
             [ sel pair_dt "p2.0" v; sel pair_dt "p2.1" v ]))
   with
  | `Valid -> check "eta: v = p2(p2.0 v, p2.1 v) is valid" true
  | _ -> check "eta: v = p2(p2.0 v, p2.1 v) is valid" false);

  (* 1: a pair read only through its selectors, beside an integer *)
  let x = var "x" T_int.SInt in
  let senv = Map.Poly.of_alist_exn [ (iv "v", pair_sort); (iv "x", T_int.SInt) ] in
  let phi =
    Formula.or_of
      [
        Formula.neq (sel pair_dt "p2.0" v) x;
        Formula.gt (sel pair_dt "p2.1" v) (int 0);
      ]
  in
  equivalent_case "pair through selectors" senv [ (iv "v", pair_sort) ] phi;
  let _, out, _ = split senv phi in
  check "pair through selectors: no selector of a variable left"
    (not
       (List.exists
          (Set.to_list (fst (Formula.atoms_of out)))
          ~f:(function
            | Atom.App (_, ts, _) -> List.exists ts ~f:has_sel_of_var_term
            | _ -> false)));

  (* 2: an unknown applied to the selectors of one variable becomes an
     application to two plain variables *)
  let pv = Ident.Pvar "P" in
  let papp =
    Formula.mk_atom
      (Atom.mk_pvar_app pv [ T_int.SInt; T_int.SInt ]
         [ sel pair_dt "p2.0" v; sel pair_dt "p2.1" v ])
  in
  let senv1 = Map.Poly.of_alist_exn [ (iv "v", pair_sort) ] in
  let senv', out, n = split senv1 papp in
  check "unknown's arguments: one variable split" (n = 1);
  check "unknown's arguments: two plain variables"
    (match fst (Formula.atoms_of out) |> Set.to_list with
    | [ Atom.App (Predicate.Var _, [ Term.Var (a, _, _); Term.Var (b, _, _) ], _) ]
      ->
        (not (Ident.tvar_equal a b))
        && Map.Poly.mem senv' a && Map.Poly.mem senv' b
    | _ -> false);

  (* 3: a nested single-constructor field is split too *)
  let w = var "w" nest_sort in
  let senv = Map.Poly.of_alist_exn [ (iv "w", nest_sort) ] in
  let phi =
    Formula.mk_imply
      (Formula.eq (sel pair_dt "p2.0" (sel nest_dt "n2.0" w)) (int 1))
      (Formula.geq (sel nest_dt "n2.1" w) (sel pair_dt "p2.1" (sel nest_dt "n2.0" w)))
  in
  equivalent_case "nested pair" senv [ (iv "w", nest_sort) ] phi;
  let senv', _, _ = split senv phi in
  check "nested pair: three integer fields"
    (Map.Poly.length senv' = 3
    && Map.Poly.for_all senv' ~f:(Stdlib.( = ) T_int.SInt));

  (* 4: a binder of the formula that shadows the split variable keeps its own *)
  let senv = Map.Poly.of_alist_exn [ (iv "v", pair_sort) ] in
  let phi =
    Formula.or_of
      [
        Formula.gt (sel pair_dt "p2.0" v) (int 0);
        Formula.mk_exists
          [ (iv "v", pair_sort) ]
          (Formula.eq (sel pair_dt "p2.1" v) (int 3));
      ]
  in
  equivalent_case "shadowing binder" senv [ (iv "v", pair_sort) ] phi;
  let _, out, _ = split senv phi in
  check "shadowing binder: the inner binder still binds v"
    (let rec binds = function
       | Formula.Bind (_, senv, body, _) ->
           List.exists senv ~f:(fun (y, s) ->
               Ident.tvar_equal y (iv "v") && Stdlib.( = ) s pair_sort)
           || binds body
       | Formula.UnaryOp (_, p, _) -> binds p
       | Formula.BinaryOp (_, p, q, _) -> binds p || binds q
       | _ -> false
     in
     binds out);

  (* 5: the split variable read under a binder of another variable *)
  let senv = Map.Poly.of_alist_exn [ (iv "v", pair_sort) ] in
  let phi =
    Formula.mk_forall
      [ (iv "x", T_int.SInt) ]
      (Formula.or_of [ Formula.leq x (sel pair_dt "p2.0" v); Formula.gt x (sel pair_dt "p2.1" v) ])
  in
  equivalent_case "under another binder" senv [ (iv "v", pair_sort) ] phi;

  (* 6: two constructors -- untouched *)
  let r = var "r" result_sort in
  untouched "two constructors"
    (Map.Poly.of_alist_exn [ (iv "r", result_sort) ])
    (Formula.eq r (T_dt.mk_cons result_dt "Ok" [ int 1 ]));

  (* 7: a recursive single-constructor datatype -- untouched *)
  let q = var "q" rec_sort in
  untouched "recursive datatype"
    (Map.Poly.of_alist_exn [ (iv "q", rec_sort) ])
    (Formula.gt (sel rec_dt "r.0" q) (int 0));

  (* 8: a splittable variable of the environment that does not occur *)
  untouched "not free"
    (Map.Poly.of_alist_exn [ (iv "v", pair_sort); (iv "x", T_int.SInt) ])
    (Formula.gt x (int 0));

  (* 9: a clause with a let -- untouched *)
  untouched "let"
    (Map.Poly.of_alist_exn [ (iv "v", pair_sort) ])
    (Formula.mk_let_formula (iv "z") T_int.SInt (sel pair_dt "p2.0" v)
       (Formula.gt (var "z" T_int.SInt) (int 0)));

  (* 10: the switch is PCSat's code default, the selected-only split kept out
     of the upper-bound probe's problem, which the shipped configuration (not
     naming the field) reads; [Config.make] pins it off *)
  (match
     Preprocessing.Preprocessor.Config.of_yojson
       (Yojson.Safe.from_file "config/pcsat/preprocessor/enable.json")
   with
  | Ok cfg ->
      check
        "switch: the shipped configuration reads the code default \
         (selected only, outside the upper-bound probe)"
        (match cfg.clauses.split_single_cons with
        | No_single_cons_split -> false
        | Split_single_cons
            { selected_only; outside_upper_bound_probe; outside_early_pins; _ }
          ->
            selected_only && outside_upper_bound_probe
            && not outside_early_pins)
  | Error e -> check ("switch: configuration loads (" ^ e ^ ")") false);
  check "switch: Config.make leaves it off"
    (match
       (Preprocessing.Preprocessor.Config.make true false 4 0 true).clauses
         .split_single_cons
     with
    | No_single_cons_split -> true
    | Split_single_cons _ -> false);

  printf "\nsplit_clause_vars: %d ok, %d FAILED, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
