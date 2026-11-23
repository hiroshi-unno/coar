(* Property test for the conjunction case of [Formula.cnf_of_aux]: with
 * [~by_parts:true] (the code default, [cnf_and_parts]) it must return the
 * clauses that the definition's conjunction case ([~by_parts:false]) returns.
 *
 * Checked on random nested conjunctions and disjunctions of guards (no
 * unknown), unknown literals and atoms that mention an unknown as a term
 * (pure disjuncts that mention an unknown), conjunctions written as long
 * spines by [and_of] among them, with and without [process_pure]:
 * - the two sets have the same elements ([Set.equal]);
 * - rebuilt by [Set.Poly.map] as [cnf_of_plain] rebuilds them, they are the
 *   same value ([Stdlib.compare]);
 * - [Formula.cnf_deferred_set] (a single side of a disjunction, a pure clause
 *   or a clause with an application, carried across it) gives the
 *   definition's clauses once each pure part is read by its elements: rebuilt
 *   as [cnf_of_plain] rebuilds them and then from their sorted elements
 *   ([Set.canon]), the same value -- atom sets included, which the
 *   polymorphic order compares by tree shape; and [Formula.cnf_of] (whose
 *   default is the deferral) returns that value;
 * - on nested if-then-else formulas whose guards are clauses of several
 *   literals over many distinct atoms (so that the order of the unions that
 *   form an atom set shows in its shape), the same;
 * - [DefinitionalCnf.predicted_cnf_clauses_memo] gives the plain count on
 *   each formula and on its parts asked again of the same function;
 * - the inputs reach each kind of clause the parts keep apart: a clause with
 *   an unknown application, a pure clause that mentions an unknown, and the
 *   merge of the pure clauses that mention none at a conjunction.
 *
 * Build and run with
 *   dune build test/cnf_and_parts.exe && ./_build/default/test/cnf_and_parts.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let xs =
  List.map [ "x0"; "x1" ] ~f:(fun n -> Term.mk_var (Ident.Tvar n) T_int.SInt)

(* two predicate unknowns and one integer unknown, read as a term *)
let exi_senv =
  Map.Poly.of_alist_exn
    [ (Ident.Tvar "P0", Sort.mk_arrow T_int.SInt T_bool.SBool);
      (Ident.Tvar "P1", Sort.mk_arrow T_int.SInt T_bool.SBool);
      (Ident.Tvar "U0", T_int.SInt) ]

let unknowns = Map.key_set exi_senv
let u0 = Term.mk_var (Ident.Tvar "U0") T_int.SInt

let rand_guard st =
  let x = List.nth_exn xs (Random.State.int st 2) in
  let c = T_int.mk_int (Z.of_int (Random.State.int st 3 - 1)) in
  match Random.State.int st 3 with
  | 0 -> Formula.mk_atom (T_int.mk_gt x c)
  | 1 -> Formula.mk_atom (T_int.mk_leq x c)
  | _ -> Formula.eq x c

let rand_lit st =
  let p = if Random.State.bool st then "P0" else "P1" in
  let x = List.nth_exn xs (Random.State.int st 2) in
  let a = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ x ] in
  if Random.State.bool st then a else Formula.mk_neg a

(* an unknown literal over one of 16 argument terms, so that atom sets grow
   past the size where [Set.union]'s operand order shows in the tree *)
let rand_lit_wide st =
  let p = if Random.State.bool st then "P0" else "P1" in
  let x = List.nth_exn xs (Random.State.int st 2) in
  let x = T_int.mk_add x (T_int.mk_int (Z.of_int (Random.State.int st 8))) in
  let a = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ x ] in
  if Random.State.bool st then a else Formula.mk_neg a

(* a pure atom that mentions the integer unknown *)
let rand_term_unknown st =
  let x = List.nth_exn xs (Random.State.int st 2) in
  if Random.State.bool st then Formula.mk_atom (T_int.mk_gt u0 x)
  else Formula.eq u0 x

let rec rand_fml st depth =
  if depth = 0 then
    match Random.State.int st 5 with
    | 0 | 1 -> rand_guard st
    | 2 | 3 -> rand_lit st
    | _ -> rand_term_unknown st
  else
    let n = 2 + Random.State.int st (if Random.State.int st 4 = 0 then 12 else 3) in
    let parts = List.init n ~f:(fun _ -> rand_fml st (Random.State.int st depth)) in
    if Random.State.bool st then Formula.and_of parts else Formula.or_of parts

let rebuild cls =
  Set.Poly.map cls ~f:(fun (ps, ns, phis) ->
      (ps, ns, Formula.or_of @@ Set.to_list phis))

let canon_rebuild cls = Common.Ext.Set.canon (rebuild cls)

(* nested if-then-else over guards, the shape of SV-COMP's memory-model
   formulas: [(not g \/ x) /\ (g \/ y)] at each level *)
let rec rand_ite st depth =
  if depth = 0 then rand_fml st 1
  else
    let g = rand_guard st in
    Formula.and_of
      [ Formula.or_of [ Formula.mk_neg g; rand_ite st (depth - 1) ];
        Formula.or_of [ g; rand_ite st (Random.State.int st depth) ] ]

(* a clause of 1-4 wide literals and maybe a guard, put together in a random
   order: one clause with an application *)
let rand_app_clause st =
  let lits = List.init (1 + Random.State.int st 4) ~f:(fun _ -> rand_lit_wide st) in
  let lits = if Random.State.bool st then rand_guard st :: lits else lits in
  Formula.or_of (List.permute ~random_state:st lits)

(* nested if-then-else whose guards are such clauses (or plain guards), each
   on a random side of its disjunction:
   [(c \/ x) /\ (c' \/ y)] at each level *)
let rec rand_app_ite st depth =
  if depth = 0 then
    if Random.State.bool st then rand_app_clause st else rand_fml st 1
  else
    let side g x = if Random.State.bool st then Formula.or_of [ g; x ] else Formula.or_of [ x; g ] in
    let g () = if Random.State.int st 4 = 0 then rand_guard st else rand_app_clause st in
    Formula.and_of
      [ side (g ()) (rand_app_ite st (depth - 1));
        side (g ()) (rand_app_ite st (Random.State.int st depth)) ]

(* a disjunction one side of which is a disjunction of literals and guards
   (one clause) with an unknown application: where [cnf_deferred_set] carries
   an applied side, when the other side is not one pure clause *)
let rec clause_like = function
  | Formula.BinaryOp (Formula.Or, a, b, _) -> clause_like a && clause_like b
  | Formula.BinaryOp (_, _, _, _) | Formula.Bind _ | Formula.LetFormula _ -> false
  | _ -> true

let rec has_app_side = function
  | Formula.BinaryOp (Formula.Or, a, b, _) ->
      let app x = clause_like x && not (Formula.mentions_none_of unknowns x) in
      (app a && not (clause_like b)) || (app b && not (clause_like a))
      || has_app_side a || has_app_side b
  | Formula.BinaryOp (_, a, b, _) -> has_app_side a || has_app_side b
  | Formula.UnaryOp (_, a, _) -> has_app_side a
  | _ -> false

(* a disjunction one side of which mentions no unknown while the other does:
   where [cnf_deferred_set] defers *)
let rec has_pure_side = function
  | Formula.BinaryOp (Formula.Or, a, b, _) as phi ->
      (not (Formula.mentions_none_of unknowns phi))
      && (Formula.mentions_none_of unknowns a || Formula.mentions_none_of unknowns b)
      || has_pure_side a || has_pure_side b
  | Formula.BinaryOp (_, a, b, _) -> has_pure_side a || has_pure_side b
  | Formula.UnaryOp (_, a, _) -> has_pure_side a
  | _ -> false

let has_defer = ref 0
let has_app_defer = ref 0
let has_app = ref 0
let has_mentioning_pure = ref 0
let has_merge = ref 0

(* [DefinitionalCnf.predicted_cnf_clauses_memo] answers as the plain count,
   on the formula and, from the same function, on its parts read again *)
let count_on name phi =
  let memo = DefinitionalCnf.predicted_cnf_clauses_memo unknowns in
  let plain = DefinitionalCnf.predicted_cnf_clauses unknowns in
  let rec parts acc = function
    | Formula.BinaryOp (_, a, b, _) as p -> parts (parts (p :: acc) a) b
    | p -> p :: acc
  in
  check (name ^ ": memoised count") (memo phi = plain phi);
  check (name ^ ": memoised count of the parts")
    (List.for_all (parts [] phi) ~f:(fun p -> memo p = plain p))

let compare_on name ~process_pure phi =
  if not process_pure then count_on name phi;
  let run by_parts =
    Formula.cnf_of_aux ~process_pure ~by_parts exi_senv unknowns Map.Poly.empty phi
  in
  let d = run false and p = run true in
  check (name ^ ": same elements") (Set.equal d p);
  check (name ^ ": same value rebuilt")
    (Stdlib.compare (rebuild d) (rebuild p) = 0);
  let q =
    Formula.cnf_deferred_set ~process_pure exi_senv unknowns Map.Poly.empty phi
  in
  let cd = canon_rebuild d in
  check (name ^ ": deferred, the same clauses read by elements")
    (Stdlib.compare cd (canon_rebuild q) = 0);
  check (name ^ ": cnf_of, the definition's clauses")
    (Stdlib.compare (Formula.cnf_of ~process_pure exi_senv phi) cd = 0);
  if (not process_pure) && has_pure_side phi then incr has_defer;
  if has_app_side phi then incr has_app_defer;
  if Set.exists d ~f:(fun (ps, ns, _) -> not (Set.is_empty ps && Set.is_empty ns))
  then incr has_app;
  if
    Set.exists d ~f:(fun (ps, ns, phis) ->
        Set.is_empty ps && Set.is_empty ns
        && not (Formula.mentions_none_of unknowns (Formula.or_of (Set.to_list phis))))
  then incr has_mentioning_pure;
  if
    Set.exists d ~f:(fun (ps, ns, phis) ->
        Set.is_empty ps && Set.is_empty ns
        && Set.exists phis ~f:(function
             | Formula.BinaryOp (Formula.And, _, _, _) -> true
             | _ -> false))
  then incr has_merge

let () =
  let st = Random.State.make [| 20261121 |] in
  let total = 600 in
  for i = 1 to total do
    let phi = rand_fml st (1 + Random.State.int st 4) in
    let phi = Formula.nnf_of phi in
    compare_on (sprintf "#%d" i) ~process_pure:false phi;
    compare_on (sprintf "#%d process_pure" i) ~process_pure:true phi
  done;
  (* long spines: [and_of] of many parts nests to the left *)
  for i = 1 to 40 do
    let k = 20 + Random.State.int st 200 in
    let phi = Formula.and_of (List.init k ~f:(fun _ -> rand_fml st 1)) in
    compare_on (sprintf "spine #%d" i) ~process_pure:false phi;
    compare_on (sprintf "spine #%d process_pure" i) ~process_pure:true phi
  done;
  (* nested if-then-else *)
  for i = 1 to 60 do
    let phi = Formula.nnf_of (rand_ite st (2 + Random.State.int st 5)) in
    compare_on (sprintf "ite #%d" i) ~process_pure:false phi;
    compare_on (sprintf "ite #%d process_pure" i) ~process_pure:true phi
  done;
  (* nested if-then-else with applied guards over many atoms *)
  for i = 1 to 80 do
    let phi = Formula.nnf_of (rand_app_ite st (2 + Random.State.int st 5)) in
    compare_on (sprintf "app-ite #%d" i) ~process_pure:false phi;
    compare_on (sprintf "app-ite #%d process_pure" i) ~process_pure:true phi
  done;
  let runs = 2 * (total + 40 + 60 + 80) in
  check
    (sprintf "a disjunction with a pure side on a quarter of the runs (%d of %d)"
       !has_defer runs)
    (!has_defer * 4 >= runs);
  check
    (sprintf "a disjunction with a single applied side on a tenth of the runs (%d of %d)"
       !has_app_defer runs)
    (!has_app_defer * 10 >= runs);
  check
    (sprintf "a clause with an unknown application on a quarter of the runs (%d of %d)"
       !has_app runs)
    (!has_app * 4 >= runs);
  check
    (sprintf "a pure clause mentioning an unknown on a quarter of the runs (%d of %d)"
       !has_mentioning_pure runs)
    (!has_mentioning_pure * 4 >= runs);
  check
    (sprintf "merged pure clauses on a tenth of the runs (%d of %d)" !has_merge runs)
    (!has_merge * 10 >= runs);
  printf
    "cnf_and_parts: %d ok, %d failed (runs %d: with an application %d, a \
     mentioning pure clause %d, a merge %d, a pure side of a disjunction %d, \
     a single applied side %d)\n"
    !ok !bad runs !has_app !has_mentioning_pure !has_merge !has_defer
    !has_app_defer;
  printf "DONE\n";
  if !bad > 0 then exit 1
