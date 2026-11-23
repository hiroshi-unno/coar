(* Does the refutation checker re-derive a guarded example the sound way?
 *
 * An example clause whose pure part is ground but cannot be evaluated -- it mentions a term the
 * theory leaves open, here `o = Ok.0 (Err 0)`, a selector on the wrong constructor -- carries that
 * part as a guard: the source clause `(o = 0) => P(0)` yields the example `[o = 0] P(0)`.  A
 * solution has to make `cond => P(0)` hold in EVERY model of the theory, so the guard may be
 * dropped only when it is VALID; a guard that is merely satisfiable forces `P(0)` only in the
 * models where it holds.
 *
 * The refutation below is the wrong one a satisfiable problem was once refuted with: two examples
 * whose guards are each satisfiable and jointly impossible, both with the guard dropped,
 *
 *   positive  P(0)       recorded as an instance of  (o = 0)  => P(0)
 *   negative  not P(0)   recorded as an instance of  (o != 0) => not P(0)
 *
 * The problem the two clauses make is satisfiable -- `P(x) := (o = 0)` satisfies both in
 * every model -- so a checker that passes this witness certifies a wrong `unsat`.  A checker that
 * re-derives each instance with the same satisfiability test the solver used passes it: its
 * re-derivation drops the guard too and then matches the recorded example.  What is held:
 *
 *   - the hazard is real: each guard is satisfiable and its negation is satisfiable too (asked of
 *     Z3 here, so the case is not vacuous);
 *   - the wrong witness is not passed, and each of its two instance steps is failed;
 *   - the sound use of a satisfiable guard is kept: the same positive with its guard KEPT,
 *     against an unconditional negative, is a real refutation and is passed;
 *   - a conflict between two atoms that are one key but whose shared guard is unsatisfiable without
 *     simplifying to `false` claims nothing and is not passed.
 *
 * Build and run with
 *   dune build test/witness_guard.exe && ./_build/default/test/witness_guard.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let pv = Ident.Pvar "P"
let sorts = [ T_int.SInt ]
let int n = T_int.mk_int (Z.of_int n)
(* a selector applied to the wrong constructor: [Ok.0 (Err 0)] is an integer the theory of
   datatypes leaves open, fixed within a model and different across models *)
let result_dt =
  let dt = Datatype.make "Result" [ Datatype.mk_dt "Result" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc = Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ] in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let open_term = T_dt.mk_sel result_dt "Ok.0" (T_dt.mk_cons result_dt "Err" [ int 0 ])
let cond_eq = Formula.eq open_term (int 0)
let cond_neq = Formula.neq open_term (int 0)
let old_atom = Atom.mk_pvar_app pv sorts [ int 0 ]
let senv = Map.Poly.singleton (Ident.pvar_to_tvar pv) (Logic.Sort.mk_fun [ Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ])

(* the clause [guard => +-P(0)]: its pure part is the negated guard *)
let clause ~positive guard =
  let atoms = Set.Poly.singleton old_atom in
  Clause.of_old_clause
    ( Map.Poly.empty,
      (if positive then atoms else Set.Poly.empty),
      (if positive then Set.Poly.empty else atoms),
      Formula.mk_neg guard )

let unguarded = ExAtom.mk_papp pv sorts [ int 0 ]
let guarded g = ExAtom.mk_ppapp (Map.Poly.empty, g) pv sorts [ int 0 ]
let unit_pos a = ExClause.canon { ExClause.positive = Set.Poly.singleton a; negative = Set.Poly.empty }
let unit_neg a = ExClause.canon { ExClause.positive = Set.Poly.empty; negative = Set.Poly.singleton a }

let instance cl src =
  {
    PCSatCommon.UnsatWitness.clause = cl;
    sources = [ PCSatCommon.UnsatWitness.Clause src ];
    derivation = Some ("instance", Some Map.Poly.empty, None);
    parents = [];
  }

let instance_sources cl sources =
  {
    PCSatCommon.UnsatWitness.clause = cl;
    sources =
      List.map sources ~f:(fun src -> PCSatCommon.UnsatWitness.Clause src);
    derivation = Some ("instance", Some Map.Poly.empty, None);
    parents = [];
  }

let underived cl =
  { PCSatCommon.UnsatWitness.clause = cl; sources = []; derivation = None; parents = [] }

let run name atom positives negatives clauses =
  let w =
    PCSatCommon.UnsatWitness.make senv
      (PCSatCommon.UnsatWitness.Conflict { atom; positives; negatives })
  in
  let pcsp = PCSP.Problem.of_clauses ~params:(PCSP.Params.make senv) (Set.Poly.of_list clauses) in
  let r = PCSat.WitnessChecker.check_unsat_witness ~id:None pcsp w in
  printf "     %s: %s\n" name (PCSat.WitnessChecker.str_of_report "unsat" r);
  List.iter r.failed ~f:(fun why -> printf "       failed: %s\n" why);
  r

let () =
  let c_pos = clause ~positive:true cond_eq in
  let c_neg = clause ~positive:false cond_neq in
  let c_neg_unconditional = clause ~positive:false (Formula.mk_true ()) in

  print_endline "=== the hazard: each guard is satisfiable and so is its negation";
  let fenv = Map.Poly.empty in
  let sat phi =
    match Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000) fenv [ phi ] with
    | `Sat _ -> true
    | _ -> false
  in
  check "o = 0 is satisfiable" (sat cond_eq);
  check "o != 0 is satisfiable" (sat cond_neq);
  check "o = 0 does not evaluate (so the example carries a guard)"
    (try
       ignore (Evaluator.eval cond_eq : bool);
       false
     with exn_ when not (Common.Timer.is_async exn_) -> true);

  print_endline "\n=== the wrong witness: both guards dropped, P(0) against not P(0)";
  let r =
    run "wrong" (ExAtom.canon unguarded)
      [ instance (unit_pos unguarded) c_pos ]
      [ instance (unit_neg unguarded) c_neg ]
      [ c_pos; c_neg ]
  in
  check "the wrong refutation is not certified" (not (List.is_empty r.failed));
  check "both instance steps are failed"
    (List.count r.failed ~f:(String.is_substring ~substring:"is not an instance of its source clause")
    = 2);

  print_endline "\n=== the sound use of a satisfiable guard: [o = 0] P(0) against not P(0)";
  let r =
    run "sound" (ExAtom.canon (guarded cond_eq))
      [ instance (unit_pos (guarded cond_eq)) c_pos ]
      [ instance (unit_neg unguarded) c_neg_unconditional ]
      [ c_pos; c_neg_unconditional ]
  in
  check "the sound refutation is certified whole"
    (List.is_empty r.failed && List.is_empty r.unchecked && r.passed = 3);

  print_endline "\n=== a source the checker cannot convert";
  let bad_source : Clause.t =
    Clause.canon
      ( Map.Poly.empty,
        Set.Poly.empty,
        Set.Poly.empty,
        Logic.Term.mk_var (Ident.Tvar "unbound") )
  in
  let bad_only = instance_sources (unit_pos (guarded cond_eq)) [ bad_source ] in
  check "an unconvertible source is unchecked, not failed"
    (match
       PCSat.WitnessChecker.check_instance ~id:None ~wfpvs:Set.Poly.empty senv
         bad_only
     with
    | Unchecked _ -> true
    | Passed | Failed _ -> false);
  let mixed =
    instance_sources (unit_pos (guarded cond_eq)) [ bad_source; c_pos ]
  in
  check "a covering source passes despite another unconvertible source"
    (match
       PCSat.WitnessChecker.check_instance ~id:None ~wfpvs:Set.Poly.empty senv
         mixed
     with
    | Passed -> true
    | Unchecked _ | Failed _ -> false);

  print_endline "\n=== one key on both sides, its guard unsatisfiable but not simplified to false";
  let g_unsat = Formula.and_of [ cond_eq; Formula.eq open_term (int 1) ] in
  let a = ExAtom.canon (guarded g_unsat) in
  check "the guard is not recognised as false syntactically" (not (ExAtom.guard_is_false a));
  check "the guard is unsatisfiable" (not (sat g_unsat));
  (* the conflict atom a labeler records is the instantiated one *)
  let key =
    Set.choose_exn
      (ExClauseSet.exatoms_of_uclauses
         (ExClauseSet.instantiate (Set.Poly.singleton (unit_pos a))))
  in
  printf "     the key: %s\n" (ExAtom.str_of key);
  check "the instantiated key is still guarded, not false" (not (ExAtom.guard_is_false key));
  let r = run "vacuous" key [ underived (unit_pos a) ] [ underived (unit_neg a) ] [] in
  check "the conflict step is not passed" (r.passed = 0);

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
