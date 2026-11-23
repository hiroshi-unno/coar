(* Does the resolver's example builder keep a ground guard that is only known to be SATISFIABLE?
 *
 * The graph resolver turns a Z3 model of a matching condition into an example: it substitutes the
 * model's values into the condition, and what is left -- the residue -- can only be about terms the
 * theory leaves open, such as `o = Ok.0 (Err 0)`, a selector on the wrong constructor.  The residue
 * becomes the example's guard, `cond => +-P(t)`, through `ExAtom.of_old_atom_known_sat`, and the
 * model is a witness that the guard is SATISFIABLE, nothing more.
 *
 * A solution has to make `cond => P(t)` hold in EVERY model of the theory, so the guard forces
 * `P(t)` only in the models where it holds, and dropping it is licensed only when it is VALID.  Two
 * examples guarded by `o = 0` and `o != 0` -- each satisfiable, jointly impossible -- would, with
 * both guards dropped, be `P(0)` and `not P(0)`, one key on both sides, which the labeling reads as
 * a contradiction: a refutation of a problem `P(x) := (o = 0)` satisfies in every model.
 *
 * What is held:
 *   - the hazard is real: each guard is satisfiable, and their conjunction is not (asked of Z3);
 *   - a satisfiable guard over an open term is KEPT, on the positive and on the negative side, so
 *     the two examples are two keys and never collide;
 *   - a refutation witness built from the examples the builder returns is not certified by the
 *     refutation checker (on the unrepaired builder the two examples are the bare `P(0)` and
 *     `not P(0)`, and the checker fails both steps; repaired, there is no one-key conflict to
 *     claim);
 *   - the guards that ARE licensed are still dropped: `true`, and a ground guard over interpreted
 *     symbols only, whose value is the same in every model, so satisfiable there means valid;
 *   - a guard mentioning a parameter is kept, as before.
 *
 * Build and run with
 *   dune build test/guard_known_sat.exe && ./_build/default/test/guard_known_sat.exe *)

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

let result_dt =
  let dt = Datatype.make "Result" [ Datatype.mk_dt "Result" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc = Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ] in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let open_term = T_dt.mk_sel result_dt "Ok.0" (T_dt.mk_cons result_dt "Err" [ int 0 ])
let cond_eq = Formula.eq open_term (int 0)
let cond_neq = Formula.neq open_term (int 0)
let old_atom = Atom.mk_pvar_app pv sorts [ int 0 ]
let exi_senv = Map.Poly.singleton (Ident.pvar_to_tvar pv) (Logic.Sort.mk_fun [ Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ])
let known_sat cond = ExAtom.of_old_atom_known_sat ~bvs:Set.Poly.empty exi_senv cond old_atom
let unguarded = ExAtom.canon (ExAtom.mk_papp pv sorts [ int 0 ])
let is_guarded_by g a =
  match a with
  | ExAtom.PPApp ((_, g'), _) -> Stdlib.( = ) (Formula.str_of g') (Formula.str_of g)
  | _ -> false

let unit_pos a = ExClause.canon { ExClause.positive = Set.Poly.singleton a; negative = Set.Poly.empty }
let unit_neg a = ExClause.canon { ExClause.positive = Set.Poly.empty; negative = Set.Poly.singleton a }

let clause ~positive guard =
  let atoms = Set.Poly.singleton old_atom in
  Clause.of_old_clause
    ( Map.Poly.empty,
      (if positive then atoms else Set.Poly.empty),
      (if positive then Set.Poly.empty else atoms),
      Formula.mk_neg guard )

let instance cl src =
  {
    PCSatCommon.UnsatWitness.clause = cl;
    sources = [ PCSatCommon.UnsatWitness.Clause src ];
    derivation = Some ("instance", Some Map.Poly.empty, None);
    parents = [];
  }

let () =
  let fenv = Map.Poly.empty in
  let sat phi =
    match Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000) fenv [ phi ] with
    | `Sat _ -> true
    | _ -> false
  in
  print_endline "=== the hazard: two guards, each satisfiable, jointly impossible";
  check "o = 0 is satisfiable" (sat cond_eq);
  check "o != 0 is satisfiable" (sat cond_neq);
  check "o = 0 /\\ o != 0 is unsatisfiable" (not (sat (Formula.and_of [ cond_eq; cond_neq ])));

  print_endline "\n=== the builder on each guard";
  let a_pos = known_sat cond_eq and a_neg = known_sat cond_neq in
  printf "     positive: %s\n     negative: %s\n" (ExAtom.str_of a_pos) (ExAtom.str_of a_neg);
  check "the positive keeps its guard o = 0" (is_guarded_by cond_eq a_pos);
  check "the negative keeps its guard o != 0" (is_guarded_by cond_neq a_neg);
  check "the two are different keys (no collision for the labeling)"
    (not (ExAtom.equal (ExAtom.canon a_pos) (ExAtom.canon a_neg)));

  print_endline "\n=== the refutation checker on a one-key conflict between the two, if there is one";
  (if ExAtom.equal (ExAtom.canon a_pos) (ExAtom.canon a_neg) then (
     let c_pos = clause ~positive:true cond_eq and c_neg = clause ~positive:false cond_neq in
     let w =
       PCSatCommon.UnsatWitness.make exi_senv
         (PCSatCommon.UnsatWitness.Conflict
            {
              atom = ExAtom.canon a_pos;
              positives = [ instance (unit_pos a_pos) c_pos ];
              negatives = [ instance (unit_neg a_neg) c_neg ];
            })
     in
     let pcsp = PCSP.Problem.of_clauses ~params:(PCSP.Params.make exi_senv) (Set.Poly.of_list [ c_pos; c_neg ]) in
     let r = PCSat.WitnessChecker.check_unsat_witness ~id:None pcsp w in
     printf "     %s\n" (PCSat.WitnessChecker.str_of_report "unsat" r);
     check "the collision's refutation is not certified" (not (List.is_empty r.failed)))
   else print_endline "     none: the two examples are two keys");

  print_endline "\n=== the licensed discharges are kept";
  check "guard true: the bare atom" (ExAtom.equal (ExAtom.canon (known_sat (Formula.mk_true ()))) unguarded);
  let fixed = Formula.eq (T_int.mk_add (int 1) (int 1)) (int 2) in
  check "ground guard over interpreted symbols (1 + 1 = 2): the bare atom"
    (ExAtom.equal (ExAtom.canon (known_sat fixed)) unguarded);
  let x = Ident.Tvar "x" in
  let with_param = Formula.eq (Term.mk_var x T_int.SInt) (int 0) in
  check "a guard over a parameter is kept"
    (match known_sat with_param with ExAtom.PPApp _ -> true | _ -> false);

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
