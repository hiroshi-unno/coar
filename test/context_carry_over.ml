(* Does a solve that starts from an earlier solve's examples ([Context.remove_unused], reached
 * through [Context.significant_version_of]) receive only examples about unknowns of its own
 * problem, at their sorts, whatever links the example graph holds -- and is the earlier version
 * left as it was?
 *
 * Carry-over keeps an example unless it is reachable from a clause the new problem lacks.  That
 * presumes every example is linked to the clauses it came from.  An asynchronous budget
 * ([Common.Timer]) landing inside a graph update can leave an example linked to nothing, and a
 * later problem that names its unknowns afresh (a MuStrat refinement re-synthesising a ranking
 * under a new copy name) then met an example of an unknown it has no hypothesis space for: the
 * synthesizer stopped with an uncaught exception, a lost answer.  The timing cannot be pinned by
 * an input, so the graph is built here in the state such an interruption leaves:
 *   - an example of an unknown neither problem has, linked to nothing, must not be carried;
 *   - an example of an unknown only the old problem has, derived from a clause the new problem
 *     lacks, must not be carried (the reachability criterion, as before);
 *   - an example derived from a dropped one must go with it;
 *   - an example of an unknown both problems have at different sorts must not be carried;
 *   - an example of a clause both problems have, about an unknown both have, is carried;
 *   - the old version's graph keeps every example it had (the pruning is done on a copy);
 *   - an example added with its sources is linked to them, so that pruning by reachability
 *     still removes it with its clause.
 *
 * Build and run with
 *   dune build test/context_carry_over.exe && ./_build/default/test/context_carry_over.exe *)

open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int_sort = LogicOld.T_int.SInt
let pred_sort = Logic.Sort.mk_fun [ Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ]

let pred_sort2 =
  Logic.Sort.mk_fun
    [ Logic.ExtTerm.SInt; Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ]

(* the fact clause [true => p(x)] *)
let fact name : Clause.t =
  let x = Ident.Tvar "x" in
  ( Map.Poly.singleton x Logic.ExtTerm.SInt,
    Set.Poly.singleton
      (Logic.ExtTerm.mk_var_app (Ident.Tvar name) [ Logic.Term.mk_var x ]),
    Set.Poly.empty,
    Logic.BoolTerm.mk_bool false )

let example name n =
  ExClause.mk_unit_pos
    (ExAtom.mk_papp (Ident.Pvar name) [ int_sort ]
       [ LogicOld.T_int.from_int n ])

let problem senv clauses =
  PCSP.Problem.of_clauses
    ~params:(PCSP.Params.make (Map.Poly.of_alist_exn senv))
    (Set.Poly.of_list clauses)

let names g =
  Set.to_list (ClauseGraph.examples_of g)
  |> List.concat_map ~f:(fun ex ->
      List.map (Set.to_list (ExClause.pvs_of ex)) ~f:Ident.name_of_pvar)
  |> List.sort ~compare:String.compare

let () =
  let keep = fact "P" and old_only = fact "Q1" in
  let old_problem =
    problem
      [
        (Ident.Tvar "P", pred_sort);
        (Ident.Tvar "Q1", pred_sort);
        (Ident.Tvar "R", pred_sort);
      ]
      [ keep; old_only ]
  in
  let new_problem =
    problem
      [
        (Ident.Tvar "P", pred_sort);
        (Ident.Tvar "Q2", pred_sort);
        (Ident.Tvar "R", pred_sort2);
      ]
      [ keep ]
  in
  let old_version = PCSatCommon.Context.create_version old_problem in
  let g = old_version.graph in
  let src c = Set.Poly.singleton (ClauseGraph.mk_clause c, false) in
  ClauseGraph.add_ex_from g (example "P" 1) (src keep);
  ClauseGraph.add_ex_from g (example "Q1" 2) (src old_only);
  (* derived from the old-only example, citing it *)
  ClauseGraph.add_ex_from g (example "P" 3)
    (Set.Poly.singleton (ClauseGraph.mk_example (example "Q1" 2), false));
  (* linked to nothing: what an interrupted update can leave *)
  ClauseGraph.add_ex_from g (example "Q0" 4) Set.Poly.empty;
  (* derived from the orphan *)
  ClauseGraph.add_ex_from g (example "P" 5)
    (Set.Poly.singleton (ClauseGraph.mk_example (example "Q0" 4), false));
  (* about an unknown whose sort the new problem changes, from the kept clause *)
  ClauseGraph.add_ex_from g (example "R" 6) (src keep);
  let before = names g in
  printf "old graph: %s\n" (String.concat ~sep:" " before);
  check "precondition: the old graph holds six examples" (List.length before = 6);
  check "an example added with its sources is linked to them"
    (Set.mem
       (ClauseGraph.pred_clause_vertexs_of g.graph
          (ClauseGraph.mk_example (example "Q1" 2)))
       (ClauseGraph.mk_clause old_only));
  let carried =
    PCSatCommon.Context.remove_unused old_version
      (PCSatCommon.Context.create_version new_problem)
  in
  let after = names carried.graph in
  printf "carried:   %s\n" (String.concat ~sep:" " after);
  check "only the kept clause's example of P is carried"
    (List.equal String.equal after [ "P" ]);
  check "the orphan of an unknown neither problem has is not carried"
    (not (List.mem after "Q0" ~equal:String.equal));
  check "the example derived from the orphan is not carried"
    (not
       (Set.mem
          (ClauseGraph.examples_of carried.graph)
          (ExClause.canon (example "P" 5))));
  check "the example of an old-only clause is not carried"
    (not (List.mem after "Q1" ~equal:String.equal));
  check "the example derived from a dropped one is not carried"
    (not
       (Set.mem
          (ClauseGraph.examples_of carried.graph)
          (ExClause.canon (example "P" 3))));
  check "an example of an unknown at a changed sort is not carried"
    (not (List.mem after "R" ~equal:String.equal));
  check "the old version's graph is left as it was"
    (List.equal String.equal (names old_version.graph) before);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
