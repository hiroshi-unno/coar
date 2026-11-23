(* Where can [refute_by_unfolding.counter_depth] act?  A census, not a check:
 * per input, the clauses as read (put in clausal form, not preprocessed:
 * predicate elimination can remove or merge an unknown before the
 * unfolding runs, so this over- and under-approximates where the counter
 * depth applies), and for every unknown with a fact, the depth
 * [PCSatCommon.UnfoldRefute.counter_depth] reads off its facts and steps.
 * No solver is asked.
 *
 * Printed per unknown with a counter depth:
 *   PRED <name> counter_depth=<d>
 * and one line per input:
 *   FILE <path> unknowns=<n> with_facts=<m> counter=<k> max_depth=<d>
 * An input the reader refuses prints [FILE <path> ERROR <message>].
 *
 * With UNFOLD_GROUND=1 in the environment it also builds the unfoldings and
 * the goal resolvents as the preprocessor's pass does under its default
 * settings (depth 12, counter depth up to 128, the linear one-point rule,
 * linear unfolding, 20000 nodes, 4096 copies) and says which of them are
 * BINDER-FREE after the one-point rule: an unfolding with no quantifier is a
 * finite disjunction over the unknown's parameters alone, every fact and step
 * variable having been substituted away, so its tuples could be computed by
 * evaluation (forward, as ground Datalog) instead of handed to a solver.
 * Printed per unknown with an unfolding:
 *   UNF <name> depth=<d> facts_binder_free=<b> binder_free=<b>
 *     ground_tuples=<b> datalog=<b> nodes=<n>
 * ([facts_binder_free]: the first level, the facts alone) and per input:
 *   GROUND <path> unfoldings=<u> binder_free=<bu> facts_binder_free=<fu>
 *     ground_tuples=<gu> datalog=<du> resolvents=<r> over_binder_free=<ru>
 *     over_ground_tuples=<rg> over_datalog=<rd> binder_free_resolvents=<rb>
 *     build_s=<seconds>
 * [ground_tuples]: binder-free, and every disjunct fixes every parameter by
 * an equation to a closed term, so the unfolding IS a finite list of ground
 * tuples (each perhaps under a guard); binder-free alone may leave a
 * parameter unconstrained.  [datalog]: the facts alone are ground tuples and
 * every step computes its head and guard from its body's values
 * ([step_evaluable]), so the least model's tuples up to the depth are
 * reached by forward evaluation however many binders the symbolic unfolding
 * keeps.  [over_binder_free] counts the resolvents whose every unfolding is
 * binder-free (the goal's own pure part may still quantify, a law say) and
 * [binder_free_resolvents] those with no quantifier at all.
 *
 * Build and run from the repository root with
 *   dune build test/unfold_counter_census.exe && \
 *   ./_build/default/test/unfold_counter_census.exe FILE.smt2 *)
open Core
open Ast
module U = PCSatCommon.UnfoldRefute

let () =
  let file = (Sys.get_argv ()).(1) in
  try
    let pcsp =
      PCSP.Parser.from_smt2_file
        ~print:(fun _ -> ())
        ~inline:true ~skolem_pred:true file
    in
    let pcsp = PCSP.Problem.to_cnf pcsp in
    let senv = PCSP.Problem.senv_of pcsp in
    let clauses =
      match PCSP.Problem.clauses_of_opt pcsp with
      | None -> []
      | Some cls -> Set.to_list @@ ClauseSet.to_old_clause_set senv cls
    in
    let unknowns = Map.key_set senv in
    let classified =
      List.map clauses ~f:(fun c ->
          U.classify unknowns (ClauseOld.refresh_tvar c))
    in
    let facts =
      List.filter_map classified ~f:(function
        | `Fact (p, sorts, u, phi) -> Some (p, (sorts, u, phi))
        | _ -> None)
      |> Map.Poly.of_alist_multi
    in
    let steps =
      List.filter_map classified ~f:(function
        | `Step (p, h, bodies, phi) -> Some (p, (h, bodies, phi))
        | _ -> None)
      |> Map.Poly.of_alist_multi
    in
    let depths =
      Map.Poly.filter_mapi facts ~f:(fun ~key:p ~data:fs ->
          U.counter_depth fs
            (Option.value ~default:[] (Map.Poly.find steps p)))
    in
    Map.Poly.iteri depths ~f:(fun ~key ~data ->
        printf "PRED %s counter_depth=%d\n" (Ident.name_of_pvar key) data);
    printf "FILE %s unknowns=%d with_facts=%d counter=%d max_depth=%d\n" file
      (Map.Poly.length senv) (Map.Poly.length facts) (Map.Poly.length depths)
      (Map.Poly.fold depths ~init:0 ~f:(fun ~key:_ ~data acc -> Int.max acc data));
    if Option.is_some (Sys.getenv "UNFOLD_GROUND") then
      U.GroundCensus.report ~out:print_string ~label:file unknowns clauses
  with exn ->
    printf "FILE %s ERROR %s\n" file
      (String.substr_replace_all ~pattern:"\n" ~with_:" " (Exn.to_string exn))
