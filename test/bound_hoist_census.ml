(* Where can [refute_by_unfolding.solve_linear] and
 * [refute_by_unfolding.hoist_bounds] act?  A census, not a check: per input,
 * the clauses as read (put in clausal form, not preprocessed: predicate
 * elimination can remove or merge an unknown before the unfolding runs, so
 * this over- and under-approximates), unfolded as the preprocessor's
 * defaults do (depth 12, counter depth up to 128, size bound 20,000), once
 * without and once with the linear one-point rule.  No solver is asked.
 *
 * Printed per input:
 *   FILE <path> resolvents=<r> solved=<s> quant_off=<q0> quant_on=<q1>
 *        hoisted_off=<h0> hoisted_on=<h1>
 * where [s] counts the unknowns whose unfolding the rule changed (fewer bound
 * variables), [q0], [q1] the bound variables of the resolvents without and
 * with it, and [h0], [h1] the
 * bound atoms [BoundHoist.hoist_valid] adds to the prepared resolvents.  The
 * switches can act only where [r > 0]; the linear rule acts where [s > 0],
 * the hoisting where [h1 > 0].  An input the reader refuses prints
 * [FILE <path> ERROR <message>].
 *
 * Build and run from the repository root with
 *   dune build test/bound_hoist_census.exe && \
 *   ./_build/default/test/bound_hoist_census.exe FILE.smt2 *)
open Core
open Ast
open Ast.LogicOld
module U = PCSatCommon.UnfoldRefute
module B = PCSatCommon.BoundHoist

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
    let unf solve_linear =
      U.unfoldings ~solve_linear ~max_size:20000 ~counter_cap:128 ~linear:true
        ~depth:12 ~max_copies:4096 unknowns clauses
    in
    let u0 = unf false and u1 = unf true in
    let solved =
      Map.Poly.count
        (Map.Poly.merge u0 u1 ~f:(fun ~key:_ -> function
           | `Both ((_, l0), (_, l1)) ->
               Some
                 (Set.length (Formula.quantified_sort_env_of l0)
                 <> Set.length (Formula.quantified_sort_env_of l1))
           | `Left _ | `Right _ -> Some true))
        ~f:Fn.id
    in
    let rs0 = U.resolvents u0 unknowns clauses in
    let rs1 = U.resolvents u1 unknowns clauses in
    let quants rs =
      List.sum (module Int) rs ~f:(fun phi ->
          Set.length (Formula.quantified_sort_env_of phi))
    in
    let hoisted rs =
      List.sum
        (module Int)
        rs
        ~f:(fun phi -> List.length (snd (B.hoist_valid (U.prepare phi))))
    in
    printf
      "FILE %s resolvents=%d solved=%d quant_off=%d quant_on=%d \
       hoisted_off=%d hoisted_on=%d\n"
      file (List.length rs1) solved (quants rs0) (quants rs1) (hoisted rs0)
      (hoisted rs1)
  with exn ->
    printf "FILE %s ERROR %s\n" file
      (String.substr_replace_all ~pattern:"\n" ~with_:" " (Exn.to_string exn))
