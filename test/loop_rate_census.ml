(* Where can [loop_rate_terms] act?  A census, not a check: the input is read
 * and preprocessed as the constraint solver does before its coordinator sees
 * it (the preprocessor configuration given,
 * [config/pcsat/preprocessor/enable.json] by default), and for every unknown
 * the array template would be built for (a Bool-valued ordinary predicate),
 * the terms [Template.PredicateArrays.loop_rate_terms] offers are computed
 * exactly as the template computes them (cap 8, bisection bound 16, 1 s per
 * question, 5 s per predicate).  No synthesis runs.
 *
 * Printed per predicate with a self-loop clause:
 *   PRED <name> loops=<self-loop clauses> questions=<n> secs=<wall> terms=<t1; t2; ...>
 * and one line per input:
 *   FILE <path> unknowns=<n> looping=<m> with_terms=<k> terms=<total> questions=<n> secs=<wall>
 * An input the reader or the preprocessor refuses prints [FILE <path> ERROR <message>].
 *
 * Build and run from the repository root with
 *   dune build test/loop_rate_census.exe && \
 *   ./_build/default/test/loop_rate_census.exe FILE.smt2 [PREPROCESSOR.json] *)
open Core
open Ast
open Ast.LogicOld

let () =
  let args = Sys.get_argv () in
  let file = args.(1) in
  let pre_cfg =
    if Array.length args > 2 then args.(2)
    else "./config/pcsat/preprocessor/enable.json"
  in
  try
    let pcsp =
      PCSP.Parser.from_smt2_file
        ~print:(fun _ -> ())
        ~inline:true ~skolem_pred:true file
    in
    let cfg =
      match
        Preprocessing.Preprocessor.Config.load_ext_file
          (Common.Util.ExtFile.Filename pre_cfg)
      with
      | Ok (Common.Util.ExtFile.Instance c) -> c
      | Ok _ -> failwith "config not loaded"
      | Error e -> failwith (Error.to_string_hum e)
    in
    let (module P) = Preprocessing.Preprocessor.make cfg in
    let pcsp =
      if cfg.clauses.relativise_prop_positions then
        PCSP.Problem.relativise_prop_positions pcsp
      else pcsp
    in
    let _, pcsp = P.preprocess ~normalize_params:true pcsp in
    let senv = PCSP.Problem.senv_of pcsp in
    let fenv = PCSP.Problem.fenv_of pcsp in
    let clauses =
      match PCSP.Problem.clauses_of_opt pcsp with
      | None -> []
      | Some cls -> Set.to_list @@ ClauseSet.to_old_clause_set senv cls
    in
    let questions = ref 0 in
    let check phis =
      incr questions;
      match
        Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 1000) fenv phis
      with
      | `Unsat -> false
      | _ -> true
    in
    let t_file = Core_unix.gettimeofday () in
    let looping = ref 0 and with_terms = ref 0 and total = ref 0 in
    Map.Poly.iteri senv ~f:(fun ~key:tvar ~data ->
        if PCSP.Problem.is_bool_valued_ord_pred pcsp tvar then
          let pvar = Ident.tvar_to_pvar tvar in
          let is_p = function
            | Atom.App (Predicate.Var (p, _), _, _) -> Ident.pvar_equal p pvar
            | _ -> false
          in
          let loops =
            List.count clauses ~f:(fun (_, ps, ns, _) ->
                Set.length ps = 1
                && Set.for_all ps ~f:is_p
                && Set.count ns ~f:is_p = 1)
          in
          if loops > 0 then (
            incr looping;
            let q0 = !questions in
            let t0 = Core_unix.gettimeofday () in
            let sorts =
              List.map ~f:Logic.ExtTerm.to_old_sort @@ Logic.Sort.args_of data
            in
            let terms =
              Template.PredicateArrays.loop_rate_terms ~limit:8 ~bound:16
                ~deadline:(t0 +. 5.) ~check ~pvar
                ~params:(sort_env_list_of_sorts sorts)
                clauses
            in
            if not (List.is_empty terms) then incr with_terms;
            total := !total + List.length terms;
            printf "PRED %s loops=%d questions=%d secs=%.2f terms=%s\n"
              (Ident.name_of_tvar tvar) loops (!questions - q0)
              (Core_unix.gettimeofday () -. t0)
              (String.concat ~sep:"; " (List.map terms ~f:Term.str_of))));
    printf
      "FILE %s unknowns=%d looping=%d with_terms=%d terms=%d questions=%d \
       secs=%.2f\n"
      file (Map.Poly.length senv) !looping !with_terms !total !questions
      (Core_unix.gettimeofday () -. t_file)
  with exn ->
    printf "FILE %s ERROR %s\n" file
      (String.substr_replace_all ~pattern:"\n" ~with_:" " (Exn.to_string exn))
