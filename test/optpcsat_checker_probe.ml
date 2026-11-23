(* Asks OptPCSat's maximality or minimality checker alone whether a given
   candidate is optimal for one predicate, without the improver that races it
   inside the optimizer, after the optimizer's own preprocessing.  A checker
   may only answer [OptSat] for a candidate that is optimal; [Unknown] is
   always allowed.  With [--not-optimal] the candidate is known not to be
   optimal and an [OptSat] fails the run (exit 1); [-v] traces the checker.
     optpcsat_checker_probe.exe [-v] [--not-optimal] <input.smt2>
       <candidate.sol> max|min <P> *)
open Core

let () =
  let flags, args =
    Array.to_list (Sys.get_argv ())
    |> List.partition_tf ~f:(String.is_prefix ~prefix:"-")
  in
  let verbose = List.mem flags "-v" ~equal:String.equal in
  let not_optimal = List.mem flags "--not-optimal" ~equal:String.equal in
  match args with
  | [ _; input; candidate; dir; pred ] ->
      let p = Ast.Ident.Tvar pred in
      (* the optimizer's own preprocessing before a check: tuples flattened,
         then the preprocessor with the target kept *)
      let pcsp =
        let module Preprocessor = Preprocessing.Preprocessor.Make (struct
          let config =
            Preprocessing.Preprocessor.Config.make true false 4 0 true
        end) in
        let pcsp =
          OptPCSat.TupleExtracter.extract_tuples
          @@ PCSP.Parser.from_smt2_file
               ~print:(fun _ -> ())
               ~inline:true ~skolem_pred:true input
        in
        let pcsp' = ref pcsp in
        (try
           ignore
           @@ Preprocessor.solve ~bpvs:(Set.Poly.singleton p)
                (fun ?(oracle = None) pcsp ->
                  ignore oracle;
                  pcsp' := pcsp;
                  Or_error.unimplemented "")
                pcsp
         with exn_ when not (Common.Timer.is_async exn_) -> ());
        !pcsp'
      in
      let theta =
        match SyGuS.Parser.solution_from_file candidate with
        | Ok defs -> Map.Poly.of_alist_exn defs
        | Error e -> Error.raise e
      in
      let config =
        Result.ok_or_failwith
          (OptPCSat.Config.of_yojson (`Assoc [ ("verbose", `Bool verbose) ]))
        |> OptPCSat.Config.instantiate_ext_files |> Or_error.ok_exn
      in
      let (module Checker : OptPCSat.OptimalityChecker.OptimalityCheckerType) =
        match dir with
        | "max" -> OptPCSat.MaximalityChecker.make config
        | "min" -> OptPCSat.MinimalityChecker.make config
        | _ -> failwith "direction must be max or min"
      in
      let delta = PCSP.Problem.senv_of pcsp in
      let res =
        Checker.check (None, PCSP.Params.new_id ()) p pcsp delta theta
      in
      print_endline
        (match res with
        | CHCOpt.Problem.OptSat _ -> "OptSat"
        | CHCOpt.Problem.Unknown -> "Unknown"
        | _ -> "other");
      if not_optimal && CHCOpt.Problem.is_maxsat res then (
        print_endline "FAILED: a candidate known not to be optimal was certified";
        exit 1)
  | _ ->
      prerr_endline
        "usage: optpcsat_checker_probe.exe [-v] [--not-optimal] <input.smt2> \
         <candidate.sol> max|min <P>";
      exit 2
