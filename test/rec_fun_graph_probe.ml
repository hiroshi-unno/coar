(* Instrument for the counted-recursion encoding ([PCSP.RecFunGraph]) on one
 * input; it answers a question about a run, not about the tree.
 *
 *   rec_fun_graph_probe.exe FILE MODE [LO HI]
 *
 * The problem is the input read with the unknowns the solver's forced-true
 * reading would define set [true] (the unknowns it finds every solution
 * makes true, computed as the solver computes them), or, for a MODE starting
 * with [orig-], the input as first read.  MODE:
 *   on | off     solve it with [recursive_functions.graph] on or off (no file
 *                name is passed to the solve, so no reading is repeated
 *                inside it) and print [VERDICT ...];
 *   on-check     [on] with [check_solution], so that the refutation and
 *                preprocessing checks report on stderr;
 *   print        print the encoded problem;
 *   sub LO HI    encode only the constraints at positions [LO, HI) of its
 *                formula list and solve with the encoding off;
 *   check        solve it unencoded, extend the solution by each graph
 *                unknown's graph ([encode ~graph_candidates:true]) and check
 *                every constraint of the encoded problem under it: one line
 *                per constraint Z3 finds INVALID or leaves UNDECIDED, then the
 *                solution checker's report.  By Lemma GRAPH no constraint can
 *                be invalid when the encoding is right.
 * Build and run from the repository root with
 *   dune build test/rec_fun_graph_probe.exe && ./_build/default/test/rec_fun_graph_probe.exe FILE MODE *)

open Core

let () =
  let file, mode, lo, hi =
    match Sys.get_argv () with
    | [| _; f; m |] -> (f, m, 0, Int.max_value)
    | [| _; f; m; lo; hi |] -> (f, m, Int.of_string lo, Int.of_string hi)
    | _ -> failwith "usage: rec_fun_graph_probe.exe FILE on|off|on-check|print|check|orig-...|sub LO HI"
  in
  let orig = String.is_prefix mode ~prefix:"orig" in
  let valid phi =
    (not (Z3Smt.Z3interface.may_not_return phi))
    &&
    match
      Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 1000)
        (Ast.LogicOld.get_fenv ()) phi
    with
    | `Valid -> true
    | _ -> false
  in
  let defined = ref [] in
  let _ =
    PCSP.Parser.from_smt2_file
      ~print:(fun _ -> ())
      ~inline:true ~skolem_pred:true ~define_forced_true:valid
      ~defined_true:defined file
  in
  let forced =
    if orig then [] else List.map !defined ~f:Ast.Ident.name_of_tvar
  in
  printf "forced: %s\n%!" (String.concat ~sep:" " forced);
  let p' =
    if orig then
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
        ~skolem_pred:true file
    else
    PCSP.Parser.from_smt2_file
      ~print:(fun _ -> ())
      ~inline:true ~skolem_pred:true ~define_true_names:forced file
  in
  (* [sub LO HI]: encode only the constraints at positions [LO, HI) of the
     problem's formula list, keep the rest, and solve with the encoding off *)
  let p', mode =
    if String.equal mode "sub" then (
      let phis = Set.to_list (PCSP.Problem.formulas_of ~full_clauses:false p') in
      let inside, outside =
        List.partition_tf (List.mapi phis ~f:(fun i x -> (i, x)))
          ~f:(fun (i, _) -> lo <= i && i < hi)
      in
      let params = PCSP.Problem.params_of p' in
      let sub =
        PCSP.Problem.of_formulas ~params
          (Set.Poly.of_list (List.map inside ~f:snd))
      in
      let enc, added = PCSP.RecFunGraph.encode sub in
      printf "sub [%d,%d) of %d: %d unknown(s)\n%!" lo hi (List.length phis)
        (List.length added);
      let eparams =
        { (PCSP.Problem.params_of enc) with PCSP.Params.fenv = params.fenv }
      in
      ( PCSP.Problem.of_formulas ~params:eparams
          (Set.union
             (PCSP.Problem.formulas_of ~full_clauses:false enc)
             (Set.Poly.of_list (List.map outside ~f:snd))),
        "off" ))
    else (p', if orig then String.chop_prefix_exn mode ~prefix:"orig-" else mode)
  in
  printf "unknowns %d constraints %d\n%!"
    (Map.Poly.length (PCSP.Problem.senv_of p'))
    (PCSP.Problem.num_constrs p');
  if String.equal mode "print" then (
    let p'', added = PCSP.RecFunGraph.encode p' in
    printf "encoded: %d unknown(s)\n%s\n" (List.length added)
      (PCSP.Problem.str_of p''))
  else
    let path = "config/solver/pcsat.json" in
    let cfg =
      match Yojson.Safe.from_file path with
      | `List [ `String _; obj ] -> (
          match PCSat.Config.of_yojson obj with
          | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
          | Error msg -> failwith msg)
      | _ -> failwith "config"
    in
    let (module S : PCSat.Solver.SolverType) =
      PCSat.Solver.make
        {
          cfg with
          PCSat.Config.recursive_functions =
            {
              cfg.recursive_functions with
              graph =
                (if String.equal mode "on" || String.equal mode "on-check"
                 then cfg.recursive_functions.graph
                 else Off);
            };
          check_solution = String.equal mode "on-check";
        }
    in
    if String.equal mode "check" then (
      (* the unencoded problem's solution, extended by each graph unknown's
         graph, checked against the encoded problem *)
      let (module S0 : PCSat.Solver.SolverType) =
        PCSat.Solver.make
          {
            cfg with
            PCSat.Config.recursive_functions =
              { cfg.recursive_functions with graph = Off };
            check_solution = true;
          }
      in
      match S0.solve ~filename:None p' with
      | Ok (PCSP.Problem.Sat sol, _) ->
          let enc, added = PCSP.RecFunGraph.encode ~graph_candidates:true p' in
          let params = PCSP.Problem.params_of enc in
          let sol =
            List.fold added ~init:sol ~f:(fun sol g ->
                let sorts =
                  List.map
                    (Ast.Logic.Sort.args_of (Map.Poly.find_exn params.PCSP.Params.senv g))
                    ~f:Ast.Logic.ExtTerm.to_old_sort
                in
                match PCSP.Params.candidate_atoms_at params g sorts with
                | Some (xs, atoms) ->
                    Map.Poly.set sol ~key:g
                      ~data:
                        (Ast.Logic.Term.mk_lambda (Ast.Logic.of_old_sort_env_list xs)
                           (Ast.Logic.ExtTerm.of_old_formula
                              (Ast.LogicOld.Formula.and_of atoms)))
                | None -> sol)
          in
          printf "encoded %d unknown(s); checking\n%!" (List.length added);
          let subst = Ast.Logic.Term.subst_rename_on_capture sol in
          List.iteri (Set.to_list (PCSP.Problem.formulas_of enc)) ~f:(fun i (uni_senv, phi) ->
              let mentions_graph =
                Set.exists (Ast.Logic.ExtTerm.fvs_of phi) ~f:(fun v ->
                    List.mem added v ~equal:Ast.Ident.tvar_equal)
              in
              let psi =
                Ast.Evaluator.simplify
                @@ Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
                     (subst phi)
              in
              match
                Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 20000)
                  (Ast.LogicOld.get_fenv ()) psi
              with
              | `Valid -> ()
              | `Invalid _ ->
                  printf "INVALID %d graph=%b %s\n%!" i mentions_graph
                    (Ast.LogicOld.Formula.str_of psi)
              | _ ->
                  printf "UNDECIDED %d graph=%b size=%d %s\n%!" i
                    mentions_graph
                    (Ast.LogicOld.Formula.ast_size psi)
                    (Ast.LogicOld.Formula.str_of psi));
          let r = PCSat.WitnessChecker.check_sat_solution ~id:None enc sol in
          printf "%s\n" (PCSat.WitnessChecker.str_of_report "encoded-sat" r)
      | _ -> printf "VERDICT unencoded not sat\n")
    else
    match S.solve ~filename:None p' with
    | Ok (PCSP.Problem.Sat _, _) -> printf "VERDICT sat\n"
    | Ok (PCSP.Problem.Unsat _, _) -> printf "VERDICT unsat\n"
    | Ok _ -> printf "VERDICT other\n"
    | Error e -> printf "VERDICT error %s\n" (Error.to_string_hum e)
