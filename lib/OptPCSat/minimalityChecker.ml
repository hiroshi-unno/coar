(* Minimality check for one predicate of an OptPCSat solution: builds the
   auxiliary pfwCSP whose satisfiability certifies that no solution with a
   strictly smaller interpretation of the predicate exists, using the
   backward clauses of the problem's definite clauses with a well-founded
   predicate ranking the derivations, and solves it with the configured
   constraint solver.  It returns [OptSat] on [sat] and [Unknown] otherwise;
   [unsat] proves nothing here. *)
open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.Ident
open Ast.Logic

module Make (Config : Config.ConfigType) :
  OptimalityChecker.OptimalityCheckerType = struct
  let config = Config.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_module_name "MinimalityChecker"
  let _ = OptimalityChecker.Debug.set_enable config.verbose

  let pcsp_solver_of =
    let solvers = Hashtbl.Poly.create () in
    fun p ->
      Hashtbl.Poly.find_or_add solvers p ~default:(fun _ ->
          match ExtFile.unwrap config.opt_check_solver with
          | Ok cfg -> PCSPSolver.Solver.make cfg
          | Error exn -> Error.raise exn)

  let backward_of pysenv bwd_theta idx_map (nwf : Kind.nwf) exi_senv i
      (uni_senv, ps, ns, phi) =
    assert (Set.is_singleton ps);
    Debug.print @@ lazy "";
    Debug.print @@ lazy "";
    Debug.print_log ~tag:"*** backward_of"
    @@ lazy (Clause.str_of exi_senv (uni_senv, ps, ns, phi));
    let p_y, args_y =
      let p_y, args_y = Term.let_apps @@ List.hd_exn @@ Set.to_list ps in
      (fst @@ Term.let_var p_y, args_y)
    in
    let p_y_subst =
      Map.Poly.of_alist_exn
      @@ List.zip_exn
           (List.map ~f:(Term.let_var >> fst) args_y)
           (List.map ~f:fst @@ Map.Poly.find_exn pysenv p_y)
    in
    let p_xs, args_xs =
      List.unzip
      @@ List.map ~f:(fun (p, args) -> (fst @@ Term.let_var p, args))
      @@ List.map ~f:Term.let_apps @@ Set.to_list ns
    in
    let (_, _), sorts_0, pdom_0 = Map.Poly.find_exn idx_map p_y in
    let idxs, sortss, pdoms =
      List.unzip3 @@ List.map p_xs ~f:(Map.Poly.find_exn idx_map)
    in
    let pfs_senv, pfapps =
      let pf = OptimalityChecker.pn (Tvar "FNb") i in
      List.unzip
      @@ List.concat_mapi ~f:(fun j ((idx, p_x), arg_xs, sorts) ->
          List.mapi (List.zip_exn arg_xs sorts) ~f:(fun k (x, s) ->
              let pfi =
                OptimalityChecker.pnc
                  (OptimalityChecker.pnt (OptimalityChecker.pn pf j) p_x)
                  k
              in
              let pfi_sort = Sort.mk_fun @@ sorts_0 @ [ s; ExtTerm.SBool ] in
              let fn_args = args_y in
              let fn_ret = x in
              let pfapp =
                (None, ExtTerm.mk_var_app pfi @@ fn_args @ [ fn_ret ])
              in
              ((pfi, pfi_sort), ((pfi, (idx, j)), (pfapp, (fn_args, fn_ret))))))
      @@ List.zip3_exn idxs args_xs sortss
    in
    let wfs_senv, wfapps =
      List.unzip
      @@ List.map2_exn p_xs args_xs ~f:(fun p_x args_x ->
          let wf, wfsort, appterm =
            Kind.app_nwf_predicate nwf [] (p_y, args_y) (p_x, args_x)
          in
          ((wf, wfsort), appterm))
    in
    let exi_senv =
      Map.force_merge_list
        (* ~catch_dup:(fun (key, data1, data2) ->
            L.debug @@ sprintf "%s : %s != %s" (name_of_tvar key) (ExtTerm.str_of_sort data1) (ExtTerm.str_of_sort data2)) *)
        [
          exi_senv;
          Map.Poly.of_alist_exn
          @@ List.dedup_and_sort ~compare:Stdlib.compare pfs_senv;
          Map.Poly.of_alist_exn
          @@ List.dedup_and_sort ~compare:Stdlib.compare wfs_senv;
        ]
    in
    let fvs, pure_phi =
      let bound =
        Map.Poly.of_alist_exn
        @@ List.map
             (args_y @ List.concat args_xs)
             ~f:(fun t ->
               let v, _ = ExtTerm.let_var t in
               (v, Map.Poly.find_exn uni_senv v))
      in
      OptimalityChecker.apply_qelim_on_pure_formula bound exi_senv uni_senv
      @@ ExtTerm.neg_of phi
    in
    Debug.print_log ~tag:"pure_formula"
    @@ lazy (ExtTerm.str_of_formula exi_senv uni_senv pure_phi);
    assert (List.is_empty fvs);
    let pure_phi, sol_apply_map, pfapps, eqsubst =
      OptimalityChecker.filter_pfapps exi_senv uni_senv pfapps pure_phi
      @@ Map.of_list_exn
      @@ List.mapi (List.zip_exn p_xs args_xs) ~f:(fun j (_, args) ->
          let psi =
            ExtTerm.and_of
              [
                ExtTerm.mk_var_app (List.nth_exn pdoms j) @@ args;
                List.nth_exn wfapps j;
              ]
          in
          let phi = ExtTerm.mk_bool false in
          (j, (phi, psi)))
    in
    let constrs =
      let head =
        ExtTerm.subst eqsubst @@ ExtTerm.and_of @@ List.cons pure_phi
        @@ List.mapi (List.zip_exn p_xs args_xs) ~f:(fun j (_, _) ->
            let app_phi, dom_phi = Map.Poly.find_exn sol_apply_map j in
            match
              OptimalityChecker.check exi_senv uni_senv pure_phi app_phi
            with
            | Some true -> ExtTerm.mk_bool true
            | Some false -> dom_phi
            | None -> ExtTerm.or_of [ app_phi; dom_phi ])
      in
      Debug.print_log ~tag:"head"
      @@ lazy (ExtTerm.str_of_formula exi_senv uni_senv head);
      let bodys =
        let body =
          (* A functional predicate's application is kept only while its
             result variable still occurs in the head.  [filter_pfapps]
             substitutes a term of the application's arguments for that
             variable, which is sound as the CHOICE of the predicate as the
             graph of that term -- and then the application must go: kept as
             [FN(y, t(y))] it holds only where the solver's own [FN] happens
             to return [t(y)], a total [FN] can avoid that everywhere, and the
             clause becomes vacuous, so a non-minimal solution was certified
             minimal ([P(0)], [P(x) /\ x < 5 => P(x + 1)] with
             [P = 0 <= x <= 6]).  An application whose result variable never
             occurred in the head may go as well: the result occurs nowhere
             else and the predicate is total. *)
          let pfapps =
            let head_fvs = ExtTerm.fvs_of head in
            List.filter_map pfapps ~f:(fun (_, ((_, pfapp), (_, fnret))) ->
                if Set.mem head_fvs (fst @@ ExtTerm.let_var fnret) then
                  Some pfapp
                else None)
          in
          ExtTerm.subst eqsubst
          @@ ExtTerm.and_of
               [ ExtTerm.mk_var_app pdom_0 @@ args_y; ExtTerm.and_of pfapps ]
        in
        [ body ]
      in
      let head' =
        if Map.Poly.mem bwd_theta p_y then
          ExtTerm.or_of
            [ OptimalityChecker.apply_pred bwd_theta p_y args_y; head ]
        else head
      in
      List.map bodys ~f:(fun body ->
          ExtTerm.rename p_y_subst @@ ExtTerm.imply_of body head')
    in
    Debug.print_log ~tag:"backward_constrs:\n"
    @@ lazy
         (String.concat_map_list ~sep:"\n" constrs
            ~f:(ExtTerm.str_of_formula exi_senv uni_senv));
    let kind_map =
      Map.Poly.of_alist_exn
      @@ List.map ~f:(fun pf -> (pf, Kind.FN))
      @@ fst @@ List.unzip pfs_senv
    in
    let uni_senv =
      let tvs = ExtTerm.fvs_of (ExtTerm.and_of constrs) in
      Map.Poly.filter_keys uni_senv ~f:(Set.mem tvs)
    in
    (exi_senv, kind_map, (uni_senv, (p_y, constrs)))

  let init_bwd_theta_of exi_senv theta =
    Map.Poly.filter_mapi exi_senv ~f:(fun ~key:p_y ~data:sort ->
        if not @@ Map.Poly.mem theta p_y then None
        else
          let param_senv =
            List.map (Sort.args_of sort) ~f:(fun s ->
                (fst @@ ExtTerm.let_var @@ ExtTerm.mk_var (mk_fresh_tvar ()), s))
          in
          let pure_phi = ExtTerm.mk_bool false in
          Option.some @@ ExtTerm.mk_lambda param_senv pure_phi)

  let backward_clauses_of_bwd_theta pvars idx_map exi_senv uni_senv bwd_theta
      trans_cls =
    let has_trans_clause p =
      List.exists trans_cls ~f:(OptimalityChecker.head_is p)
    in
    List.filter_map pvars ~f:(fun (p_y, _) ->
        if has_trans_clause p_y || (not @@ Map.Poly.mem bwd_theta p_y) then None
        else
          let param_senv, pure_phi =
            let sol = Map.Poly.find_exn bwd_theta p_y in
            ExtTerm.let_lam sol
          in
          let constr =
            let body =
              let _, _, pdom_0 = Map.Poly.find_exn idx_map p_y in
              let args_y = List.map param_senv ~f:(fst >> ExtTerm.mk_var) in
              ExtTerm.and_of [ ExtTerm.mk_var_app pdom_0 @@ args_y ]
            in
            ExtTerm.imply_of body pure_phi
          in
          let uni_senv =
            Map.force_merge uni_senv @@ Map.Poly.of_alist_exn param_senv
          in
          Debug.print_log ~tag:"backward_clauses_of_bwd_theta"
          @@ lazy (ExtTerm.str_of_formula exi_senv uni_senv constr);
          Some (exi_senv, Map.Poly.empty, (uni_senv, (p_y, [ constr ]))))

  let backward_clauses_of pvars pysenv idx_map nwf theta exi_senv uni_senv defs
      =
    let trans_cls, start_cls =
      List.partition_tf defs ~f:(Quadruple.trd >> Fn.non Set.is_empty)
    in
    let bwd_theta =
      OptimalityChecker.bwd_theta_of
        ~init:(init_bwd_theta_of exi_senv theta)
        exi_senv start_cls
    in
    let init_clauses =
      backward_clauses_of_bwd_theta pvars idx_map exi_senv uni_senv bwd_theta
        trans_cls
    in
    let exi_senv, kind_map, uni_senv, phis =
      if List.is_empty defs && List.is_empty init_clauses then
        (exi_senv, Map.Poly.empty, uni_senv, [])
      else
        let exi_senvs, kind_maps, phis =
          List.unzip3 @@ init_clauses
          @ List.mapi trans_cls
              ~f:(backward_of pysenv bwd_theta idx_map nwf exi_senv)
        in
        let uni_senvs, phis = List.unzip phis in
        ( Map.force_merge_list (exi_senv :: exi_senvs),
          Map.force_merge_list kind_maps,
          Map.force_merge_list (uni_senv :: uni_senvs)
            ~catch_dup:(fun (key, data1, data2) ->
              print_endline
              @@ sprintf "%s : %s != %s" (name_of_tvar key)
                   (ExtTerm.str_of_sort data1)
                   (ExtTerm.str_of_sort data2)),
          phis )
    in
    let exi_senv, phis =
      let exi_senvs, phiss =
        List.unzip
        @@ List.mapi ~f:(fun i phis ->
            let args, sargs =
              let p = fst @@ List.hd_exn phis in
              List.unzip @@ Map.Poly.find_exn pysenv p
            in
            let args = List.map args ~f:ExtTerm.mk_var in
            let phis = List.map ~f:snd phis in
            OptimalityChecker.mk_tseitin_pred_clause (i + 1) (args, sargs)
              exi_senv phis)
        @@ List.classify (fun (p1, _) (p2, _) -> Stdlib.(p1 = p2)) phis
      in
      (Map.force_merge_list exi_senvs, List.concat phiss)
    in
    Debug.print_log ~tag:"backward constrs"
    @@ lazy
         (sprintf "\n*** %s\n"
         @@ String.concat_map_list ~sep:"\n*** " phis
              ~f:(ExtTerm.str_of_formula exi_senv uni_senv));
    ( exi_senv,
      kind_map,
      OptimalityChecker.to_cnf_clauses exi_senv uni_senv @@ ExtTerm.and_of phis
    )

  let check_min (messenger, id) p pcsp senv theta =
    let pvars = OptimalityChecker.pvars_of p senv in
    Debug.print_log ~tag:"check_min"
    @@ lazy ("source pcsp:\n" ^ PCSP.Problem.str_of pcsp ^ "\n");
    Debug.print_log ~tag:"pvar id"
    @@ lazy
         (sprintf "%s"
         @@ String.concat_mapi_list ~sep:"," pvars ~f:(fun i (var, _) ->
             sprintf "%d:%s" i @@ name_of_tvar var));
    let idxs = OptimalityChecker.idxs_of pvars in
    let idx_map = Map.Poly.of_alist_exn idxs in
    let (pi, _), sorts_p, _ =
      let pinfo = Map.Poly.find_exn idx_map p in
      pinfo
    in
    let nwf : Kind.nwf =
      {
        name = Tvar (sprintf "WF%d" pi);
        sorts_shared = [];
        sorts_map = Hashtbl.Poly.create ();
        max_pri = (* dummy *) 0;
        sigma = (* dummy *) Map.Poly.empty;
        trunc = (* dummy *) Fn.id;
        acc_set = (* dummy *) Set.Poly.empty;
        priority_switch = None;
      }
    in
    List.iter idxs ~f:(fun (key, (_, data, _)) ->
        Hashtbl.Poly.set nwf.sorts_map ~key ~data);
    let kind_map = Kind.kind_map_of_nwf nwf in
    let pdom_senv =
      let pdoms =
        Map.Poly.of_alist_exn
        @@ List.map idxs ~f:(fun (p, (_, sorts, pdom)) ->
            (p, (pdom, Sort.mk_fun @@ sorts @ [ ExtTerm.SBool ])))
      in
      Map.Poly.of_alist_exn
      @@ List.dedup_and_sort ~compare:Stdlib.compare
      @@ snd @@ List.unzip @@ Map.Poly.to_alist pdoms
    in
    let pysenv = OptimalityChecker.pysenv_of pvars in
    let wsenv = mk_fresh_sort_env_list sorts_p in
    let w = List.map wsenv ~f:(fst >> ExtTerm.mk_var) in
    let uni_senv =
      Map.Poly.of_alist_exn
      @@ Map.Poly.fold pysenv ~init:wsenv ~f:(fun ~key:_ ~data:pys acc ->
          pys @ acc)
    in
    let exi_senv = Map.force_merge pdom_senv senv in
    let pcsp =
      PCSP.Problem.of_clauses ~params:(PCSP.Problem.params_of pcsp)
      @@ Set.Poly.map ~f:(fun c ->
          let params, ps, ns, phi = Clause.refresh_pvar_args senv c in
          (Map.force_merge uni_senv params, ps, ns, phi))
      @@ PCSP.Problem.clauses_of @@ PCSP.Problem.to_cnf
      @@ PCSP.Problem.to_nnf pcsp
    in
    Debug.print_log ~tag:"pcsp" @@ lazy ("\n" ^ PCSP.Problem.str_of pcsp);
    let goal =
      let constr =
        let p_sol = Map.Poly.find_exn theta p in
        let _, _, dom_p = Map.Poly.find_exn idx_map p in
        ExtTerm.imply_of
          (ExtTerm.beta_reduction (Term.mk_apps p_sol w))
          (ExtTerm.mk_var_app dom_p w)
      in
      Debug.print_log ~tag:"goal"
      @@ lazy (ExtTerm.str_of_formula exi_senv uni_senv constr);
      Set.Poly.map ~f:(fun (ps, ns, phi) -> (uni_senv, ps, ns, phi))
      @@ ExtTerm.cnf_of exi_senv uni_senv
      @@ ExtTerm.nnf_of constr
    in
    let exi_senv1, kind_map1, trans_clauses =
      backward_clauses_of pvars pysenv idx_map nwf theta exi_senv uni_senv
      @@ OptimalityChecker.defs_of pcsp
    in
    let kind_map = Map.force_merge_list [ kind_map; kind_map1 ] in
    let exi_senv = exi_senv1 in
    let pcsp' =
      let clauses =
        (* A whole-clause-set pass once stood here, over the constructed problem:
        for a functional predicate's application in a clause body it derived
        the application's result variable from the clause's own equations,
        substituted it, and dropped the application.  It was removed the day
        after it was written, by the same rework that produced the
        per-application quantifier-elimination filter this file still uses,
        and NEITHER name on the original line survives -- so this is a record
        of what stood here, not a call that can be switched back on. *)
        Set.union trans_clauses goal
      in
      let params =
        PCSP.Params.make ~kind_map
          ~fenv:(PCSP.Problem.fenv_of pcsp)
          ~declared_measures:(PCSP.Problem.params_of pcsp).declared_measures
          ~dtenv:(PCSP.Problem.dtenv_of pcsp)
          ~id ~messenger exi_senv
      in
      PCSP.Problem.of_formulas ~params
      @@ PCSP.Problem.formulas_of
      @@ PCSP.Problem.of_clauses ~params clauses
    in
    let bpvs =
      Set.filter ~f:OptimalityChecker.is_ptseitin @@ Map.key_set exi_senv
    in
    (* Solver.reset (); *)
    let (module Solver : PCSPSolver.Solver.SolverType) = pcsp_solver_of p in
    match Solver.solve ~bpvs pcsp' with
    | Ok (PCSP.Problem.Sat _, _) -> CHCOpt.Problem.OptSat theta
    | _ -> CHCOpt.Problem.Unknown

  let check ?(only_simple = false) (messenger, id) p pcsp senv theta =
    let pcsp = OptimalityChecker.elim_clauses pcsp in
    OptimalityChecker.set_id id;
    Debug.set_id id;
    if OptimalityChecker.simple_check ~is_max:false p senv theta then
      CHCOpt.Problem.OptSat theta
    else if only_simple then CHCOpt.Problem.Unknown
    else check_min (messenger, id) p pcsp senv theta
end

let make config =
  (module Make (struct
    let config = config
  end) : OptimalityChecker.OptimalityCheckerType)
