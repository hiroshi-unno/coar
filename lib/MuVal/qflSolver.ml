open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld

(* The QFL / supermartingale half of what used to be one 3,433-line functor in
   [MuVal.Solver].  Of that file's nineteen muCLP-side
   definitions this half referenced exactly one, the ten-line [pcsp_solver]
   helper, which is duplicated below rather than threaded through -- the coupling
   cost more than the ten lines.  [MuVal.Solver] re-exports [solve_qfl], so no
   caller changes. *)
module Make (Cfg : Config.ConfigType) = struct
  let config = Cfg.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  (* [integrate_all constrs]: every integral [unif r. F] of the constraints
     replaced by its closed form ([QFL.Unif.integrate], which refuses an
     integrand it cannot integrate exactly).  Applied to every constraint list
     just before it becomes a PQE problem: by then each unknown has been
     replaced by its template, so an integrand is a piecewise polynomial in
     the integration variable, and no PQE solver sees the symbol.  The
     closed form is exact, so a certificate for the integrated constraints is
     one for the constraints with the integrals. *)
  let integrate_all =
    (* the draws ([QFL.Moments]: geometric, Poisson, normal samples) and the
       integrals, alternately, until neither is left: an integral inside a
       draw is integrated first and the draw's body is then a polynomial in
       its sample, and conversely; nesting is finite, so this ends *)
    let rec both phi =
      let phi' =
        QFL.Moments.integrate_formula (QFL.Unif.integrate_formula phi)
      in
      if QFL.Unif.formula_mentions phi' || QFL.Moments.formula_mentions phi'
      then both phi'
      else phi'
    in
    List.map ~f:both

  let pcsp_solver ~primal (* ToDo *) =
    let open Or_error in
    ExtFile.unwrap
      (if primal then config.pcsp_solver_primal else config.pcsp_solver_dual)
    >>= fun cfg ->
    PCSPSolver.Solver.(
      Ok
        (module Make (struct
          let config = cfg
        end) : SolverType))

  (* [primal_runs_native_pqe ()]: the primal constraint solver is the PQE
     solver with CoAR's native encoding ([Native] or [Native_then_external]),
     the only back end that asks the fixed-multiplier stage.  With any other
     (PolyQEnt run as an external tool, PCSat) the stage never acts, so a
     copy forcing its position computes exactly what the base copy computes
     and is not forked ([fixed_multipliers_race]). *)
  let primal_runs_native_pqe () =
    match ExtFile.unwrap config.pcsp_solver_primal with
    | Ok (PCSPSolver.Config.PolyQEnt c) -> (
        match c.backend with
        | PolyQEnt.Config.External -> false
        | Native | Native_then_external -> true)
    | Ok _ | Error _ -> false

  (* the constraint solver a configuration file describes, for a step that
     uses a solver other than the two of the configuration *)
  let pcsp_solver_of_file path =
    let open Or_error.Monad_infix in
    PCSPSolver.Config.load_ext_file (ExtFile.Filename path)
    >>= ExtFile.unwrap
    >>= fun cfg ->
    Ok
      (module PCSPSolver.Solver.Make (struct
        let config = cfg
      end) : PCSPSolver.Solver.SolverType)

  (** validity checking for Quantitative Fixpoint Logic *)

  (* [templates_for ~has_unif]: the template shapes of a bound check.  Without
     an integral, exactly [config.qfl.templates]: a problem with no [unif] is
     solved as the configuration says.  With one, the configuration's shapes
     with every condition taken from the body's own guards -- no template
     condition ([num_conds = 0]) in the pre-fixpoint, ranking and
     post-fixpoint templates, the input's if-then-else kept ([use_orig_ite]),
     and no guard in the under-approximation ([cond_degree = None]); the term
     degrees and every other field are the configuration's.

     Why: the closed form of [unif r. F] is exact only when each guard of the
     integrand is [alpha + beta * r >= 0] with [beta] a constant, for then the
     breakpoint [-alpha / beta] is a term of the state variables and the
     integral splits there.  A template condition [c0 + c1 * x >= 0] with
     unknown [c1], met at a point [x + 3r - 2], has [beta = 3 * c1]: the
     breakpoint is a rational function of the template's parameters and the
     integration refuses.  Inside a body-guard template every guard is one of
     the input's own, instantiated at the point of application, so its
     coefficient of [r] is a product of the input's constants and the
     integral is computed exactly.  Guarantees: the template shapes, never the
     verdict, change -- a certificate found under either is checked by the
     same constraints, so soundness is the bound checker's.  A configuration
     with conditions of degree 0 or an integral at a point free of [r] would
     integrate without this; it is overridden anyway, since a problem's
     integrals are the trigger, not their shapes. *)
  let templates_for ~has_unif : QflConfig.templates =
    if not has_unif then config.qfl.templates
    else
      let body_guards (t : QflConfig.quant_template) =
        { t with num_conds = 0; use_orig_ite = true }
      in
      let templates = config.qfl.templates in
      {
        templates with
        prefp = body_guards templates.prefp;
        rank = body_guards templates.rank;
        postfp = body_guards templates.postfp;
        underapprox = { templates.underapprox with cond_degree = None };
      }

  (* [fixed_leaf_of t args]: the leaves of a body over [args] that the
     template [t] keeps as themselves ([fix_exit_leaves]): those applying no
     function variable at all (no predicate of the system, nor [min]/[max]),
     sampling nothing, and over [args] only, so that the leaf is a closed
     real term of the state, the body's own value there.  Off, none. *)
  let fixed_leaf_of (t : QflConfig.quant_template) (args : sort_env_list) =
    if not t.fix_exit_leaves then fun _ -> false
    else
      let argvs = Set.Poly.of_list @@ List.map args ~f:fst in
      fun leaf ->
        Set.is_empty (Term.fvar_apps_of leaf)
        && (not (QFL.Moments.sample_term_mentions leaf))
        && Set.is_subset (Term.tvs_of leaf) ~of_:argvs

  (* [config] with its template shapes replaced by [templates]; the three
     template-building functions below shadow [config] with it, so their
     template shapes are the caller's per-problem choice and every other
     field is the configuration's *)
  let with_templates templates =
    { config with qfl = { config.qfl with templates } }

  let underapprox_of ~templates (pred : QFL.Pred.t) =
    let config = with_templates templates in
    let cond, template =
      Templ.underapprox_of
        ~cond_degree:config.qfl.templates.underapprox.cond_degree
        ~term_degree:config.qfl.templates.underapprox.term_degree pred.args
        pred.body
    in
    ( cond,
      template.templ_params,
      template.templ_constrs,
      { pred with body = template.quant_pred } )

  let delta_of (preds : QFL.Pred.t list) =
    let zero =
      Map.Poly.of_alist_exn
        (List.map preds ~f:(fun pred ->
             (pred.name, (pred.args, T_real.rzero ()))))
    in
    List.map preds ~f:(fun pred ->
        QFL.Pred.simplify
          {
            pred with
            body =
              (let rec aux = function
                 | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _) ->
                     T_bool.mk_if_then_else cond (aux t1) (aux t2)
                 | Term.FunApp
                     ( FVar ((Ident.Tvar ("min" | "max") as fvar), sargs, sret),
                       args,
                       _ ) ->
                     Term.mk_fvar_app fvar sargs sret (List.map args ~f:aux)
                 | t ->
                     Normalizer.normalize_term
                     @@ T_real.mk_rsub t (Term.subst_funcs zero t)
               in
               aux pred.body);
          })

  let str_of_sol (name, (args, quant_pred)) =
    sprintf "%s %s |-> %s" (Ident.name_of_tvar name)
      (str_of_sort_env_list Term.str_of_sort args)
      (Term.str_of quant_pred)

  let str_of_templ templ = String.concat_map_list ~sep:", " ~f:str_of_sol templ

  let print_templ templ =
    List.iter templ ~f:(fun (name, (args, quant_pred)) ->
        Debug.print @@ lazy (str_of_sol (name, (args, quant_pred))))

  let str_of_inv_sol (name, (args, pred)) =
    sprintf "%s %s |-> %s" (Ident.name_of_tvar name)
      (str_of_sort_env_list Term.str_of_sort args)
      (Formula.str_of pred)

  let print_inv_templ templ =
    List.iter templ ~f:(fun (name, (args, pred)) ->
        Debug.print @@ lazy (str_of_inv_sol (name, (args, pred))))

  (* Template coefficients, weights and epsilons below are prefixed fresh
     names ([r], [p], [eps], [r_], [q_]) placed in constraints that also
     mention the program's variables.  A prefixed name is the prefix followed
     by a global counter and is not fresh against a name the input spells, so
     a program variable [r1] -- quantified over every state -- would be
     identified with a parameter chosen once.  These are the names such a
     parameter must avoid: every predicate, its arguments and the variables of
     its body. *)
  let names_of_preds (preds : QFL.Pred.t list) =
    Set.Poly.union_list
    @@ List.map preds ~f:(fun (pred : QFL.Pred.t) ->
        Set.add
          (Set.union
             (Set.Poly.of_list (List.map pred.args ~f:fst))
             (Term.tvs_of pred.body))
          pred.name)

  (* [names_of_preds] of the problem's predicates together with the problem's
     parameters, as a membership test built once. *)
  let taken_in_problem (qfl : QFL.Problem.t) param_senv =
    let names =
      lazy
        (Set.union (names_of_preds qfl.preds)
           (Set.Poly.of_list (List.map param_senv ~f:fst)))
    in
    fun v -> Set.mem (Lazy.force names) v

  (* [num_conds], [cond_degree], [zero_reward]: the [QflConfig.Cache_after] payload *)
  let gen_cache_constr ~num_conds ~cond_degree ~zero_reward for_prefp
      (preds : QFL.Pred.t list) fsub pareto_cache =
    let rel =
      match for_prefp with First _ -> Formula.geq | Second _ -> Formula.leq
    in
    let pc_templ_params = ref Map.Poly.empty in
    let pc_constrs =
      List.concat_map preds ~f:(fun pred ->
          match Ident.name_of_tvar pred.name with
          | "Inv" ->
              let lookup name =
                List.find_exn ~f:(fun pred ->
                    String.(Ident.name_of_tvar (fst pred) = name))
                >> snd
              in
              let post =
                let post =
                  lookup "Post"
                    (List.map preds ~f:(fun pred ->
                         (pred.name, (pred.args, pred.body)))
                    @ Map.Poly.to_alist fsub)
                in
                Term.rename
                  (ren_of_sort_env_list (fst post) pred.args)
                  (snd post)
              in
              let post_inv_list =
                List.filter_map pareto_cache ~f:(function
                  | None -> None
                  | Some sol ->
                      let post = lookup "Post" sol in
                      let inv = lookup "Inv" sol in
                      Some
                        ( Term.rename
                            (ren_of_sort_env_list (fst post) pred.args)
                            (snd post),
                          Term.rename
                            (ren_of_sort_env_list (fst inv) pred.args)
                            (snd inv) ))
              in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "finding an inductive invariant for the new \
                       postcondition [%s] using the pareto cache:\n\
                      \  %s"
                      (Term.str_of post)
                      (String.concat ~sep:"\n  "
                         (List.map post_inv_list ~f:(fun (post, inv) ->
                              sprintf "Post |-> %s, Inv |-> %s"
                                (Term.str_of post) (Term.str_of inv)))));
              let posts, invs = List.unzip post_inv_list in
              let atoms =
                Set.concat_map ~f:(function
                  | Atom.App (Psym T_bool.(Eq | Neq), [ t1; t2 ], _) ->
                      Set.Poly.of_list
                        [ T_real.mk_rlt t1 t2; T_real.mk_rgt t1 t2 ]
                  | atm -> Set.Poly.singleton atm)
                @@ Set.Poly.union_list
                @@ Tuple2.uncurry Set.union (Term.atoms_of post)
                   :: List.map posts
                        ~f:(Term.atoms_of >> Tuple2.uncurry Set.union)
              in
              if false then
                Debug.print ~id:None
                @@ lazy
                     (sprintf "atoms involved in pareto cache:\n%s"
                     @@ String.concat_map_set ~sep:", " ~f:Atom.str_of atoms);
              let taken =
                let names =
                  lazy
                    (Set.Poly.union_list
                       (names_of_preds preds :: Term.tvs_of post
                       :: List.map (posts @ invs) ~f:Term.tvs_of))
                in
                fun v -> Set.mem (Lazy.force names) v
              in
              let r =
                if zero_reward then T_real.rzero ()
                else
                  Term.mk_var
                    (Ident.mk_fresh_tvar_avoiding ~prefix:"r" ~taken ())
                    T_real.SReal
              in
              let ps, ws, wss, w_constrs =
                if true (*ToDo*) then (
                  (* assume that all the postconditions are piecewise constant and have the same brancing structure *)
                  let rec get_leaf_consts = function
                    | Term.FunApp (T_bool.IfThenElse, [ _; t1; t2 ], _) ->
                        get_leaf_consts t1 @ get_leaf_consts t2
                    | t -> [ t ]
                  in
                  (*let rec replace_leaf_consts ts = function
                          | Term.FunApp
                              (T_bool.IfThenElse, [ cond; t1; t2 ], info) ->
                              let t1, ts = replace_leaf_consts ts t1 in
                              let t2, ts = replace_leaf_consts ts t2 in
                              ( Term.FunApp
                                  (T_bool.IfThenElse, [ cond; t1; t2 ], info),
                                ts )
                          | _ -> (List.hd_exn ts, List.tl_exn ts)
                        in*)
                  let ws = get_leaf_consts post in
                  Debug.print ~id:None
                  @@ lazy
                       (sprintf "leaf constants in [%s]:\n  %s"
                          (Term.str_of post)
                       @@ String.concat_map_list ~sep:", " ~f:Term.str_of ws);
                  let ps =
                    List.map ws ~f:(fun _ ->
                        Term.mk_var
                          (Ident.mk_fresh_tvar_avoiding ~prefix:"p" ~taken ())
                          T_real.SReal)
                  in
                  let wss =
                    List.map posts ~f:(fun post ->
                        let ws = get_leaf_consts post in
                        Debug.print ~id:None
                        @@ lazy
                             (sprintf "leaf constants in [%s]:\n  %s"
                                (Term.str_of post)
                             @@ String.concat_map_list ~sep:", " ~f:Term.str_of
                                  ws);
                        ws)
                  in
                  (ps, ws, wss, []))
                else
                  let ps, ws =
                    List.unzip
                    @@ List.init (num_conds + 1)
                         ~f:(fun _i ->
                           let p =
                             Term.mk_var
                               (Ident.mk_fresh_tvar ~prefix:(Some "p") ())
                               T_real.SReal
                           in
                           let w = Ident.mk_fresh_tvar ~prefix:(Some "w") () in
                           pc_templ_params :=
                             Map.add_exn !pc_templ_params ~key:w
                               ~data:T_real.SReal;
                           (p, Term.mk_var w T_real.SReal))
                  in
                  let wss =
                    List.map posts ~f:(fun _ ->
                        List.init (num_conds + 1)
                          ~f:(fun _i ->
                            let w = Ident.mk_fresh_tvar ~prefix:(Some "w") () in
                            pc_templ_params :=
                              Map.add_exn !pc_templ_params ~key:w
                                ~data:T_real.SReal;
                            Term.mk_var w T_real.SReal))
                  in
                  let w_constrs =
                    let conds =
                      List.init (num_conds + 1)
                        ~f:(fun _i ->
                          let templ =
                            Templ.mk_affine
                            @@ Templ.terms_of cond_degree
                                 pred.args
                          in
                          pc_templ_params :=
                            Map.force_merge !pc_templ_params templ.templ_params;
                          templ.quant_pred)
                    in
                    let w = Templ.gen_quant_pc_template conds ws in
                    Debug.print ~id:None
                    @@ lazy
                         (sprintf "generated weight template for [%s]:\n%s"
                            (Term.str_of post) (Term.str_of w));
                    rel w post
                    :: List.map2_exn wss posts ~f:(fun ws post ->
                        let w = Templ.gen_quant_pc_template conds ws in
                        Debug.print ~id:None
                        @@ lazy
                             (sprintf "generated weight template for [%s]:\n%s"
                                (Term.str_of post) (Term.str_of w));
                        rel post w)
                  in
                  (ps, ws, wss, w_constrs)
              in
              let pres =
                (if zero_reward then []
                 else [ Formula.geq r (T_real.rzero ()) ])
                @ Formula.leq
                    (T_real.mk_rsum (T_real.rzero ()) ps)
                    (T_real.rone ())
                  :: List.map ps ~f:(fun p -> Formula.geq p (T_real.rzero ()))
              in
              w_constrs
              @ List.map
                  ~f:
                    (Formula.subst_funcs
                       (match for_prefp with
                       | First prefp_sub -> prefp_sub
                       | Second
                           ( _prefp_templ_preds,
                             _rank_templ_preds,
                             postfp_templ_preds,
                             _ua_preds_delta ) ->
                           Map.Poly.of_alist_exn postfp_templ_preds))
              @@
              if false then (
                let param_inv = Ident.mk_fresh_tvar ~prefix:(Some "inv") () in
                let param_invs =
                  List.map invs ~f:(fun _ ->
                      Ident.mk_fresh_tvar ~prefix:(Some "inv") ())
                in
                pc_templ_params :=
                  Map.force_merge !pc_templ_params
                    (Map.Poly.of_alist_exn
                    @@ (param_inv, T_real.SReal)
                       :: List.map param_invs ~f:(fun p -> (p, T_real.SReal)));
                (Formula.mk_imply
                   (Formula.and_of @@ pres
                   @ List.map2_exn param_invs wss ~f:(fun param_inv ws ->
                       rel
                         (Term.mk_var param_inv T_real.SReal)
                         (T_real.mk_rsum r
                            (List.map2_exn ps ws ~f:T_real.mk_rmul))))
                @@ rel
                     (Term.mk_var param_inv T_real.SReal)
                     (T_real.mk_rsum r @@ List.map2_exn ps ws ~f:T_real.mk_rmul)
                )
                :: rel
                     (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                     (Term.mk_var param_inv T_real.SReal)
                :: List.map2_exn param_invs invs ~f:(fun param_inv inv ->
                    rel (Term.mk_var param_inv T_real.SReal) inv))
              else
                [
                  Formula.mk_imply
                    (Formula.and_of @@ pres
                    @ List.map2_exn invs wss ~f:(fun inv ws ->
                        rel inv
                          (T_real.mk_rsum r
                          @@ List.map2_exn ps ws ~f:T_real.mk_rmul)))
                  @@ rel
                       (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                       (T_real.mk_rsum r
                       @@ List.map2_exn ps ws ~f:T_real.mk_rmul);
                ]
          | "Post" -> []
          | _ -> (
              match for_prefp with
              | First prefp_sub ->
                  List.map ~f:(Formula.subst_funcs prefp_sub)
                  @@ List.map (Term.elim_min_max_list pred.body) ~f:(fun body ->
                      rel
                        (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                        body)
              | Second
                  ( prefp_templ_preds,
                    rank_templ_preds,
                    postfp_templ_preds,
                    (ua_preds_delta : QFL.Pred.t list) ) ->
                  let postfp_args, postfp_body =
                    List.Assoc.find_exn ~equal:Stdlib.( = ) postfp_templ_preds
                      pred.name
                  in
                  let prefp_args, prefp_body =
                    List.Assoc.find_exn ~equal:Stdlib.( = ) prefp_templ_preds
                      pred.name
                  in
                  let rank_args, rank_body =
                    List.Assoc.find_exn ~equal:Stdlib.( = ) rank_templ_preds
                      pred.name
                  in
                  let ua_pred_delta =
                    List.find_exn ua_preds_delta ~f:(fun pred' ->
                        Stdlib.( = ) pred'.name pred.name)
                  in
                  let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
                  Formula.leq postfp_body
                    (Term.rename
                       (LogicOld.ren_of_sort_env_list prefp_args postfp_args)
                       prefp_body)
                  :: (List.map
                        ~f:
                          (Formula.subst_funcs
                             (Map.Poly.of_alist_exn postfp_templ_preds))
                     @@ List.map (Term.elim_min_max_list pred.body)
                          ~f:(fun body ->
                            Formula.geq body
                              (Term.fvar_app_of_senv pred.name pred.args
                                 T_real.SReal)))
                  @ List.map
                      ~f:
                        (Formula.subst_funcs
                           (Map.Poly.of_alist_exn prefp_templ_preds))
                  @@ List.map (Term.elim_min_max_list pred.body) ~f:(fun body ->
                      Formula.geq
                        (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                        body)
                  @ List.map
                      (Term.elim_min_max_list
                      @@ Term.subst_funcs rank_sub ua_pred_delta.body)
                      ~f:(fun body ->
                        Formula.leq
                          (T_real.mk_radd
                             (Term.rename
                                (LogicOld.ren_of_sort_env_list
                                   ua_pred_delta.args rank_args)
                                body)
                             (Term.rename
                                (LogicOld.ren_of_sort_env_list prefp_args
                                   rank_args)
                                prefp_body))
                          rank_body)))
    in
    (pc_constrs, !pc_templ_params)

  (** The environments of a set of PQEs: [exi_senv], the template parameters,
      are the only unknowns, and there are no universally quantified variables
      at the problem level (each constraint quantifies its own).

      A template parameter is a CONSTANT to be found -- a nullary term of sort
      [Real] (or [Int]) -- and its kind says so: [RealFun] (or [IntFun]).  The
      kind is what a constraint solver dispatches on.  A backend that declares
      every unknown as a real constant (PolyQEnt) reads the sort alone and is
      indifferent to it; PCSat chooses a template by it, and an empty kind map
      defaulted every parameter to an ordinary predicate, for which a
      real-valued unknown has no template, so PCSat refused every PQE.  A
      parameter of any other sort keeps the default kind. *)
  let pqe_envs_of exi_senv =
    SMT.Problem.
      {
        decl_reading = SMT.Problem.Synthesize;
        lifted_universals = Map.Poly.empty;
        candidates = Map.Poly.empty;
        uni_sort = Set.Poly.empty;
        uni_senv = Map.Poly.empty;
        exi_senv;
        dep_map = Map.Poly.empty;
        kind_map =
          Map.Poly.filter_map exi_senv ~f:(fun sort ->
              if Term.is_real_sort sort then Some Kind.RealFun
              else if Term.is_int_sort sort then Some Kind.IntFun
              else None);
        fenv = Map.Poly.empty;
        dtenv = Map.Poly.empty;
      }

  (* Lower-bound constraints.  ASSUMES every body is nonnegative wherever the
     recursive functions it applies are nonnegative, at every state: the
     under-approximation replaces a body by [0] where its guard template is
     negative, which is below the body only where the body is nonnegative, so
     a negative reward breaks the certificate ([X =mu -1 + X/2], whose real
     solution is [-2], was answered valid for [X >= 0] with every template
     [0]).  [refuse_ill_formed] establishes the assumption for a query reached
     through [solve_qfl]; a caller that builds a problem otherwise must
     establish it itself. *)
  (* [cgen_pqes_lb ... ~state_guard]: [state_guard name args] are hypotheses
     on the state [args] of the function [name] (see [integer_state_guard],
     the reachable-state invariant and [domain_guard]); the post-fixpoint,
     pre-fixpoint, ranking, ordering and template non-negativity obligations
     of [name] are stated under them, so a certificate is checked at those
     states only.  Assumes: the states satisfying them contain every state a
     run from the query reaches (the caller proves it: integrality is
     preserved by the relaxation's contract, the invariant is proved
     inductive, a domain is proved closed).  Default: no hypothesis, every
     obligation at every state. *)
  (* [~max_cert]: the certificate of the bound is [max(0, L)] for the
     post-fixpoint template [L], whose sign is left free.  This is sound when
     the under-approximated body [Phi'] is monotone on real-valued functions
     (what [refuse_unsound_query_shape] admits is: sums, non-negative factors,
     [min], [max], conditionals with unknown-free guards, integrals) and
     [Phi'(0) >= 0]: where [L <= 0], [max(0, L) = 0 <= Phi'(0) <=
     Phi'(max(0, L))]; where [L > 0], [L <= Phi'(L) <= Phi'(max(0, L))].  So
     the post-fixpoint obligation is required only under [L > 0], the
     template's non-negativity is dropped, [Phi'(0) >= 0] is added, [L <= u]
     still gives [max(0, L) <= u] since [u >= 0], and the query is asked of
     [max(0, L)] itself.  The returned post-fixpoint is [max(0, L)]. *)
  let cgen_pqes_lb ~templates (qfl : QFL.Problem.t) ?accel_problem
      ?(state_guard = fun _ _ -> []) ?(max_cert = false) ~preds_for_fsub_domain
      query_fml fsub pareto_cache =
    let config = with_templates templates in
    let query_fml = Formula.elim_min_max_list query_fml in
    let qfl_preds_for_templates =
      match accel_problem with
      | Some accel_problem when config.qfl.enable_geometric_pla ->
          let active_names = QFL.Accel.active_pred_names accel_problem in
          List.filter qfl.preds ~f:(fun pred -> Set.mem active_names pred.name)
      | _ -> qfl.preds
    in
    let conds, templ_paramss, templ_constrss, ua_preds =
      List.unzip4
      @@ List.map qfl_preds_for_templates ~f:(underapprox_of ~templates)
    in
    Debug.print ~id:None
    @@ lazy
         (sprintf "\nunderapproximated:\n%s\n" @@ QFL.Pred.str_of_list ua_preds);
    let strengthen_guard gen =
      List.unzip
      @@ List.map2_exn qfl_preds_for_templates conds ~f:(fun pred cond ->
          let template : Templ.templ_quant_pred =
            gen ~args:pred.args pred.body pred.annots
          in
          let templ_params, quant_pred =
            match cond with
            | None -> (template.templ_params, template.quant_pred)
            | Some cond ->
                (* [guard_complement_template]: where the guard is negative
                   the value is an affine template too (of the pre-fixpoint
                   template's term degree); off, it is zero *)
                let templ_params, quant_pred =
                  if config.qfl.templates.guard_complement_template then
                    let templ =
                      Templ.mk_affine
                      @@ Templ.terms_of
                           config.qfl.templates.prefp.term_degree (*ToDo*)
                           pred.args
                    in
                    (templ.templ_params, templ.quant_pred)
                  else (Map.Poly.empty, T_real.rzero ())
                in
                ( Map.force_merge template.templ_params templ_params,
                  T_bool.mk_if_then_else
                    (T_bool.of_formula @@ Formula.geq cond (T_real.rzero ()))
                    template.quant_pred quant_pred )
          in
          (templ_params, (pred.name, (pred.args, quant_pred))))
    in
    let prefp_templ_paramss, prefp_templ_preds =
      strengthen_guard (fun ~args ->
        Templ.gen_quant_template
           ~fixed_leaf:(fixed_leaf_of config.qfl.templates.prefp args)
           ~num_conds:config.qfl.templates.prefp.num_conds
           ~use_orig_ite:config.qfl.templates.prefp.use_orig_ite
           ~lift_arith_ites:config.qfl.templates.prefp.lift_arith_ites
           ~annot_branches_follow_ite:
             config.qfl.templates.prefp.annot_branches_follow_ite
           ~cond_branches_follow_ite:
             config.qfl.templates.prefp.cond_branches_follow_ite
           ~cond_degree:config.qfl.templates.prefp.cond_degree
           ~term_degree:config.qfl.templates.prefp.term_degree args)
    in
    let rank_templ_paramss, rank_templ_preds =
      strengthen_guard (fun ~args ->
        Templ.gen_quant_template ~num_conds:config.qfl.templates.rank.num_conds
           ~use_orig_ite:config.qfl.templates.rank.use_orig_ite
           ~lift_arith_ites:config.qfl.templates.rank.lift_arith_ites
           ~annot_branches_follow_ite:
             config.qfl.templates.rank.annot_branches_follow_ite
           ~cond_branches_follow_ite:
             config.qfl.templates.rank.cond_branches_follow_ite
           ~cond_degree:config.qfl.templates.rank.cond_degree
           ~term_degree:config.qfl.templates.rank.term_degree args)
    in
    let coeffs = ref [] in
    let postfp_templ_paramss, postfp_templ_preds =
      strengthen_guard (fun ~args ->
        Templ.gen_quant_template ~coeffs:(Some coeffs)
           ~fixed_leaf:(fixed_leaf_of config.qfl.templates.postfp args)
           ~num_conds:config.qfl.templates.postfp.num_conds
           ~use_orig_ite:config.qfl.templates.postfp.use_orig_ite
           ~lift_arith_ites:config.qfl.templates.postfp.lift_arith_ites
           ~annot_branches_follow_ite:
             config.qfl.templates.postfp.annot_branches_follow_ite
           ~cond_branches_follow_ite:
             config.qfl.templates.postfp.cond_branches_follow_ite
           ~cond_degree:config.qfl.templates.postfp.cond_degree
           ~term_degree:config.qfl.templates.postfp.term_degree args)
    in
    if not @@ List.is_empty prefp_templ_preds then
      Debug.print @@ lazy "[6. Template]";
    if not @@ List.is_empty prefp_templ_preds then (
      Debug.print @@ lazy "templates for prefixpoint:";
      print_templ prefp_templ_preds);
    if not @@ List.is_empty rank_templ_preds then (
      Debug.print @@ lazy "\ntemplates for ranking supermartingales:";
      print_templ rank_templ_preds);
    if not @@ List.is_empty postfp_templ_preds then (
      Debug.print @@ lazy "\ntemplates for postfixpoint:";
      print_templ postfp_templ_preds);
    let prefp_sub = Map.Poly.of_alist_exn prefp_templ_preds in
    let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
    let postfp_sub = Map.Poly.of_alist_exn postfp_templ_preds in
    let templ_params =
      Map.force_merge_list @@ templ_paramss @ prefp_templ_paramss
      @ postfp_templ_paramss @ rank_templ_paramss
    in
    let unfolded_nonnegative_constrs =
      QFL.Problem.nonnegative_formulas_of_fsub_with_preds preds_for_fsub_domain
        fsub prefp_sub
    in
    let original_postfixpoint_constrs =
      List.map ~f:(Formula.subst_funcs postfp_sub)
      @@ List.concat_map ua_preds ~f:(fun pred ->
          let head = Term.fvar_app_of_senv pred.name pred.args T_real.SReal in
          let positive =
            if max_cert then [ Formula.gt head (T_real.rzero ()) ] else []
          in
          List.concat_map (Term.elim_min_max_list pred.body) ~f:(fun body ->
              QFL.Problem.imply_antecedents
                (state_guard pred.name pred.args @ positive)
              @@ Formula.geq body head))
    in
    (* [Phi'(0) >= 0], the premise of [max_cert] that QFL's well-formedness
       does not give when a body subtracts *)
    let body_at_zero_nonnegative_constrs =
      if not max_cert then []
      else
        let zero_sub =
          Map.Poly.of_alist_exn
          @@ List.map ua_preds ~f:(fun (pred : QFL.Pred.t) ->
              (pred.name, (pred.args, T_real.rzero ())))
        in
        List.concat_map ua_preds ~f:(fun pred ->
            List.concat_map
              (Term.elim_min_max_list (Term.subst_funcs zero_sub pred.body))
              ~f:(fun body ->
                QFL.Problem.imply_antecedents (state_guard pred.name pred.args)
                @@ Formula.geq body (T_real.rzero ())))
    in
    let cert_of (name, (args, l)) =
      if max_cert then
        ( name,
          ( args,
            T_bool.mk_if_then_else
              (T_bool.of_formula @@ Formula.geq l (T_real.rzero ()))
              l (T_real.rzero ()) ) )
      else (name, (args, l))
    in
    let query_sub =
      Map.Poly.of_alist_exn @@ List.map postfp_templ_preds ~f:cert_of
    in
    let nonnegative_templ_preds =
      if max_cert then [] else postfp_templ_preds
    in
    let original_prefixpoint_constrs =
      List.map ~f:(Formula.subst_funcs prefp_sub)
      @@ List.concat_map ua_preds ~f:(fun pred ->
          List.concat_map (Term.elim_min_max_list pred.body) ~f:(fun body ->
              QFL.Problem.imply_antecedents (state_guard pred.name pred.args)
              @@ Formula.geq
                   (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                   body))
    in
    let ua_preds_delta = delta_of ua_preds in
    Debug.print ~id:None
    @@ lazy (sprintf "\ndelta:\n%s\n" @@ QFL.Pred.str_of_list ua_preds_delta);
    let is_zero_term term =
      let normalize =
        Evaluator.simplify_term @@ Normalizer.normalize_term term
      in
      String.(Term.str_of normalize = Term.str_of (T_real.rzero ()))
    in
    let rank_delta_is_trivial =
      List.for_all ua_preds_delta ~f:(fun pred -> is_zero_term pred.body)
    in
    let original_rank_constrs =
      List.concat_map rank_templ_preds ~f:(fun (name, (rank_args, rank_body)) ->
          let ua_pred_delta =
            List.find_exn ua_preds_delta ~f:(fun pred ->
                Stdlib.( = ) pred.name name)
          in
          let prefp_args, prefp_body =
            List.Assoc.find_exn ~equal:Stdlib.( = ) prefp_templ_preds name
          in
          List.concat_map
            (Term.elim_min_max_list
            @@ Term.subst_funcs rank_sub ua_pred_delta.body)
            ~f:(fun body ->
              QFL.Problem.imply_antecedents (state_guard name rank_args)
              @@ Formula.leq
                (T_real.mk_radd
                   (Term.rename
                      (LogicOld.ren_of_sort_env_list ua_pred_delta.args
                         rank_args)
                      body)
                   (Term.rename
                      (LogicOld.ren_of_sort_env_list prefp_args rank_args)
                      prefp_body))
                rank_body))
    in
    let accelerated_rank_constrs =
      match accel_problem with
      | Some accel_problem when config.qfl.enable_geometric_pla ->
          let active_names = QFL.Accel.active_pred_names accel_problem in
          let rank_template_env =
            QFL.Accel.template_env_of_prefp_templates templ_params
              rank_templ_preds
          in
          let prefp_template_env =
            QFL.Accel.template_env_of_prefp_templates templ_params
              prefp_templ_preds
          in
          let constrs, report =
            QFL.Accel.constraints_of_accel_problem_rank
              ~active_pred_names:active_names ~fsub rank_template_env
              prefp_template_env accel_problem
          in
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "geometric PLA lower-bound ranking acceleration check\n%s\n"
                  report);
          if List.is_empty constrs then None else Some constrs
      | _ -> None
    in
    let ranking_constrs =
      match
        (accel_problem, config.qfl.enable_geometric_pla, accelerated_rank_constrs)
      with
      | Some _, true, Some constrs -> constrs
      | Some _, true, None when rank_delta_is_trivial -> [ Formula.mk_false () ]
      | _ -> original_rank_constrs
    in
    let prefixpoint_constrs =
      match accel_problem with
      | Some accel_problem when config.qfl.enable_geometric_pla ->
          let active_names = QFL.Accel.active_pred_names accel_problem in
          let accel_template_env =
            QFL.Accel.template_env_of_prefp_templates templ_params
              prefp_templ_preds
          in
          let accel_prefixpoint_constrs, accel_report =
            QFL.Accel.constraints_of_accel_problem
              ~active_pred_names:active_names ~fsub accel_template_env
              accel_problem
          in
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "geometric PLA lower-bound prefixpoint acceleration enabled\n\
                   accelerated prefixpoint constraint selection:\n\
                   %s\n"
                  accel_report);
          accel_prefixpoint_constrs
      | _ -> original_prefixpoint_constrs
    in
    let postfixpoint_constrs =
      match accel_problem with
      | Some accel_problem
        when config.qfl.enable_geometric_pla
             && ((not rank_delta_is_trivial)
                || Option.is_some accelerated_rank_constrs) ->
          let active_names = QFL.Accel.active_pred_names accel_problem in
          let accel_template_env =
            QFL.Accel.template_env_of_prefp_templates templ_params
              postfp_templ_preds
          in
          let accel_postfixpoint_constrs, accel_report =
            QFL.Accel.constraints_of_accel_problem_lower
              ~active_pred_names:active_names ~fsub accel_template_env
              accel_problem
          in
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "geometric PLA lower-bound acceleration enabled\n\
                   accelerated postfixpoint constraint selection:\n\
                   %s\n"
                  accel_report);
          accel_postfixpoint_constrs
      | Some _ when config.qfl.enable_geometric_pla ->
          Debug.print ~id:None
          @@ lazy
               "geometric PLA lower-bound acceleration not used for \
                postfixpoint constraints\n\
                reason: ranking delta is trivial; non-trivial accelerated \
                ranking constraint is not generated\n\
                fallback: reject unsupported accelerated lower-bound path";
          [ Formula.mk_false () ]
      | _ ->
          Debug.print ~id:None
          @@ lazy
               "geometric PLA lower-bound acceleration not used for \
                postfixpoint constraints";
          original_postfixpoint_constrs
    in
    let template_nonnegative_constrs templ_preds =
      List.concat_map templ_preds ~f:(fun (name, (args, quant_pred)) ->
          let pred =
            List.find_exn qfl_preds_for_templates ~f:(fun pred ->
                Stdlib.( = ) pred.name name)
          in
          QFL.Accel.template_nonnegative_formulas quant_pred
          |> List.concat_map
               ~f:
                 (QFL.Problem.imply_antecedents
                    (state_guard name args @ pred.arg_constrs)))
    in
    let constrs =
      List.concat templ_constrss
      @ (if config.qfl.templates.postfp_force_non_const then
           [
             Formula.or_of
               (List.map !coeffs ~f:(fun c -> Formula.neq c (T_real.rzero ())));
           ]
         else [])
      @ template_nonnegative_constrs
          (prefp_templ_preds @ rank_templ_preds @ nonnegative_templ_preds)
      @ unfolded_nonnegative_constrs @ body_at_zero_nonnegative_constrs
      @ List.concat_map postfp_templ_preds
          ~f:(fun (name, (postfp_args, postfp_body)) ->
            let prefp_args, prefp_body =
              List.Assoc.find_exn ~equal:Stdlib.( = ) prefp_templ_preds name
            in
            QFL.Problem.imply_antecedents (state_guard name postfp_args)
            @@ Formula.leq postfp_body
              (Term.rename
                 (LogicOld.ren_of_sort_env_list prefp_args postfp_args)
                 prefp_body))
      @ List.map ~f:(Formula.subst_funcs query_sub) query_fml
      @ postfixpoint_constrs @ prefixpoint_constrs @ ranking_constrs
    in
    let main, backup =
      match config.qfl.pareto_cache with
      | Cache_after { threshold; num_conds; cond_degree; zero_reward; _ }
        when (not max_cert) && List.length pareto_cache >= threshold ->
          (* not under [max_cert]: the cache reads post-fixpoints as
             non-negative everywhere *)
          let pc_constrs, pc_templ_params =
            gen_cache_constr ~num_conds ~cond_degree ~zero_reward
              (Second
                 ( prefp_templ_preds,
                   rank_templ_preds,
                   postfp_templ_preds,
                   ua_preds_delta ))
              ua_preds fsub pareto_cache
          in
          let pc_constrs =
            List.concat templ_constrss
            @ List.concat_map (prefp_templ_preds @ rank_templ_preds)
                ~f:(fun (name, (_, quant_pred)) ->
                  if String.(Ident.name_of_tvar name <> "Inv") then
                    let pred =
                      List.find_exn qfl_preds_for_templates ~f:(fun pred ->
                          Stdlib.( = ) pred.name name)
                    in
                    QFL.Accel.template_nonnegative_formulas quant_pred
                    |> List.concat_map
                         ~f:(QFL.Problem.imply_antecedents pred.arg_constrs)
                  else [])
            @ template_nonnegative_constrs postfp_templ_preds
            @ unfolded_nonnegative_constrs
            @ List.map ~f:(Formula.subst_funcs postfp_sub) query_fml
            @ pc_constrs
          in
          ( ( ( Some ua_preds,
                prefp_templ_preds,
                rank_templ_preds,
                postfp_templ_preds ),
              PCSP.Problem.make ~prefix:(Some "q") (integrate_all pc_constrs)
              @@ pqe_envs_of (Map.force_merge templ_params pc_templ_params) ),
            Some
              ( ( Some ua_preds,
                  prefp_templ_preds,
                  rank_templ_preds,
                  postfp_templ_preds ),
                PCSP.Problem.make ~prefix:(Some "q") (integrate_all constrs)
                @@ pqe_envs_of templ_params ) )
      | _ ->
          ( ( ( Some ua_preds,
                prefp_templ_preds,
                rank_templ_preds,
                List.map postfp_templ_preds ~f:cert_of ),
              PCSP.Problem.make ~prefix:(Some "q") (integrate_all constrs)
              @@ pqe_envs_of templ_params ),
            None )
    in
    (main, backup)

  (* [state_guard] as in [cgen_pqes_lb], on the pre-fixpoint and template
     non-negativity obligations.  [call_site]: inlined functions whose
     non-negativity [query_fml] already states at the query's instances (the
     caller's contract); for them the obligation at every state is not asked *)
  let cgen_pqes_ub ~templates (qfl : QFL.Problem.t) ?(state_guard = fun _ _ -> [])
      ?(call_site = Set.Poly.empty) accel_problem query_fml fsub pareto_cache =
    let config = with_templates templates in
    let query_fml = Formula.elim_min_max_list query_fml in
    let qfl_preds_for_templates =
      if config.qfl.enable_geometric_pla then
        let active_names = QFL.Accel.active_pred_names accel_problem in
        List.filter qfl.preds ~f:(fun pred -> Set.mem active_names pred.name)
      else qfl.preds
    in
    let prefp_templ_paramss, prefp_templ_preds =
      List.unzip
      @@ List.map qfl_preds_for_templates ~f:(fun pred ->
          let template =
            Templ.gen_quant_template
              ~fixed_leaf:(fixed_leaf_of config.qfl.templates.prefp pred.args)
              ~num_conds:config.qfl.templates.prefp.num_conds
              ~use_orig_ite:config.qfl.templates.prefp.use_orig_ite
              ~lift_arith_ites:config.qfl.templates.prefp.lift_arith_ites
              ~annot_branches_follow_ite:
                config.qfl.templates.prefp.annot_branches_follow_ite
              ~cond_branches_follow_ite:
                config.qfl.templates.prefp.cond_branches_follow_ite
              ~cond_degree:config.qfl.templates.prefp.cond_degree
              ~term_degree:config.qfl.templates.prefp.term_degree pred.args
              pred.body pred.annots
          in
          (template.templ_params, (pred.name, (pred.args, template.quant_pred))))
    in
    if not @@ List.is_empty prefp_templ_preds then
      Debug.print @@ lazy "[6. Template]";
    if not @@ List.is_empty prefp_templ_preds then (
      Debug.print @@ lazy "templates for prefixpoint:";
      print_templ prefp_templ_preds);
    let prefp_sub = Map.Poly.of_alist_exn prefp_templ_preds in
    let templ_params = Map.force_merge_list prefp_templ_paramss in
    let unfolded_nonnegative_constrs =
      QFL.Problem.nonnegative_formulas_of_fsub_with_preds
        accel_problem.original_problem.preds
        (Map.Poly.filter_keys fsub ~f:(fun name -> not (Set.mem call_site name)))
        prefp_sub
    in
    let active_pred_names =
      Set.Poly.of_list
      @@ List.map qfl_preds_for_templates ~f:(fun pred -> pred.name)
    in
    let pla_body_nonnegative_constrs =
      if config.qfl.enable_geometric_pla then
        QFL.Accel.body_nonnegative_formulas ~active_pred_names ~fsub
          accel_problem
      else []
    in
    let original_prefixpoint_constrs =
      List.map ~f:(Formula.subst_funcs prefp_sub)
      @@ List.concat_map qfl_preds_for_templates ~f:(fun pred ->
          List.concat_map (Term.elim_min_max_list pred.body) ~f:(fun body ->
              QFL.Problem.imply_antecedents (state_guard pred.name pred.args)
              @@ Formula.geq
                   (Term.fvar_app_of_senv pred.name pred.args T_real.SReal)
                   body))
    in
    let prefixpoint_constrs =
      if config.qfl.enable_geometric_pla then (
        let accel_template_env =
          QFL.Accel.template_env_of_prefp_templates templ_params
            prefp_templ_preds
        in
        let accel_prefixpoint_constrs, accel_report =
          QFL.Accel.constraints_of_accel_problem ~active_pred_names ~fsub
            accel_template_env accel_problem
        in
        Debug.print ~id:None
        @@ lazy
             (sprintf
                "geometric PLA acceleration enabled\n\
                 accelerated prefixpoint constraint selection:\n\
                 %s\n"
                accel_report);
        accel_prefixpoint_constrs)
      else (
        Debug.print ~id:None
        @@ lazy
             (sprintf
                "geometric PLA acceleration disabled\n\
                 accelerated constraints are not generated\n\
                 %s\n"
             @@ QFL.Accel.str_of_disabled_report accel_problem);
        original_prefixpoint_constrs)
    in
    let constrs =
      List.concat_map qfl_preds_for_templates ~f:(fun pred ->
          let args, quant_pred = Map.Poly.find_exn prefp_sub pred.name in
          QFL.Accel.template_nonnegative_formulas quant_pred
          |> List.concat_map
               ~f:
                 (QFL.Problem.imply_antecedents
                    (state_guard pred.name args @ pred.arg_constrs)))
      @ unfolded_nonnegative_constrs @ pla_body_nonnegative_constrs
      @ List.map ~f:(Formula.subst_funcs prefp_sub) query_fml
      @ prefixpoint_constrs
    in
    let main, backup =
      match config.qfl.pareto_cache with
      | Cache_after { threshold; num_conds; cond_degree; zero_reward; _ }
        when List.length pareto_cache >= threshold ->
          let pc_constrs, pc_templ_params =
            gen_cache_constr ~num_conds ~cond_degree ~zero_reward
              (First prefp_sub) qfl.preds fsub pareto_cache
          in
          let pc_constrs =
            List.concat_map qfl_preds_for_templates ~f:(fun pred ->
                let _, quant_pred = Map.Poly.find_exn prefp_sub pred.name in
                QFL.Accel.template_nonnegative_formulas quant_pred
                |> List.concat_map
                     ~f:(QFL.Problem.imply_antecedents pred.arg_constrs))
            @ unfolded_nonnegative_constrs @ pla_body_nonnegative_constrs
            @ List.map ~f:(Formula.subst_funcs prefp_sub) query_fml
            @ pc_constrs
          in
          ( ( (None, prefp_templ_preds, [], []),
              PCSP.Problem.make (integrate_all pc_constrs)
              @@ pqe_envs_of (Map.force_merge templ_params pc_templ_params) ),
            Some
              ( (None, prefp_templ_preds, [], []),
                PCSP.Problem.make (integrate_all constrs)
                @@ pqe_envs_of templ_params ) )
      | _ ->
          ( ( (None, prefp_templ_preds, [], []),
              PCSP.Problem.make (integrate_all constrs)
              @@ pqe_envs_of templ_params ),
            None )
    in
    (main, backup)

  let div_ceil n d = if n % d = 0 then n / d else (n / d) + 1

  (* [solve_constrs templ_params constrs]: the almost-sure checker's call of
     the PQE solver on [constrs], whose unknowns are [templ_params].  Every
     integral is replaced by its closed form first ([integrate_all]: exact,
     or refused).  A constraint that still applies a function symbol (a
     [min] or [max] that [scheduler_selections] left inside a guard, say) is
     refused here, by its shape: no PQE solver declares a function-sorted
     variable, and PolyQEnt's printer used to fail on it with an uncaught
     exception. *)
  (* the PQE solves of the current query: count and seconds of those that
     found a solution and of those that did not, for the summary line printed
     with the query's result (diagnostics only; queries run one at a time) *)
  (* the variables [open_sups] made of the current query's suprema (empty
     when it opened none); a function whose body carries one is never inlined
     ([QFL.Problem.unfold ~keep]) *)
  type run_state = {
    opened_sup_vars : Ident.tvar_set ref;
    opened_inf_vars : Ident.tvar_set ref;
    pqe_tally : (int * float * int * float) Atomic.t;
    verdicts_printed : Verdict.t list ref;
    deferred_verdict : string option ref option ref;
    least_query_value : bool ref;
    on_negation : bool ref;
  }

  let fresh_run_state () =
    {
      opened_sup_vars = ref Set.Poly.empty;
      opened_inf_vars = ref Set.Poly.empty;
      pqe_tally = Atomic.make (0, 0., 0, 0.);
      verdicts_printed = ref [];
      deferred_verdict = ref None;
      least_query_value = ref false;
      on_negation = ref false;
    }

  (* A public [solve_qfl] installs a fresh record, while helper domains of
     that solve inherit the record.  In particular they must see the opened
     supremum variables that prevent unsound inlining, and their PQE calls
     contribute to one operation tally. *)
  let run_state = Domain.DLS.new_key ~split_from_parent:Fn.id fresh_run_state
  let opened_sup_vars_ref () = (Domain.DLS.get run_state).opened_sup_vars
  let pqe_tally_ref () = (Domain.DLS.get run_state).pqe_tally
  let verdicts_printed_ref () = (Domain.DLS.get run_state).verdicts_printed
  let deferred_verdict_ref () = (Domain.DLS.get run_state).deferred_verdict
  let least_query_value_ref () = (Domain.DLS.get run_state).least_query_value

  (* [on_negation_ref ()]: set while [check_bounds] runs on the negation of a
     query to refute it ([negation_prover]), restored when that call ends,
     however it ends; read by the lower-bound check to keep
     [lb_ladder_retry] to bounds stated by the input *)
  let on_negation_ref () = (Domain.DLS.get run_state).on_negation

  (* the variables [open_infs] made of the current lower-bound query's
     infima (empty when it opened none).  Non-empty, the bound check keeps
     every function whose body carries one, as for a supremum, and leaves the
     geometric acceleration out: the opened problem is read by the ranking
     rule only (see [open_infs]) *)
  let opened_inf_vars_ref () = (Domain.DLS.get run_state).opened_inf_vars

  let get_pqe_tally () = Atomic.get (pqe_tally_ref ())
  let set_pqe_tally tally = Atomic.set (pqe_tally_ref ()) tally

  let add_pqe_tally (dns, dts, dnf, dtf) =
    let tally = pqe_tally_ref () in
    let rec update () =
      let ((ns, ts, nf, tf) as before) = Atomic.get tally in
      let after = (ns + dns, ts +. dts, nf + dnf, tf +. dtf) in
      if not (Atomic.compare_and_set tally before after) then update ()
    in
    update ()

  (* [carries_opened_choice pred]: [pred]'s body mentions a variable that
     [open_sups] or [open_infs] made.  Such a function is never inlined: each
     opened occurrence must keep a variable of its own, read universally at
     each state of its function's equation, and inlining a function applied
     twice would make two occurrences share one variable (one choice for
     both, a weaker obligation than one choice each) *)
  let carries_opened_sup (pred : QFL.Pred.t) =
    (not (Set.is_empty !(opened_sup_vars_ref ())))
    && Set.exists (Term.fvs_of pred.body) ~f:(Set.mem !(opened_sup_vars_ref ()))

  let carries_opened_choice (pred : QFL.Pred.t) =
    carries_opened_sup pred
    || (not (Set.is_empty !(opened_inf_vars_ref ())))
       && Set.exists (Term.fvs_of pred.body) ~f:(Set.mem !(opened_inf_vars_ref ()))

  let str_of_pqe_tally () =
    let ns, ts, nf, tf = get_pqe_tally () in
    sprintf "PQE solves: %d with a solution in %.1f s, %d without in %.1f s" ns ts
      nf tf

  let solve_constrs templ_params constrs =
    let constrs = integrate_all constrs in
    List.iter constrs ~f:(fun phi ->
        match Set.choose (Formula.fvar_apps_of phi) with
        | Some t ->
            Common.Refusal.refuse
              "the almost-sure checker's constraint %s applies %s, which no \
               PQE solver takes (the checker removes only nondeterministic \
               choices outside guards and integrals)"
              (Formula.str_of phi) (Term.str_of t)
        | None -> ());
    let pqes =
      PCSP.Problem.make ~prefix:(Some "q") constrs @@ pqe_envs_of templ_params
    in
    Debug.print ~id:None
    @@ lazy (sprintf "******* Generated PQEs:\n%s" @@ PCSP.Problem.str_of pqes);
    let open Or_error.Monad_infix in
    pcsp_solver ~primal:true >>= fun (module PCSPSolver) ->
    (* each solve's wall time is traced: a trace that shows only the order of
       the solves cannot say which of them the time went to *)
    let started = Common.Clock.now_s () in
    let res = PCSPSolver.solve pqes in
    (let dt = Common.Clock.now_s () -. started in
     match res with
     | Ok (PCSP.Problem.Sat _, _) -> add_pqe_tally (1, dt, 0, 0.)
     | _ -> add_pqe_tally (0, 0., 1, dt));
    Debug.print ~id:None
    @@ lazy
         (sprintf "******* PQE solve: %s in %.2f s"
            (match res with
            | Ok (PCSP.Problem.Sat _, _) -> "sat"
            | Ok (Unsat _, _) -> "unsat"
            | Ok (Unknown, _) -> "unknown"
            | Ok (OutSpace _, _) -> "out of space"
            | Ok (Timeout, _) -> "timeout"
            | Error e -> "error " ^ Error.to_string_hum e)
            (Common.Clock.now_s () -. started));
    res >>= function
    | PCSP.Problem.Sat model, _ ->
        Ok
          (Some
             (Map.Poly.mapi templ_params ~f:(fun ~key ~data:_ ->
                  match Map.Poly.find model key with
                  | Some t -> t
                  | None -> Logic.RealTerm.rzero () (*ToDo*))))
    | Unsat _, _ ->
        Debug.print @@ lazy "the templates used may not be expressive enough";
        Ok None
    | Unknown, _ ->
        Debug.print
        @@ lazy
             "the backend PQE solver failed or the templates used may not be \
              expressive enough";
        Ok None
    | OutSpace _, _ ->
        Debug.print @@ lazy "out of space" (* TODO *);
        Ok None
    | Timeout, _ ->
        Debug.print @@ lazy "timeout";
        Ok None

  let conv tsub param_senv constrs =
    if List.is_empty param_senv then Set.Poly.empty
    else
      let param_constrs' =
        Set.Poly.map (Set.Poly.of_list constrs)
          ~f:
            (Formula.subst
               (Map.Poly.filter_keys tsub
                  ~f:(List.Assoc.mem ~equal:Stdlib.( = ) param_senv >> not))
            >> Normalizer.normalize >> Evaluator.simplify)
      in
      Debug.print @@ lazy "begin qelim";
      let param_constrs' =
        Set.concat_map param_constrs' ~f:(fun phi ->
            Set.concat_map (Formula.conjuncts_of phi) ~f:(fun phi ->
                let senv, phi =
                  Formula.rm_quant
                  @@ Z3Smt.Z3interface.qelim ~id:None
                       ~fenv:(LogicOld.get_fenv ())
                  @@ Formula.forall
                       (Set.to_list
                       @@ Set.filter
                            (Formula.term_sort_env_of phi)
                            ~f:
                              (fst
                              >> List.Assoc.mem ~equal:Stdlib.( = ) param_senv
                              >> not))
                       phi
                in
                (* [to_cnf] assumes negation normal form, and the
                   eliminator's answer need not be in it (a negated
                   conjunction raised an assertion failure once the PQE
                   solver first answered on these inputs) *)
                Set.Poly.map
                  (Formula.to_cnf ~process_pure:true (Formula.nnf_of phi))
                  ~f:(Formula.forall (Set.to_list senv))))
      in
      Debug.print @@ lazy "end qelim";
      assert (
        Set.for_all param_constrs' ~f:(fun phi ->
            Set.is_subset (Formula.fvs_of phi)
              ~of_:(Set.Poly.of_list @@ List.map ~f:fst param_senv)));
      Debug.print
      @@ lazy
           (sprintf "parameter constraints: %s |-> %s"
              (str_of_sort_env_list Term.str_of_sort param_senv)
              (Formula.str_of @@ Formula.and_of @@ Set.to_list param_constrs'));
      param_constrs'

  (* the PQE back end failed (an error, not an answer): the supermartingale
     syntheses raise it, and [synthesize_omega_regular_supermartingale] turns
     it into "no certificate", an [unknown], instead of ending the run *)
  exception Backend_failed of string

  let simul_inv_syn = true

  (* [gen_inv_cnstr inv_sub conds t]: the pairs [(conds', inv_q(e))], one for
     each application [q(e)] that [t] can reach, with [conds'] the guards of
     [conds] and of the conditionals on the way to it: the invariant must hold
     at every successor.  A [min] or [max] (a scheduler's choice) gives each
     of its arguments' pairs, so the invariant holds whichever branch is
     chosen.  An integral [unif r. F] gives [F]'s pairs with [0 <= r <= 1]
     among the guards, so the invariant holds at the successor for every
     sample: stronger than almost every sample, and so sound.  Without this
     case the integral was read as an application of a function nobody
     declared, which contributed nothing, and an invariant was imposed on no
     successor reached through a sample. *)
  let rec gen_inv_cnstr inv_sub conds t =
    match QFL.Moments.let_sample t with
    | Some (_, range, body) ->
        gen_inv_cnstr inv_sub (Set.union conds (Set.Poly.of_list range)) body
    | None -> gen_inv_cnstr_aux inv_sub conds t

  and gen_inv_cnstr_aux inv_sub conds = function
    | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _) ->
        Set.Poly.union_list
        @@ List.map
             (Formula.disjuncts_list_of @@ Evaluator.simplify
            @@ Formula.of_bool_term cond)
             ~f:(fun cond -> gen_inv_cnstr inv_sub (Set.add conds cond) t1)
        @ List.map
            (Formula.disjuncts_list_of @@ Evaluator.simplify
            @@ Formula.of_neg_bool_term cond)
            ~f:(fun cond -> gen_inv_cnstr inv_sub (Set.add conds cond) t2)
    | Term.FunApp (T_real.RAdd, [ t1; t2 ], _) ->
        Set.union
          (gen_inv_cnstr inv_sub conds t1)
          (gen_inv_cnstr inv_sub conds t2)
    | Term.FunApp (T_real.RMul, [ t1; t2 ], _) ->
        Set.union
          (gen_inv_cnstr inv_sub conds t1)
          (gen_inv_cnstr inv_sub conds t2)
    | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), args, _) ->
        Set.Poly.union_list @@ List.map ~f:(gen_inv_cnstr inv_sub conds) args
    (* an application under an integral [unif r. F] is reached at every
       [0 <= r <= 1]: its closure obligation is stated with that range as
       part of the path condition, [r] free (so universally quantified).
       Without this case the integral fell into the next one, which finds no
       invariant for the symbol, and the applications inside it got no
       obligation at all, so an invariant need not have been closed under the
       steps that sample. *)
    | Term.FunApp (FVar (Ident.Tvar "unif", _, _), _, _) as t -> (
        match QFL.Unif.let_unif t with
        | Some (r, body) ->
            let rv = Term.mk_var r T_real.SReal in
            gen_inv_cnstr inv_sub
              (Set.add
                 (Set.add conds (Formula.geq rv (T_real.rzero ())))
                 (Formula.leq rv (T_real.rone ())))
              body
        | None -> Set.Poly.empty)
    | Term.FunApp (FVar (fvar, _, _), args, _) when Map.Poly.mem inv_sub fvar ->
        let senv, phi = Map.Poly.find_exn inv_sub fvar in
        let sub =
          Map.Poly.of_alist_exn
          @@ List.map2_exn senv args ~f:(fun (x, _) t -> (x, t))
        in
        Set.Poly.map
          (Formula.to_cnf ~process_pure:true @@ Formula.subst sub phi)
          ~f:(fun conc -> (conds, conc))
    (* a nullary function of the system is read as a variable: its closure
       obligation is its invariant itself (no argument to substitute).  Without
       this case a step into a nullary function, such as the accepting and
       rejecting sinks of the rewrite to total mass one, had no obligation, so
       the invariant could exclude a sink the run reaches and the ranking was
       never asked about it there. *)
    | Term.Var (x, _, _) when Map.Poly.mem inv_sub x ->
        let _, phi = Map.Poly.find_exn inv_sub x in
        Set.Poly.map
          (Formula.to_cnf ~process_pure:true phi)
          ~f:(fun conc -> (conds, conc))
    (* any other term: no step happens in it unless it applies a function of
       the system, and then an obligation would be missing, so the shape is
       refused rather than skipped *)
    | t ->
        let mentions =
          Set.exists (Term.fvar_apps_of t) ~f:(function
            | Term.FunApp (FVar (f, _, _), _, _) -> Map.Poly.mem inv_sub f
            | _ -> false)
          || Set.exists (Term.tvs_of t) ~f:(Map.Poly.mem inv_sub)
        in
        if mentions then
          Common.Refusal.refuse
            "the invariant synthesis has no closure rule for the term %s, \
             which applies a function of the system"
            (Term.str_of t)
        else Set.Poly.empty

  (* [domain_disjuncts pred]: the domain [pred]'s [requires] declares, as a
     list of conjunctions over [pred.args] whose disjunction it is; [[true]]
     when it declares none.  Each conjunction becomes one antecedent, the
     shape the PQE back end reads ([=>] from a conjunction of comparisons). *)
  let domain_disjuncts (pred : QFL.Pred.t) =
    List.map ~f:Formula.and_of
    @@ List.n_cartesian_product
    @@ List.map pred.arg_constrs ~f:(Formula.nnf_of >> Formula.disjuncts_list_of)

  (* [with_domain pred ds]: the disjuncts [ds] of a condition on [pred]'s
     states, each conjoined with each disjunct of [pred]'s domain; [ds]
     itself, unchanged, when [pred] declares no [requires], so a problem
     without one states exactly the constraints it stated before. *)
  let with_domain (pred : QFL.Pred.t) ds =
    if List.is_empty pred.arg_constrs then ds
    else
      let doms = domain_disjuncts pred in
      List.concat_map ds ~f:(fun d ->
          List.map doms ~f:(fun dom -> Formula.and_of [ d; dom ]))

  (* [read_at inv_map pred]: the states at which the almost-sure checker
     asks [pred]'s conditions, as a disjunction of antecedents: the
     invariant (template) [inv_map] gives [pred], if any, conjoined with the
     domain [pred]'s [requires] declares, if any; [None] when there is
     neither (every state).

     Contract: a certificate condition is asked of [pred] only under these
     antecedents, so it is sound only together with the closure of the same
     set under every transition ([domain_closure_obligations]): a run that
     left it would reach states at which no condition was asked, which is
     how an [else Y] guard written by hand would accept such a run. *)
  let read_at inv_map (pred : QFL.Pred.t) =
    match Map.Poly.find inv_map pred.name with
    | None ->
        if List.is_empty pred.arg_constrs then None
        else Some (domain_disjuncts pred)
    | Some (inv_args, inv) ->
        Some
          (with_domain pred @@ Formula.disjuncts_list_of
          @@ Formula.rename (LogicOld.ren_of_sort_env_list inv_args pred.args) inv
          )

  (* [calls_under_guards conds t]: every application [(conds', g, args)] of
     a function [g] that [t] can reach, with [conds'] the guards on the way
     to it (an if-then-else's condition or its negation, split into
     disjuncts; [0 <= r <= 1] for the sample [r] of an integral
     [unif r. F]), through every argument of a sum, product, choice
     ([min]/[max]: either branch may be taken) or other function symbol, and
     through both the definition and the body of a [let].  A guard is a
     formula and holds no application.  Unlike [gen_inv_cnstr] it has no
     catch-all that drops a term: a successor it missed would be a run
     leaving a domain unseen.  A variable bound by a [let] or an integral
     stays free in [conds'] and the arguments, so an obligation stated with
     them is asked for every value of it: stronger than needed, so sound. *)
  let rec calls_under_guards conds t =
    match QFL.Moments.let_sample t with
    | Some (_, range, body) -> calls_under_guards (range @ conds) body
    | None -> (
        match t with
        | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) ->
            List.concat_map
              (Formula.disjuncts_list_of @@ Evaluator.simplify
             @@ Formula.of_bool_term c)
              ~f:(fun c -> calls_under_guards (c :: conds) t1)
            @ List.concat_map
                (Formula.disjuncts_list_of @@ Evaluator.simplify
               @@ Formula.of_neg_bool_term c)
                ~f:(fun c -> calls_under_guards (c :: conds) t2)
        | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), args, _) ->
            List.concat_map args ~f:(calls_under_guards conds)
        | Term.FunApp (FVar (name, _, _), args, _) -> [ (conds, name, args) ]
        | Term.FunApp (T_bool.Formula _, _, _) -> []
        | Term.FunApp (_, ts, _) ->
            List.concat_map ts ~f:(calls_under_guards conds)
        | Term.LetTerm (_, _, def, body, _) ->
            calls_under_guards conds def @ calls_under_guards conds body
        | Term.Var _ -> [])

  (* [domain_of_call preds g args]: the domain of [g] (its [requires])
     instantiated at the call's arguments, as CNF clauses; [[]] when [g]
     declares none or is not one of [preds]. *)
  let domain_of_call (preds : QFL.Pred.t list) g args =
    match
      List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name g)
    with
    | None -> []
    | Some callee when List.is_empty callee.arg_constrs -> []
    | Some callee ->
        let sub =
          Map.Poly.of_alist_exn
          @@ List.map2_exn callee.args args ~f:(fun (x, _) t -> (x, t))
        in
        Set.to_list
        @@ Formula.to_cnf ~process_pure:true
        @@ Formula.nnf_of
        @@ Formula.subst sub (Formula.and_of callee.arg_constrs)

  (* [domain_closure_obligations inv_map preds]: the closure of the set of
     states at which the conditions are asked ([read_at inv_map]) under the
     transitions, restricted to the domains: for every function [f], every
     antecedent [a] of [read_at inv_map f], and every call [g args] that
     [f]'s body reaches under guards [conds], the implication
     [a /\ conds => D_g(args)], one per CNF clause of [g]'s domain [D_g].
     Empty when no function declares [requires].  With an empty [inv_map]
     (no initial call, hence no invariant) the obligations mention no
     template unknown and are decided outright
     ([domain_closed_everywhere]); with invariant templates they are
     constraints of the synthesis beside the invariant's own inductiveness
     ([gen_inv_constrs]), which makes [read_at] of every function closed. *)
  (* [guard pred], [[]] by default, is conjoined to every antecedent of
     [pred]'s obligations: [bound_domains_check] passes [is_int] of the
     arguments at the integral positions to ask the closure of the domains'
     integer states only. *)
  let domain_closure_obligations ?(guard = fun (_ : QFL.Pred.t) -> []) inv_map
      (preds : QFL.Pred.t list) =
    if List.for_all preds ~f:(fun p -> List.is_empty p.arg_constrs) then []
    else
      List.concat_map preds ~f:(fun pred ->
          let ants =
            Option.value (read_at inv_map pred) ~default:[ Formula.mk_true () ]
          in
          let guard = guard pred in
          List.concat_map (calls_under_guards [] pred.body)
            ~f:(fun (conds, g, args) ->
              match domain_of_call preds g args with
              | [] -> []
              | concs ->
                  List.concat_map ants ~f:(fun a ->
                      let c =
                        Evaluator.simplify
                        @@ Formula.and_of (guard @ (a :: conds))
                      in
                      if Formula.is_false c then []
                      else
                        List.map concs ~f:(fun conc ->
                            if Formula.is_true c then conc
                            else Formula.mk_imply c conc))))

  (* [gen_inv_constrs init inv_sub invmap preds]: with an initial call, the
     invariant's obligations: it holds at the initial call, it is inductive
     (each antecedent of [read_at], so under the function's domain, implies
     it at every successor [gen_inv_cnstr] finds), and the initial call's
     arguments are in the called function's domain and every call's in the
     callee's ([domain_closure_obligations]).  Without one: nothing (the
     closure of the domains alone is decided before the synthesis). *)
  let gen_inv_constrs ?(relative = false) init inv_sub invmap
      (preds : QFL.Pred.t list) =
    match init with
    | None -> []
    | Some (init_name, init_args, init_guard) ->
        (* the initial call's arguments are in its function's domain for the
           instances the query's precondition admits *)
        List.filter_map (domain_of_call preds init_name init_args) ~f:(fun phi ->
            if Formula.is_true (Evaluator.simplify phi) then None
            else
              Some
                (match init_guard with
                | None -> phi
                | Some g -> Formula.mk_imply g phi))
        @ domain_closure_obligations inv_sub preds
        @ Set.to_list
        @@ Set.Poly.union_list
             ((let inv_args, inv_body = Map.find_exn inv_sub init_name in
               (* the initial states are the queried application's
                  instances that satisfy the query's precondition, if it has
                  one; its free variables are universally quantified *)
               let at_init =
                 Formula.subst
                   (Map.Poly.of_alist_exn
                   @@ List.map2_exn inv_args init_args ~f:(fun (x, _) t ->
                       (x, t)))
                   inv_body
               in
               Formula.to_cnf ~process_pure:true
               @@
               match init_guard with
               | None -> at_init
               | Some guard -> Formula.mk_imply guard at_init)
             :: List.map preds ~f:(fun pred ->
                 let constrs =
                   let cond' =
                     let inv_args, inv_body = Map.find_exn inv_sub pred.name in
                     Formula.rename
                       (LogicOld.ren_of_sort_env_list inv_args pred.args)
                       inv_body
                   in
                   (* [relative]: the invariants found by earlier solves
                      ([invmap], each closed and containing the initial
                      states) are premises of the closure obligations, so a
                      new template need only be inductive relative to them;
                      their conjunction with it is then inductive *)
                   let cond' =
                     if not relative then cond'
                     else
                       match Map.Poly.find invmap pred.name with
                       | None -> cond'
                       | Some (inv_args, inv_body) ->
                           Formula.mk_and cond'
                             (Formula.rename
                                (LogicOld.ren_of_sort_env_list inv_args
                                   pred.args)
                                inv_body)
                   in
                   Set.concat_map
                     (Set.Poly.of_list
                     @@ with_domain pred @@ Set.to_list
                     @@ Formula.disjuncts_of cond')
                     ~f:(fun cond' ->
                       Set.Poly.filter_map ~f:(fun (conds, conc) ->
                           let c =
                             Evaluator.simplify @@ Formula.and_of @@ Set.to_list
                             @@ Set.add conds cond'
                           in
                           if Formula.is_true c then Some conc
                           else if Formula.is_false c then None
                           else Some (Formula.mk_imply c conc))
                       @@ gen_inv_cnstr inv_sub Set.Poly.empty pred.body)
                 in
                 if false then
                   Set.iter constrs ~f:(fun c ->
                       Debug.print @@ lazy ("c: " ^ Formula.str_of c));
                 constrs))

  let gen_inv_templ init param_senv (preds : QFL.Pred.t list) =
    match init with
    | None -> ([], [])
    | Some _ ->
        let inv_templ_paramss, inv_templ_preds =
          List.unzip
          @@ List.map preds ~f:(fun pred ->
              let template =
                Templ.gen_dnf ~print:Debug.print ~eq_atom:false ~real_coeff:true
                  ~ignore_hole:true ~br_bools:false ~only_bools:false
                  {
                    consts = [];
                    terms = [];
                    quals = [];
                    shp = config.qfl.templates.omega_regular.inv_shape;
                    ubc = None;
                    ubd = None;
                    s = Set.Poly.empty;
                  }
                  { bec = None } (param_senv @ pred.args)
              in
              (template.templ_params, (pred.name, (pred.args, template.pred))))
        in
        if not @@ List.is_empty inv_templ_preds then (
          Debug.print @@ lazy "templates for invariants:";
          print_inv_templ inv_templ_preds);
        (inv_templ_paramss, inv_templ_preds)

  (* [gen_rank_templ param_senv preds]: a rank template per function, of the
     configuration's [rank] shape; when some body has an integral, of the
     body-guard shape [templates_for] gives the bound checker (no template
     condition, the body's own conditionals), for the same reason: a
     template condition with unknown coefficients evaluated at a point that
     depends on a sample has no exact closed-form integral, and the
     integration refuses it.  The shape changes the certificates searched
     for, never what a found one proves. *)
  let gen_rank_templ param_senv (preds : QFL.Pred.t list) =
    let has_unif =
      List.exists preds ~f:(fun (pred : QFL.Pred.t) ->
          QFL.Moments.sample_term_mentions pred.body)
    in
    (* counted: the configured rank shape is read *)
    if not has_unif then Common.PhaseTime.event "qfl-template-rank";
    let rank = (templates_for ~has_unif).rank in
    let rank_templ_paramss, rank_templ_preds =
      List.unzip
      @@ List.map preds ~f:(fun pred ->
          let template =
            Templ.gen_quant_template ~num_conds:rank.num_conds
              ~use_orig_ite:rank.use_orig_ite
              ~lift_arith_ites:rank.lift_arith_ites
              ~annot_branches_follow_ite:rank.annot_branches_follow_ite
              ~cond_branches_follow_ite:rank.cond_branches_follow_ite
              ~cond_degree:rank.cond_degree ~term_degree:rank.term_degree
              (param_senv @ pred.args) pred.body pred.annots
          in
          (template.templ_params, (pred.name, (pred.args, template.quant_pred))))
    in
    if not @@ List.is_empty rank_templ_preds then (
      Debug.print @@ lazy "templates for ranking supermartingales:";
      print_templ rank_templ_preds);
    (rank_templ_paramss, rank_templ_preds)

  (* [scheduler_selections t]: the terms obtained from [t] by replacing every
     [min] and [max] by one of its arguments, independently at each
     occurrence (every combination).  In the almost-sure checker a [min] or
     [max] is a nondeterministic choice, and a supermartingale must decrease
     whichever branch the scheduler takes, so a condition [R >= e + Phi(R)]
     over a body [Phi] with choices holds iff it holds for every selection:
     exact for the demonic [min] (the probability is the infimum over
     schedulers, and the certificate is the one for every scheduler), and
     stronger than needed, so still sound, for an angelic [max].  The
     elimination by argument index used by the bound checker picks the same
     index at every occurrence and does not go below an argument it picked,
     so it would leave nested choices and miss combinations.

     A choice under an integral [unif r. F] whose arguments mention a sample
     [r] is refused: the scheduler sees the sample, the condition is then on
     the integral of a maximum over the branches, and no selection made
     outside the integral expresses it.  A choice under an integral that does
     not mention its samples is the same choice for every sample and is
     selected as one.  A choice inside a formula (a guard) is left as it is;
     [solve_constrs] refuses a constraint that still has one. *)
  let scheduler_selections t =
    let rec go samples t =
      match QFL.Moments.let_sample t with
      | Some (r, _, body) ->
          List.map
            (go (Set.add samples r) body)
            ~f:(fun body -> QFL.Moments.map_sample_body t ~f:(fun _ -> body))
      | None -> (
          match t with
          | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), args, _) ->
              if
                Set.exists (Term.tvs_of t) ~f:(Set.mem samples)
              then
                Common.Refusal.refuse
                  "%s is a nondeterministic choice that depends on a sample \
                   drawn by an enclosing binder (unif, draw); the almost-sure \
                   checker states its conditions on selections made outside \
                   the integrals and does not take a choice made after a \
                   sample"
                  (let s = Term.str_of t in
                   if String.length s <= 200 then s
                   else String.prefix s 200 ^ " ...");
              List.concat_map args ~f:(go samples)
          | Term.FunApp (T_bool.Formula _, _, _) -> [ t ]
          | Term.FunApp (sym, ts, info) ->
              List.map
                (List.n_cartesian_product (List.map ts ~f:(go samples)))
                ~f:(Term.mk_fsym_app ~info sym)
          | Term.LetTerm (x, sort, def, body, info) ->
              List.concat_map (go samples def) ~f:(fun def ->
                  List.map (go samples body) ~f:(fun body ->
                      Term.mk_let_term ~info x sort def body))
          | Term.Var _ -> [ t ])
    in
    go Set.Poly.empty t

  let pred_eps_data preds index =
    List.filter_map preds ~f:(fun (pred : QFL.Pred.t) ->
        Map.Poly.find index pred.name)

  (* [gen_rank_constrs preds inv_sub invmap pred_eps_set rank_sub
     rank_templ_preds]: each function's rank template non-negative, and
     decreasing by its [eps] in expectation for every selection of every
     choice, both under each antecedent of [read_at] (the function's
     invariant template and its [requires] domain; nothing when it has
     neither).  [preds] are the problem's functions, which carry the
     domains. *)
  let gen_rank_constrs (preds : QFL.Pred.t list) inv_sub invmap pred_eps_set
      rank_sub rank_templ_preds =
    let antecedents (pred : QFL.Pred.t) =
      match read_at (if simul_inv_syn then inv_sub else invmap) pred with
      | None -> [ Fn.id ]
      | Some ants -> List.map ants ~f:Formula.mk_imply
    in
    List.concat_map rank_templ_preds ~f:(fun (name, (args, quant_pred)) ->
        let pred =
          List.find_exn preds ~f:(fun (p : QFL.Pred.t) ->
              Ident.tvar_equal p.name name)
        in
        (* [read_at] states its antecedents over [pred.args]; the template
           is over [args] *)
        let quant_pred =
          Term.rename (LogicOld.ren_of_sort_env_list args pred.args) quant_pred
        in
        List.map (antecedents pred) ~f:(fun f ->
            f @@ Formula.geq quant_pred (T_real.rzero ())))
    @ List.concat_map (pred_eps_data preds pred_eps_set)
        ~f:(fun ((pred : QFL.Pred.t), eps) ->
          let rank_args, rank_body = Map.find_exn rank_sub pred.name in
          List.map (antecedents pred) ~f:(fun f ->
              List.map (scheduler_selections pred.body) ~f:(fun body ->
                  f
                  @@ Formula.geq
                       (Term.rename
                          (LogicOld.ren_of_sort_env_list rank_args pred.args)
                          rank_body)
                       (T_real.mk_radd (Term.mk_var eps T_real.SReal)
                       @@ Term.subst_funcs rank_sub body)))
          |> List.concat)

  (* Ranking iterations identify equations by their declared names.  Keeping
     a complete predicate in [Set.Poly] makes the set comparator inspect the
     predicate's sorts and terms; [SPoly] contains a comparator closure, so
     that representation is not a total key. *)
  let pred_name_set preds =
    Set.Poly.of_list @@ List.map preds ~f:(fun (pred : QFL.Pred.t) -> pred.name)

  let preds_named preds names =
    List.filter preds ~f:(fun (pred : QFL.Pred.t) -> Set.mem names pred.name)

  let pred_eps_map ~taken preds =
    Map.Poly.of_alist_exn
    @@ List.map preds ~f:(fun (pred : QFL.Pred.t) ->
           let eps =
             Ident.mk_fresh_tvar_avoiding ~prefix:"eps" ~taken ()
           in
           Debug.print
           @@ lazy
                (sprintf "%s |-> %s"
                   (Ident.name_of_tvar pred.name)
                   (Ident.name_of_tvar eps));
           (pred.name, (pred, eps)))

  let synthesize_ssm (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let rec loop param_constrs lexmap j =
      if j <= d_div_2 then (
        let preds = qfl.preds in
        Debug.print ~id:None
        @@ lazy
             (sprintf "\n***synthesizing ranking supermartingales at level %d\n"
                j);
        let inv_templ_paramss, inv_templ_preds =
          gen_inv_templ init param_senv qfl.preds
        in
        let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
        let rank_templ_paramss, rank_templ_preds =
          gen_rank_templ param_senv qfl.preds
        in
        let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
        let eps_taken = taken_in_problem qfl param_senv in
        let pred_eps_set = pred_eps_map ~taken:eps_taken preds in
        let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
        let constrs_rank =
          (List.map (pred_eps_data preds pred_eps_set) ~f:(fun (pred, eps) ->
              if QFL.Problem.level_of qfl pred.name = (2 * j) - 1 then
                Formula.eq (Term.mk_var eps T_real.SReal) (T_real.rone ())
              else if QFL.Problem.level_of qfl pred.name < (2 * j) - 1 then
                Formula.lt (Term.mk_var eps T_real.SReal) (T_real.rzero ())
              else Formula.eq (Term.mk_var eps T_real.SReal) (T_real.rzero ()))
          )
          @ gen_rank_constrs qfl.preds inv_sub invmap pred_eps_set rank_sub
              rank_templ_preds
        in
        let constrs = Set.to_list param_constrs @ constrs_inv @ constrs_rank in
        let templ_params =
          Map.force_merge_list
          @@ Map.Poly.of_alist_exn param_senv
             :: (Map.Poly.of_alist_exn
                @@ List.map (pred_eps_data preds pred_eps_set) ~f:(fun (_, eps) ->
                       (eps, T_real.SReal)))
             :: rank_templ_paramss
          @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
        in
        match solve_constrs templ_params constrs with
        | Ok (Some model) ->
            let tsub =
              Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
            in
            let param_constrs' = conv tsub param_senv constrs in
            Debug.print @@ lazy "*************************************";
            List.iter inv_templ_preds ~f:(fun (name, (args, pred)) ->
                let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                Debug.print
                @@ lazy
                     (sprintf "synthesized invariant for %s: %s |-> %s"
                        (Ident.name_of_tvar name)
                        (str_of_sort_env_list Term.str_of_sort args)
                        (Formula.str_of inv)));
            Debug.print @@ lazy "*************************************";
            let lexmap' =
              let ranks =
                List.map rank_templ_preds ~f:(fun (name, (args, quant_pred)) ->
                    ( name,
                      ( args,
                        Evaluator.simplify_term @@ Term.subst tsub quant_pred )
                    ))
              in
              List.fold ~init:lexmap qfl.preds ~f:(fun lexmap pred ->
                  let rank_args, rank_body =
                    List.Assoc.find_exn ~equal:Stdlib.( = ) ranks pred.name
                  in
                  let rank =
                    Term.rename
                      (LogicOld.ren_of_sort_env_list rank_args pred.args)
                      rank_body
                  in
                  Debug.print
                  @@ lazy
                       (sprintf
                          "synthesized ranking supermartingale for (%s, %d, \
                           %d): %s |-> %s"
                          (Ident.name_of_tvar pred.name)
                          j 0
                          (str_of_sort_env_list Term.str_of_sort pred.args)
                          (Term.str_of rank));
                  Map.Poly.add_exn lexmap ~key:(pred.name, j, 0) ~data:rank)
            in
            Debug.print @@ lazy "*************************************";
            loop param_constrs' lexmap' (j + 1)
        | Ok None -> None
        | Error err -> raise (Backend_failed (Error.to_string_hum err)))
      else Some lexmap
    in
    loop param_constrs Map.Poly.empty 1

  let synthesize_gssm (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let rec loop param_constrs lexmap j =
      if j <= d_div_2 then (
        let preds =
          List.filter qfl.preds ~f:(fun pred ->
              QFL.Problem.level_of qfl pred.name >= (2 * j) - 1)
        in
        Debug.print ~id:None
        @@ lazy
             (sprintf "\n***synthesizing ranking supermartingales at level %d\n"
                j);
        let inv_templ_paramss, inv_templ_preds =
          gen_inv_templ init param_senv qfl.preds
        in
        let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
        let rank_templ_paramss, rank_templ_preds =
          gen_rank_templ param_senv qfl.preds
        in
        let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
        let eps_taken = taken_in_problem qfl param_senv in
        let pred_eps_set = pred_eps_map ~taken:eps_taken preds in
        let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
        let constrs_rank =
          (List.map (pred_eps_data preds pred_eps_set) ~f:(fun (pred, eps) ->
              if QFL.Problem.level_of qfl pred.name = (2 * j) - 1 then
                Formula.eq (Term.mk_var eps T_real.SReal) (T_real.rone ())
              else Formula.eq (Term.mk_var eps T_real.SReal) (T_real.rzero ()))
          )
          @ gen_rank_constrs qfl.preds inv_sub invmap pred_eps_set rank_sub
              rank_templ_preds
        in
        let constrs = Set.to_list param_constrs @ constrs_inv @ constrs_rank in
        let templ_params =
          Map.force_merge_list
          @@ Map.Poly.of_alist_exn param_senv
             :: (Map.Poly.of_alist_exn
                @@ List.map (pred_eps_data preds pred_eps_set) ~f:(fun (_, eps) ->
                       (eps, T_real.SReal)))
             :: rank_templ_paramss
          @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
        in
        match solve_constrs templ_params constrs with
        | Ok (Some model) ->
            let tsub =
              Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
            in
            let param_constrs' = conv tsub param_senv constrs in
            Debug.print @@ lazy "*************************************";
            List.iter inv_templ_preds ~f:(fun (name, (args, pred)) ->
                let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                Debug.print
                @@ lazy
                     (sprintf "synthesized invariant for %s: %s |-> %s"
                        (Ident.name_of_tvar name)
                        (str_of_sort_env_list Term.str_of_sort args)
                        (Formula.str_of inv)));
            Debug.print @@ lazy "*************************************";
            let lexmap' =
              let ranks =
                List.map rank_templ_preds ~f:(fun (name, (args, quant_pred)) ->
                    ( name,
                      ( args,
                        Evaluator.simplify_term @@ Term.subst tsub quant_pred )
                    ))
              in
              List.fold ~init:lexmap qfl.preds ~f:(fun lexmap pred ->
                  let rank_args, rank_body =
                    List.Assoc.find_exn ~equal:Stdlib.( = ) ranks pred.name
                  in
                  let rank =
                    Term.rename
                      (LogicOld.ren_of_sort_env_list rank_args pred.args)
                      rank_body
                  in
                  Debug.print
                  @@ lazy
                       (sprintf
                          "synthesized ranking supermartingale for (%s, %d, \
                           %d): %s |-> %s"
                          (Ident.name_of_tvar pred.name)
                          j 0
                          (str_of_sort_env_list Term.str_of_sort pred.args)
                          (Term.str_of rank));
                  Map.Poly.add_exn lexmap ~key:(pred.name, j, 0) ~data:rank)
            in
            Debug.print @@ lazy "*************************************";
            loop param_constrs' lexmap' (j + 1)
        | Ok None -> None
        | Error err -> raise (Backend_failed (Error.to_string_hum err)))
      else Some lexmap
    in
    loop param_constrs Map.Poly.empty 1

  (** [eps_weight_of tsub eps] is the rational value that the solved model
      [tsub] gives the decrease weight [eps] of one predicate, or zero when that
      value is not a numeral.

      Assumes [eps] is a real-sorted template parameter of the last solved
      problem. The value is read after [Evaluator.simplify_term], because a
      template-based backend returns a parameter as an expression of its own
      template rather than as a literal: PCSat gives a nullary unknown as a
      selector over candidate terms, [case 0 [real(0)]], whose value is the
      selected branch. Without the simplification, reading that value as a
      literal raised an uncaught [Failure] and ended the run.

      Guarantees: [Q.gt (eps_weight_of tsub eps) Q.zero] only when the model
      gives [eps] that positive numeral. The fallback zero is the safe direction
      for every caller: the weight decides only whether a predicate counts as
      strictly ranked, which removes it from the predicates later steps must
      rank, and scales its ranking function; a predicate kept leaves the later
      problems as hard or harder, so the fallback can lose an answer but never
      makes one. *)
  let eps_weight_of tsub eps =
    match
      Evaluator.simplify_term @@ Term.subst tsub (Term.mk_var eps T_real.SReal)
    with
    | t when T_real.is_real t -> T_real.let_real t
    | t when T_int.is_int t -> Q.of_bigint (T_int.let_int t)
    | t ->
        Debug.print
        @@ lazy
             (sprintf "the weight %s is not a numeral in the model: %s"
                (Ident.name_of_tvar eps) (Term.str_of t));
        Q.zero

  let synthesize_lexgssm (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let rec loop param_constrs lexmap j =
      if j <= d_div_2 then (
        let pred_names =
          Set.filter (pred_name_set qfl.preds) ~f:(fun name ->
              QFL.Problem.level_of qfl name >= (2 * j) - 1)
        in
        Debug.print ~id:None
        @@ lazy
             (sprintf "\n***synthesizing ranking supermartingales at level %d\n"
                j);
        let rec inner param_constrs lexmap pred_names k =
          let preds = preds_named qfl.preds pred_names in
          let param_constrs', lexmap', elimed =
            let inv_templ_paramss, inv_templ_preds =
              gen_inv_templ init param_senv qfl.preds
            in
            let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
            let rank_templ_paramss, rank_templ_preds =
              gen_rank_templ param_senv qfl.preds
            in
            let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
            let eps_taken = taken_in_problem qfl param_senv in
            let pred_eps_set = pred_eps_map ~taken:eps_taken preds in
            let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
            let constrs_rank =
              Formula.geq
                (T_real.mk_rsum (T_real.rzero ())
                @@ List.map (pred_eps_data preds pred_eps_set) ~f:(fun (_, eps) ->
                       Term.mk_var eps T_real.SReal))
                (T_real.rone ())
              :: List.concat_map (pred_eps_data preds pred_eps_set)
                   ~f:(fun (_, eps) ->
                     Formula.mk_range_real (Term.mk_var eps T_real.SReal)
                       Q.zero Q.one)
              @ gen_rank_constrs qfl.preds inv_sub invmap pred_eps_set rank_sub
                  rank_templ_preds
            in
            let constrs =
              Set.to_list param_constrs @ constrs_inv @ constrs_rank
            in
            let templ_params =
              Map.force_merge_list
              @@ Map.Poly.of_alist_exn param_senv
                 :: (Map.Poly.of_alist_exn
                    @@ List.map (pred_eps_data preds pred_eps_set)
                         ~f:(fun (_, eps) -> (eps, T_real.SReal)))
                 :: rank_templ_paramss
              @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
            in
            match solve_constrs templ_params constrs with
            | Ok (Some model) ->
                let tsub =
                  Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
                in
                let param_constrs' = conv tsub param_senv constrs in
                Debug.print @@ lazy "*************************************";
                List.iter inv_templ_preds ~f:(fun (name, (args, pred)) ->
                    let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                    Debug.print
                    @@ lazy
                         (sprintf "synthesized invariant for %s: %s |-> %s"
                            (Ident.name_of_tvar name)
                            (str_of_sort_env_list Term.str_of_sort args)
                            (Formula.str_of inv)));
                Debug.print @@ lazy "*************************************";
                let lexmap', elimed =
                  let ranks =
                    List.map rank_templ_preds
                      ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Evaluator.simplify_term
                            @@ Term.subst tsub quant_pred ) ))
                  in
                  List.fold ~init:(lexmap, Set.Poly.empty) qfl.preds
                    ~f:(fun (lexmap, elimed) pred ->
                      let rank, elimed =
                        let rank_args, rank_body =
                          List.Assoc.find_exn ~equal:Stdlib.( = ) ranks
                            pred.name
                        in
                        let rank =
                          Term.rename
                            (LogicOld.ren_of_sort_env_list rank_args pred.args)
                            rank_body
                        in
                        match Map.Poly.find pred_eps_set pred.name with
                        | None -> (rank, elimed)
                        | Some (_, eps) ->
                            let eps = eps_weight_of tsub eps in
                            if Q.gt eps Q.zero then
                              let rank =
                                Evaluator.simplify_term
                                @@ Normalizer.normalize_term
                                @@ T_real.mk_rmul
                                     (T_real.mk_real Q.(one / eps))
                                     rank
                              in
                              (rank, Set.add elimed pred.name)
                            else (rank, elimed)
                      in
                      Debug.print
                      @@ lazy
                           (sprintf
                              "synthesized ranking supermartingale for (%s, \
                               %d, %d): %s |-> %s"
                              (Ident.name_of_tvar pred.name)
                              j k
                              (str_of_sort_env_list Term.str_of_sort pred.args)
                              (Term.str_of rank));
                      ( Map.Poly.add_exn lexmap ~key:(pred.name, j, k) ~data:rank,
                        elimed ))
                in
                Debug.print @@ lazy "*************************************";
                (param_constrs', lexmap', elimed)
            | Ok None ->
                ( param_constrs,
                  List.fold ~init:lexmap qfl.preds ~f:(fun lexmap pred ->
                      let rank = T_real.rzero () in
                      Debug.print
                      @@ lazy
                           (sprintf
                              "synthesized ranking supermartingale for (%s, \
                               %d, %d): %s |-> %s"
                              (Ident.name_of_tvar pred.name)
                              j k
                              (str_of_sort_env_list Term.str_of_sort pred.args)
                              (Term.str_of rank));
                      Map.Poly.add_exn lexmap ~key:(pred.name, j, k) ~data:rank),
                  Set.Poly.empty )
            | Error err -> raise (Backend_failed (Error.to_string_hum err))
          in
          if Set.is_empty elimed then (param_constrs', lexmap', pred_names)
          else
            inner param_constrs' lexmap'
              (Set.diff pred_names elimed) (k + 1)
        in
        let param_constrs, lexmap, pred_names =
          inner param_constrs lexmap pred_names 0
        in
        if
          Set.exists pred_names ~f:(fun name ->
              QFL.Problem.level_of qfl name = (2 * j) - 1)
        then None
        else loop param_constrs lexmap (j + 1))
      else Some lexmap
    in
    loop param_constrs Map.Poly.empty 1

  let synthesize_pmsm (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let rec loop param_constrs lexmap pred_names j =
      if j <= d_div_2 then (
        let preds =
          List.filter (preds_named qfl.preds pred_names) ~f:(fun pred ->
              QFL.Problem.level_of qfl pred.name >= (2 * j) - 1)
        in
        let pred_names = pred_name_set preds in
        Debug.print ~id:None
        @@ lazy
             (sprintf "\n***synthesizing ranking supermartingales at level %d\n"
                j);
        let inv_templ_paramss, inv_templ_preds =
          gen_inv_templ init param_senv qfl.preds
        in
        let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
        let rank_templ_paramss, rank_templ_preds =
          gen_rank_templ param_senv qfl.preds
        in
        let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
        let eps_taken = taken_in_problem qfl param_senv in
        let pred_eps_set = pred_eps_map ~taken:eps_taken preds in
        let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
        let constrs_rank =
          (List.concat_map (pred_eps_data preds pred_eps_set) ~f:(fun (pred, eps) ->
              if QFL.Problem.level_of qfl pred.name = (2 * j) - 1 then
                [ Formula.eq (Term.mk_var eps T_real.SReal) (T_real.rone ()) ]
              else
                Formula.mk_range_real (Term.mk_var eps T_real.SReal) Q.zero
                  Q.one)
          )
          @ gen_rank_constrs qfl.preds inv_sub invmap pred_eps_set rank_sub
              rank_templ_preds
        in
        let constrs = Set.to_list param_constrs @ constrs_inv @ constrs_rank in
        let templ_params =
          Map.force_merge_list
          @@ Map.Poly.of_alist_exn param_senv
             :: (Map.Poly.of_alist_exn
                @@ List.map (pred_eps_data preds pred_eps_set) ~f:(fun (_, eps) ->
                       (eps, T_real.SReal)))
             :: rank_templ_paramss
          @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
        in
        match solve_constrs templ_params constrs with
        | Ok (Some model) ->
            let tsub =
              Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
            in
            let param_constrs' = conv tsub param_senv constrs in
            Debug.print @@ lazy "*************************************";
            List.iter inv_templ_preds ~f:(fun (name, (args, pred)) ->
                let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                Debug.print
                @@ lazy
                     (sprintf "synthesized invariant for %s: %s |-> %s"
                        (Ident.name_of_tvar name)
                        (str_of_sort_env_list Term.str_of_sort args)
                        (Formula.str_of inv)));
            Debug.print @@ lazy "*************************************";
            let lexmap', elimed =
              let ranks =
                List.map rank_templ_preds ~f:(fun (name, (args, quant_pred)) ->
                    ( name,
                      ( args,
                        Evaluator.simplify_term @@ Term.subst tsub quant_pred )
                    ))
              in
              List.fold ~init:(lexmap, Set.Poly.empty) qfl.preds
                ~f:(fun (lexmap, elimed) pred ->
                  let rank, elimed =
                    let rank_args, rank_body =
                      List.Assoc.find_exn ~equal:Stdlib.( = ) ranks pred.name
                    in
                    let rank =
                      Term.rename
                        (LogicOld.ren_of_sort_env_list rank_args pred.args)
                        rank_body
                    in
                    match Map.Poly.find pred_eps_set pred.name with
                    | None -> (rank, elimed)
                    | Some (_, eps) ->
                        let eps = eps_weight_of tsub eps in
                        if Q.gt eps Q.zero then
                          let rank =
                            Evaluator.simplify_term @@ Normalizer.normalize_term
                            @@ T_real.mk_rmul
                                 (T_real.mk_real Q.(one / eps))
                                 rank
                          in
                          (rank, Set.add elimed pred.name)
                        else (rank, elimed)
                  in
                  Debug.print
                  @@ lazy
                       (sprintf
                          "synthesized ranking supermartingale for (%s, %d, \
                           %d): %s |-> %s"
                          (Ident.name_of_tvar pred.name)
                          j 0
                          (str_of_sort_env_list Term.str_of_sort pred.args)
                          (Term.str_of rank));
                  ( Map.Poly.add_exn lexmap ~key:(pred.name, j, 0) ~data:rank,
                    elimed ))
            in
            Debug.print @@ lazy "*************************************";
            loop param_constrs' lexmap' (Set.diff pred_names elimed) (j + 1)
        | Ok None -> None
        | Error err -> raise (Backend_failed (Error.to_string_hum err)))
      else Some lexmap
    in
    loop param_constrs Map.Poly.empty (pred_name_set qfl.preds) 1

  (* [unit_affine_of phi]: [Some (sort, strict, l)] when [phi] is an atom
     [t1 >= t2], [t1 > t2], [t2 <= t1] or [t2 < t1] over the reals or the
     integers, with [l] the term [t1 - t2] (so [phi] is [l >= 0] or
     [l > 0]); [None] otherwise.  Both orientations are read: a template
     atom built as [t >= 0] is printed and stored as [0 <= t] by the time
     it reaches a constraint, and a reading of [>=] alone matched no
     template atom at all. *)
  let unit_affine_of = function
    | Formula.Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], _), _) -> (
        let oriented =
          match psym with
          | T_real.RGeq | T_int.Geq -> Some (false, t1, t2)
          | T_real.RGt | T_int.Gt -> Some (true, t1, t2)
          | T_real.RLeq | T_int.Leq -> Some (false, t2, t1)
          | T_real.RLt | T_int.Lt -> Some (true, t2, t1)
          | _ -> None
        in
        match oriented with
        | None -> None
        | Some (strict, hi, lo) ->
            if Term.is_real_sort (Term.sort_of hi) then
              Some (`Real, strict, T_real.mk_rsub hi lo)
            else if Term.is_int_sort (Term.sort_of hi) then
              Some (`Int, strict, T_int.mk_sub hi lo)
            else None)
    | _ -> None

  (* [unit_multiplier_premises ~inv_unknowns ~unknowns constrs]: the joint
     LexPMSM problem [constrs] with the Farkas multiplier of every invariant
     template atom in a premise fixed to 1 ([Ok]), or [Error] when some invariant
     unknown would stay in a premise (the result would not be linear in
     them, and asking it could cost as much as the joint problem).
     [inv_unknowns]: the invariant templates' coefficients; [unknowns]: every
     unknown of the solve; [Error phi] names the first formula of the
     result with an invariant unknown left in a premise.  Each implication [P /\ l1 R1 0 => c] whose premise
     has exactly one conjunct [l1 R1 0] mentioning [inv_unknowns] is split
     over the conjuncts of [c]: a conjunct [c'] that mentions no unknown
     becomes [P => c'], and a conjunct [l2 R2 0] (an affine atom of [l1]'s
     sort, R among >=, >) becomes [P => l2 - l1 R2 0].  Every
     other formula is kept as it is.
     Guarantees: every model of the result is a model of [constrs] (from
     [l2 - l1 R2 0] and [l1 R1 0], [l2 R2 0]; a dropped premise strengthens),
     so a certificate found from it is a certificate of the joint problem;
     and in the result an invariant unknown occurs only in a positive
     position (a conclusion, a conjunct or disjunct of one), never under a
     negation or in a premise.  The converse fails (an invariant that a
     ranking condition needs with another multiplier, or not at all), which
     is why the caller solves [constrs] itself when the result has no
     model.  This is the consecution of Farkas-based linear invariant
     generation with the premise multiplier fixed to 1 (Colon, Sankaranarayanan
     and Sipma, CAV 2003), applied to the ranking conditions as well. *)
  let unit_multiplier_premises ~inv_unknowns ~unknowns constrs =
    let mentions s phi = Set.exists (Formula.tvs_of phi) ~f:(Set.mem s) in
    let rewrite phi =
      match phi with
      | Formula.BinaryOp (Imply, p, c, _) when mentions inv_unknowns p -> (
          let us, ground =
            List.partition_tf (Formula.conjuncts_list_of p)
              ~f:(mentions inv_unknowns)
          in
          let ground = Formula.and_of ground in
          match us with
          | [ u ] -> (
              match unit_affine_of u with
              | Some (s1, _, l1) ->
                  List.map (Formula.conjuncts_list_of c) ~f:(fun c ->
                      match unit_affine_of c with
                      | _ when not (mentions unknowns c) ->
                          Formula.mk_imply ground c
                      | Some (s2, strict2, l2) when Stdlib.( = ) s1 s2 ->
                          let d, zero =
                            match s2 with
                            | `Real -> (T_real.mk_rsub l2 l1, T_real.rzero ())
                            | `Int -> (T_int.mk_sub l2 l1, T_int.zero ())
                          in
                          Formula.mk_imply ground
                            (if strict2 then Formula.gt d zero
                             else Formula.geq d zero)
                      | _ -> Formula.mk_imply p c)
              | None -> [ phi ])
          | _ -> [ phi ])
      | _ -> [ phi ]
    in
    (* whether every occurrence of an invariant unknown in [phi] is positive *)
    let rec positive phi =
      if not (mentions inv_unknowns phi) then true
      else
        match phi with
        | Formula.Atom _ -> true
        | Formula.BinaryOp ((And | Or), p, q, _) -> positive p && positive q
        | Formula.BinaryOp (Imply, p, q, _) ->
            (not (mentions inv_unknowns p)) && positive q
        | Formula.Bind (Forall, _, body, _) -> positive body
        | _ -> false
    in
    let result = List.concat_map constrs ~f:rewrite in
    match List.find result ~f:(Fn.non positive) with
    | None -> Ok result
    | Some phi -> Error phi

  (* [shared = (env, constrs)]: unknowns that every solve of the synthesis
     shares (the coefficients of a stochastic invariant's post-fixed point,
     [prove_lower_by_stochastic_invariant]) and constraints on them asked in
     every solve.  Unlike [param_senv], they are not arguments of the
     templates.  Each successful solve's own constraints, with its other
     unknowns replaced by the values found, are asked again in every later
     solve ([carried]), so the values of the last solve satisfy what every
     earlier certificate component needs: the components found earlier stay
     valid whatever the later solves choose for the shared unknowns.  Once a
     solve has found values for them, each later solve is first tried with
     the shared unknowns fixed to those values (a linear problem when the
     premise was the only bilinear part), and only on its failure with them
     free; the values found satisfy every earlier solve's constraints, so the
     fixed attempt is sound and the free one is complete relative to it.
     Empty [shared] states exactly the problems stated without it. *)
  let synthesize_lexpmsm ?(shared = (Map.Poly.empty, [])) (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let shared_env, shared_constrs = shared in
    let carried = ref [] in
    (* the shared unknowns' values found by the last solve that had them
       free *)
    let shared_vals = ref None in
    let solve_shared templ_params constrs =
      match !shared_vals with
      | Some vals when not (Map.Poly.is_empty shared_env) -> (
          Debug.print ~id:None
          @@ lazy "[omega] the shared unknowns fixed to the last values found";
          match
            solve_constrs
              (Map.Poly.filter_keys templ_params
                 ~f:(Fn.non (Map.Poly.mem shared_env)))
              (List.map constrs ~f:(Formula.subst vals))
          with
          | Ok (Some _) as r -> r
          | Ok None ->
              Debug.print ~id:None
              @@ lazy "[omega] no solution with them fixed: them free";
              solve_constrs templ_params constrs
          | Error _ as e -> e)
      | _ -> solve_constrs templ_params constrs
    in
    (* the conjunction of the invariants of the iterations that eliminated
       something, per equation, over the invariant templates' arguments *)
    let acc_inv : (Ident.tvar, Formula.t) Hashtbl.Poly.t = Hashtbl.Poly.create () in
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    (* the invariant of the last successful solve, per equation, for
       [inv_search]'s fixed-invariant attempts *)
    let last_inv =
      (* [Separate_then_joint]: the invariants computed before the
         synthesis ([invmap], [true] for an equation it does not name) are
         the first fixed attempt's *)
      ref
        (match config.qfl.templates.omega_regular.inv_search with
        | Separate_then_joint when Option.is_some init ->
            Some
              (List.map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
                   ( pred.name,
                     match Map.Poly.find invmap pred.name with
                     | Some (args, inv) ->
                         ( pred.args,
                           Formula.rename
                             (LogicOld.ren_of_sort_env_list args pred.args)
                             inv )
                     | None -> (pred.args, Formula.mk_true ()) )))
        | _ -> None)
    in
    let rec loop param_constrs lexmap pred_names j =
      if j <= d_div_2 then (
        let preds =
          List.filter (preds_named qfl.preds pred_names) ~f:(fun pred ->
              QFL.Problem.level_of qfl pred.name >= (2 * j) - 1)
        in
        let pred_names = pred_name_set preds in
        Debug.print ~id:None
        @@ lazy
             (sprintf "\n***synthesizing ranking supermartingales at level %d\n"
                j);
        let rec inner param_constrs lexmap pred_names k =
          let preds = preds_named qfl.preds pred_names in
          let param_constrs', lexmap', elimed =
            (* [attempt fixed]: one solve, with the invariant templates, or
               with the invariant fixed to [fixed] (then the problem is
               linear in the remaining unknowns) *)
            let attempt_at target fixed =
              let inv_templ_paramss, inv_templ_preds =
                match fixed with
                | Some fixed -> ([], fixed)
                | None -> gen_inv_templ init param_senv qfl.preds
              in
              (* [Separate_then_joint]: every invariant, fixed or a
                 template, is conjoined with the separately computed one,
                 which is inductive by itself, so a template need only be
                 inductive relative to it; a fixed invariant that came from
                 an earlier solve has lost it otherwise *)
              let inv_templ_preds =
                match config.qfl.templates.omega_regular.inv_search with
                | Separate_then_joint ->
                    List.map inv_templ_preds ~f:(fun (name, (args, phi)) ->
                        match Map.Poly.find invmap name with
                        | None -> (name, (args, phi))
                        | Some (args', sep) ->
                            ( name,
                              ( args,
                                Evaluator.simplify
                                @@ Formula.and_of
                                     [
                                       phi;
                                       Formula.rename
                                         (LogicOld.ren_of_sort_env_list args'
                                            args)
                                         sep;
                                     ] ) ))
                | _ -> inv_templ_preds
              in
              let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
              let rank_templ_paramss, rank_templ_preds =
                gen_rank_templ param_senv qfl.preds
              in
              let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
              let eps_taken = taken_in_problem qfl param_senv in
              let pred_eps_set = pred_eps_map ~taken:eps_taken preds in
              let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
              let constrs_rank =
                Formula.geq
                  (T_real.mk_rsum (T_real.rzero ())
                  @@ List.map (pred_eps_data preds pred_eps_set) ~f:(fun (_, eps) ->
                         Term.mk_var eps T_real.SReal))
                  (T_real.mk_real (Q.of_int target))
                :: List.concat_map (pred_eps_data preds pred_eps_set)
                     ~f:(fun (_, eps) ->
                       Formula.mk_range_real (Term.mk_var eps T_real.SReal)
                         Q.zero Q.one)
                @ gen_rank_constrs qfl.preds
                    (if config.qfl.templates.omega_regular.accumulate_invariants
                     then
                       Map.Poly.mapi inv_sub ~f:(fun ~key ~data:(args, phi) ->
                           match Hashtbl.find acc_inv key with
                           | Some acc -> (args, Formula.and_of [ phi; acc ])
                           | None -> (args, phi))
                     else inv_sub)
                    invmap pred_eps_set rank_sub
                    rank_templ_preds
              in
              let own = constrs_inv @ constrs_rank in
              let constrs =
                Set.to_list param_constrs @ shared_constrs @ !carried @ own
              in
              let templ_params =
                Map.force_merge_list
                @@ Map.Poly.of_alist_exn param_senv
                   :: shared_env
                   :: (Map.Poly.of_alist_exn
                      @@ List.map (pred_eps_data preds pred_eps_set)
                           ~f:(fun (_, eps) -> (eps, T_real.SReal)))
                   :: rank_templ_paramss
                @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
              in
              (* [joint_unit_multiplier_first]: a solve with invariant
                 templates is first asked linear in the invariant's
                 unknowns; a model of that problem is a model of
                 [constrs], which the rest of the round reads
                 ([conv], [carried]) as before *)
              let solved =
                if
                  (not
                     config.qfl.templates.omega_regular
                       .joint_unit_multiplier_first)
                  || List.is_empty inv_templ_paramss
                then solve_shared templ_params constrs
                else
                  let inv_unknowns =
                    Set.Poly.of_list
                    @@ List.concat_map inv_templ_paramss ~f:Map.Poly.keys
                  in
                  match
                    unit_multiplier_premises ~inv_unknowns
                      ~unknowns:(Map.Poly.key_set templ_params)
                      constrs
                  with
                  | Error phi ->
                      Debug.print ~id:None
                      @@ lazy
                           (sprintf
                              "[omega] unit-multiplier attempt: an invariant \
                               unknown stays in a premise, not asked: %s"
                              (Formula.str_of phi));
                      solve_shared templ_params constrs
                  | Ok lin -> (
                      Debug.print ~id:None
                      @@ lazy "[omega] unit-multiplier attempt (linear)";
                      match solve_shared templ_params lin with
                      | Ok (Some _) as r ->
                          Debug.print ~id:None
                          @@ lazy "[omega] unit-multiplier attempt: model";
                          r
                      | Ok None | Error _ ->
                          Debug.print ~id:None
                          @@ lazy
                               "[omega] unit-multiplier attempt: no model, the \
                                joint problem";
                          solve_shared templ_params constrs)
              in
              ( inv_templ_preds,
                rank_templ_preds,
                pred_eps_set,
                (constrs, own),
                solved )
            in
            (* [attempt fixed]: the round's solve at the thresholds of
               [round_target], strongest first.  A stronger problem is the
               [One] problem with the weights' sum bounded further, so a
               model of it is a model of the [One] problem and the round's
               certificate is valid as before; a stronger problem without a
               model (or whose solve fails) passes to the next threshold, and
               the last threshold is always 1, the [One] problem itself. *)
            let attempt fixed =
              let n = Set.length pred_names in
              let targets =
                match config.qfl.templates.omega_regular.round_target with
                | One -> [ 1 ]
                | All_then_one -> List.dedup_and_sort ~compare:(fun a b -> Int.compare b a) [ n; 1 ]
                | Halving ->
                    let rec halve t = if t <= 1 then [ 1 ] else t :: halve ((t + 1) / 2) in
                    halve n
              in
              let rec go = function
                | [] | [ _ ] as last -> attempt_at (Option.value (List.hd last) ~default:1) fixed
                | t :: rest -> (
                    Debug.print ~id:None
                    @@ lazy (sprintf "[omega] round target: %d of %d weights" t n);
                    match attempt_at t fixed with
                    | (_, _, _, _, Ok (Some _)) as r -> r
                    | _ ->
                        Debug.print ~id:None
                        @@ lazy (sprintf "[omega] no model at target %d" t);
                        go rest)
              in
              go targets
            in
            let ( inv_templ_preds,
                  rank_templ_preds,
                  pred_eps_set,
                  (constrs, own),
                  res ) =
              match
                (config.qfl.templates.omega_regular.inv_search, !last_inv)
              with
              | True_then_joint, None
                when Option.is_some init (* only then are there invariants *)
                -> (
                  Debug.print ~id:None
                  @@ lazy "[omega] every invariant fixed to true";
                  let fixed =
                    List.map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
                        (pred.name, (pred.args, Formula.mk_true ())))
                  in
                  match attempt (Some fixed) with
                  | (_, _, _, _, Ok (Some _)) as r -> r
                  | _, _, _, _, Error err ->
                      raise (Backend_failed (Error.to_string_hum err))
                  | _ ->
                      Debug.print ~id:None
                      @@ lazy
                           "[omega] no certificate under it: the joint problem";
                      attempt None)
              | Joint, _ | _, None -> attempt None
              | ( (Reuse_then_joint | True_then_joint | Separate_then_joint),
                  Some fixed ) -> (
                  Debug.print ~id:None
                  @@ lazy "[omega] the last invariant found, fixed";
                  match attempt (Some fixed) with
                  | (_, _, _, _, Ok (Some _)) as r -> r
                  | _, _, _, _, Error err ->
                      raise (Backend_failed (Error.to_string_hum err))
                  | _ ->
                      Debug.print ~id:None
                      @@ lazy
                           "[omega] no certificate under it: the joint problem";
                      attempt None)
              | Reuse_only, Some fixed ->
                  Debug.print ~id:None
                  @@ lazy "[omega] the last invariant found, fixed (only)";
                  attempt (Some fixed)
            in
            match res with
            | Ok (Some model) ->
                let tsub =
                  Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
                in
                let param_constrs' = conv tsub param_senv constrs in
                if not (Map.Poly.is_empty shared_env) then (
                  let own_sub =
                    Map.Poly.filter_keys tsub ~f:(Fn.non (Map.Poly.mem shared_env))
                  in
                  carried := !carried @ List.map own ~f:(Formula.subst own_sub);
                  (* a solve with the shared unknowns free sets their values;
                     one with them fixed leaves them *)
                  let vals =
                    Map.Poly.filter_keys tsub ~f:(Map.Poly.mem shared_env)
                  in
                  if not (Map.Poly.is_empty vals) then shared_vals := Some vals;
                  Debug.print ~id:None
                  @@ lazy
                       (sprintf "[omega] shared unknowns at this solve: %s"
                          (Option.value_map !shared_vals ~default:"-"
                             ~f:TermSubst.str_of)));
                if not (List.is_empty inv_templ_preds) then
                  last_inv :=
                    Some
                      (List.map inv_templ_preds ~f:(fun (name, (args, pred)) ->
                           ( name,
                             (args, Evaluator.simplify @@ Formula.subst tsub pred)
                           )));
                Debug.print @@ lazy "*************************************";
                List.iter inv_templ_preds ~f:(fun (name, (args, pred)) ->
                    let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                    Debug.print
                    @@ lazy
                         (sprintf "synthesized invariant for %s: %s |-> %s"
                            (Ident.name_of_tvar name)
                            (str_of_sort_env_list Term.str_of_sort args)
                            (Formula.str_of inv)));
                Debug.print @@ lazy "*************************************";
                let eps_min =
                  Map.Poly.fold pred_eps_set ~init:None
                    ~f:(fun ~key:_ ~data:(_, eps) acc ->
                      let e = eps_weight_of tsub eps in
                      if Q.gt e Q.zero then
                      Some (match acc with Some m -> Q.min m e | None -> e)
                      else acc)
                  in
                let lexmap', elimed =
                  let ranks =
                    List.map rank_templ_preds
                      ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Evaluator.simplify_term
                            @@ Term.subst tsub quant_pred ) ))
                  in
                  List.fold ~init:(lexmap, Set.Poly.empty) qfl.preds
                    ~f:(fun (lexmap, elimed) pred ->
                      let rank, elimed =
                        let rank_args, rank_body =
                          List.Assoc.find_exn ~equal:Stdlib.( = ) ranks
                            pred.name
                        in
                        let rank =
                          Term.rename
                            (LogicOld.ren_of_sort_env_list rank_args pred.args)
                            rank_body
                        in
                        match Map.Poly.find pred_eps_set pred.name with
                        | None -> (rank, elimed)
                        | Some (_, eps) ->
                            let eps = eps_weight_of tsub eps in
                            if Q.gt eps Q.zero then
                              let rank =
                                Evaluator.simplify_term
                                @@ Normalizer.normalize_term
                                @@ T_real.mk_rmul
                                     (T_real.mk_real
                                        Q.(
                                          one
                                          / (match eps_min with
                                            | Some m
                                              when config.qfl.templates
                                                     .omega_regular
                                                     .uniform_rescale ->
                                                m
                                            | _ -> eps)))
                                     rank
                              in
                              (rank, Set.add elimed pred.name)
                            else (rank, elimed)
                      in
                      Debug.print
                      @@ lazy
                           (sprintf
                              "synthesized ranking supermartingale for (%s, \
                               %d, %d): %s |-> %s"
                              (Ident.name_of_tvar pred.name)
                              j k
                              (str_of_sort_env_list Term.str_of_sort pred.args)
                              (Term.str_of rank));
                      ( Map.Poly.add_exn lexmap ~key:(pred.name, j, k) ~data:rank,
                        elimed ))
                in
                Debug.print @@ lazy "*************************************";
                (* the paper rescales the whole ranking of an iteration by
                   one factor: the equations not eliminated get it too *)
                let lexmap' =
                  match eps_min with
                  | Some m
                    when config.qfl.templates.omega_regular.uniform_rescale ->
                      Map.Poly.mapi lexmap' ~f:(fun ~key:(name, j', k') ~data ->
                          if j' = j && k' = k && not (Set.mem elimed name) then
                            Evaluator.simplify_term
                            @@ Normalizer.normalize_term
                            @@ T_real.mk_rmul (T_real.mk_real Q.(one / m)) data
                          else data)
                  | _ -> lexmap'
                in
                if not (Set.is_empty elimed) then
                  List.iter inv_templ_preds ~f:(fun (name, (_, pred)) ->
                      let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                      Hashtbl.update acc_inv name ~f:(function
                        | Some acc -> Formula.and_of [ acc; inv ]
                        | None -> inv));
                (param_constrs', lexmap', elimed)
            | Ok None ->
                ( param_constrs,
                  List.fold ~init:lexmap qfl.preds ~f:(fun lexmap pred ->
                      let rank = T_real.rzero () in
                      Debug.print
                      @@ lazy
                           (sprintf
                              "synthesized ranking supermartingale for (%s, \
                               %d, %d): %s |-> %s"
                              (Ident.name_of_tvar pred.name)
                              j k
                              (str_of_sort_env_list Term.str_of_sort pred.args)
                              (Term.str_of rank));
                      Map.Poly.add_exn lexmap ~key:(pred.name, j, k) ~data:rank),
                  Set.Poly.empty )
            | Error err -> raise (Backend_failed (Error.to_string_hum err))
          in
          if Set.is_empty elimed then (param_constrs', lexmap', pred_names)
          else
            inner param_constrs' lexmap'
              (Set.diff pred_names elimed) (k + 1)
        in
        let param_constrs, lexmap, pred_names =
          inner param_constrs lexmap pred_names 0
        in
        if
          Set.exists pred_names ~f:(fun name ->
              QFL.Problem.level_of qfl name = (2 * j) - 1)
        then None
        else loop param_constrs lexmap pred_names (j + 1))
      else Some lexmap
    in
    loop param_constrs Map.Poly.empty (pred_name_set qfl.preds) 1

  (* [successor_calls t]: the applications [q(e)] that [t] can reach, each
     with the guards on the way to it (a conditional's condition or its
     negation; [0 <= r <= 1] under an integral [unif r. F]); every argument
     of a choice, a sum or a product is followed.  A successor of the state
     at which [t] is evaluated is a state [q(e)] for one of these. *)
  (* [synthesize_lexpmsm_one_shot ~shared qfl (init, invmap, param_senv,
     param_constrs)]: every level of a lexicographic progress-measure
     supermartingale in one problem, with the unknowns [shared] (and their
     constraints) free in it: at each level [j] a fresh ranking, every
     function of level [2j - 1] decreasing by 1 ([eps = 1]) and every
     function of a higher level not increasing ([eps = 0]), all under one
     invariant.  Each level's part is what one solve of [synthesize_lexpmsm]
     asks when it eliminates every function of level [2j - 1] at once, with
     nothing eliminated by an earlier level (a superset of its functions, so
     stronger), so a solution is a certificate as one of
     [synthesize_lexpmsm] is.  What it adds: the shared unknowns are chosen
     for every level at once, whereas the level-by-level loop chooses them
     for the first level and may keep in the region a loop that only a later
     level would have to rank.  The price is one larger problem, bilinear
     through the shared unknowns; [None] when it has no solution or the
     back end gives up, and the caller then runs the level-by-level loop. *)
  let synthesize_lexpmsm_one_shot ~shared (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let shared_env, shared_constrs = shared in
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let inv_templ_paramss, inv_templ_preds =
      gen_inv_templ init param_senv qfl.preds
    in
    let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
    let constrs_inv = gen_inv_constrs init inv_sub invmap qfl.preds in
    let eps_taken = taken_in_problem qfl param_senv in
    let levels =
      List.init d_div_2 ~f:(fun i ->
          let j = i + 1 in
          let rank_templ_paramss, rank_templ_preds =
            gen_rank_templ param_senv qfl.preds
          in
          let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
          let pred_eps =
            List.filter_map qfl.preds ~f:(fun pred ->
                let level = QFL.Problem.level_of qfl pred.name in
                if level >= (2 * j) - 1 then
                  Some
                    ( pred,
                      Ident.mk_fresh_tvar_avoiding ~prefix:"eps"
                        ~taken:eps_taken (),
                      level = (2 * j) - 1 )
                else None)
          in
          let eps_constrs =
            List.map pred_eps ~f:(fun (_, eps, strict) ->
                Formula.eq
                  (Term.mk_var eps T_real.SReal)
                  (if strict then T_real.rone () else T_real.rzero ()))
          in
          let pred_eps_set =
            Map.Poly.of_alist_exn
            @@ List.map pred_eps ~f:(fun (pred, eps, _) ->
                   (pred.name, (pred, eps)))
          in
          ( (Map.Poly.of_alist_exn
            @@ List.map (pred_eps_data qfl.preds pred_eps_set) ~f:(fun (_, eps) ->
                   (eps, T_real.SReal)))
            :: rank_templ_paramss,
            eps_constrs
            @ gen_rank_constrs qfl.preds inv_sub invmap pred_eps_set rank_sub
                rank_templ_preds ))
    in
    let templ_params =
      Map.force_merge_list
      @@ Map.Poly.of_alist_exn param_senv
         :: shared_env
         :: List.concat_map levels ~f:fst
      @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
    in
    let constrs =
      Set.to_list param_constrs @ shared_constrs @ constrs_inv
      @ List.concat_map levels ~f:snd
    in
    Debug.print ~id:None
    @@ lazy
         (sprintf "[omega] every level in one problem (%d levels)" d_div_2);
    match solve_constrs templ_params constrs with
    | Ok (Some model) ->
        Debug.print ~id:None
        @@ lazy
             (sprintf "[omega] solved; the shared unknowns: %s"
                (TermSubst.str_of
                   (Map.Poly.filter_keys
                      (Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty
                         model)
                      ~f:(Map.Poly.mem shared_env))));
        Some Map.Poly.empty
    | Ok None -> None
    | Error err -> raise (Backend_failed (Error.to_string_hum err))

  let rec successor_calls conds t =
    match QFL.Moments.let_sample t with
    | Some (_, range, body) -> successor_calls (range @ conds) body
    | None -> (
        match t with
        | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) ->
            let c = Formula.of_bool_term c in
            successor_calls (c :: conds) t1
            @ successor_calls (Formula.mk_neg c :: conds) t2
        | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), args, _) ->
            List.concat_map args ~f:(successor_calls conds)
        | Term.FunApp (FVar _, _, _) -> [ (conds, t) ]
        | Term.FunApp (T_bool.Formula _, _, _) -> []
        | Term.FunApp (_, ts, _) -> List.concat_map ts ~f:(successor_calls conds)
        | Term.LetTerm (_, _, _, body, _) -> successor_calls conds body
        | Term.Var _ -> [])

  (* [lazy_rank_constrs ~ranked ~worst_case inv_sub rank_sub active]: the
     constraints on one lexicographic component under [Lazy_mclc]
     non-negativity (see [QflConfig.nonneg]), for the functions [active]
     still to be ranked, of which [ranked] is ranked by this component:
     - [ranked]: non-negative, and decreasing by at least 1 in expectation
       for every selection of every choice ([scheduler_selections]);
     - every other active function: non-increasing in expectation, and
       either non-negative ([worst_case] false: condition (4) of MCLC) or
       never larger at any successor than at the state itself ([worst_case]
       true: condition (5)), the same choice for all of them;
     - a function ranked by an earlier component, or not active at this
       parity level: nothing (the component may be negative there);
     - but a function for which [even] holds (an even priority: the sink of
       a termination question) is kept non-negative whatever [worst_case]
       says.  The lazy definitions put no lower bound on a state that no
       ranked transition leaves; keeping one there is stronger than they
       ask, so sound whenever they are, and it keeps a sink from paying for
       a decrease with an unbounded negative value.
     Each is asked under every antecedent of [read_at] (the function's
     invariant template and its [requires] domain), as [gen_rank_constrs]
     does. *)
  let lazy_rank_constrs ~ranked ~worst_case ~even inv_sub rank_sub
      (active : QFL.Pred.t list) =
    let under_inv (pred : QFL.Pred.t) phi =
      match read_at inv_sub pred with
      | None -> [ phi ]
      | Some ants -> List.map ants ~f:(fun d -> Formula.mk_imply d phi)
    in
    List.concat_map active ~f:(fun (pred : QFL.Pred.t) ->
        let rank_args, rank_body = Map.find_exn rank_sub pred.name in
        let r =
          Term.rename (LogicOld.ren_of_sort_env_list rank_args pred.args) rank_body
        in
        let is_ranked = Ident.tvar_equal pred.name ranked in
        let decrease =
          List.map (scheduler_selections pred.body) ~f:(fun body ->
              Formula.geq r
                (T_real.mk_radd
                   (if is_ranked then T_real.rone () else T_real.rzero ())
                   (Term.subst_funcs rank_sub body)))
        in
        let side =
          if is_ranked || (not worst_case) || even pred.name then
            [ Formula.geq r (T_real.rzero ()) ]
          else
            List.map (successor_calls [] pred.body) ~f:(fun (conds, call) ->
                QFL.Problem.imply_antecedents conds
                @@ Formula.leq (Term.subst_funcs rank_sub call) r)
            |> List.concat
        in
        List.concat_map (decrease @ side) ~f:(under_inv pred))

  (* [synthesize_lexpmsm_lazy]: the lexicographic progress-measure
     supermartingale of Kura and Unno (PLDI 2026, Fig. 2), with the
     non-negativity of each component relaxed to [Lazy_mclc]
     ([QflConfig.nonneg]).  The relaxed condition asks non-negativity only of
     the functions a component ranks, which makes the set of ranked functions
     part of the constraint (a product of an unknown weight and a template)
     unless it is fixed; so each component is sought with the ranked set
     fixed to one function of the current odd priority, tried in turn, first
     with condition (5) for the others and then with (4).  A component that
     ranks one function where the strong synthesis might rank several costs
     only more components.  Guarantees: a returned map satisfies, at each
     component, the conditions [lazy_rank_constrs] states; that this proves
     the parity condition is Takisaka et al.'s theorem, and holds only for
     the parity question of a program MDP (see [QflConfig.nonneg]). *)
  let synthesize_lexpmsm_lazy (qfl : QFL.Problem.t)
      (init, invmap, param_senv, param_constrs) =
    let d_div_2 = div_ceil (QFL.Problem.depth_of qfl) 2 in
    let attempt param_constrs (active : QFL.Pred.t list) ranked worst_case =
      let inv_templ_paramss, inv_templ_preds =
        gen_inv_templ init param_senv qfl.preds
      in
      let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
      let rank_templ_paramss, rank_templ_preds =
        gen_rank_templ param_senv qfl.preds
      in
      let rank_sub = Map.Poly.of_alist_exn rank_templ_preds in
      let constrs =
        Set.to_list param_constrs
        @ gen_inv_constrs init inv_sub invmap qfl.preds
        @ lazy_rank_constrs ~ranked ~worst_case
            ~even:(fun name -> QFL.Problem.level_of qfl name % 2 = 0)
            inv_sub rank_sub active
      in
      let templ_params =
        Map.force_merge_list
        @@ Map.Poly.of_alist_exn param_senv
           :: rank_templ_paramss
        @ List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
      in
      match solve_constrs templ_params constrs with
      | Ok (Some model) ->
          let tsub =
            Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
          in
          let ranks =
            List.map rank_templ_preds ~f:(fun (name, (args, quant_pred)) ->
                ( name,
                  (args, Evaluator.simplify_term @@ Term.subst tsub quant_pred)
                ))
          in
          Some (conv tsub param_senv constrs, ranks)
      | Ok None -> None
      | Error err -> failwith (Error.to_string_hum err)
    in
    let rec loop param_constrs lexmap (preds : QFL.Pred.t list) j =
      if j > d_div_2 then Some lexmap
      else
        let preds =
          List.filter preds ~f:(fun pred ->
              QFL.Problem.level_of qfl pred.name >= (2 * j) - 1)
        in
        let rec inner param_constrs lexmap active k =
          let candidates =
            List.filter active ~f:(fun (pred : QFL.Pred.t) ->
                QFL.Problem.level_of qfl pred.name = (2 * j) - 1)
          in
          let found =
            List.find_map candidates ~f:(fun (cand : QFL.Pred.t) ->
                List.find_map [ true; false ] ~f:(fun worst_case ->
                    Option.map (attempt param_constrs active cand.name worst_case)
                      ~f:(fun res -> (cand, res))))
          in
          match found with
          | None -> (param_constrs, lexmap, active)
          | Some ((cand : QFL.Pred.t), (param_constrs', ranks)) ->
              let lexmap' =
                List.fold qfl.preds ~init:lexmap ~f:(fun lexmap pred ->
                    let rank_args, rank_body =
                      List.Assoc.find_exn ~equal:Stdlib.( = ) ranks pred.name
                    in
                    let rank =
                      Term.rename
                        (LogicOld.ren_of_sort_env_list rank_args pred.args)
                        rank_body
                    in
                    Debug.print
                    @@ lazy
                         (sprintf
                            "synthesized lazy ranking supermartingale for (%s, \
                             %d, %d), ranking %s: %s |-> %s"
                            (Ident.name_of_tvar pred.name)
                            j k
                            (Ident.name_of_tvar cand.name)
                            (str_of_sort_env_list Term.str_of_sort pred.args)
                            (Term.str_of rank));
                    Map.Poly.add_exn lexmap ~key:(pred.name, j, k) ~data:rank)
              in
              inner param_constrs' lexmap'
                (List.filter active ~f:(fun (p : QFL.Pred.t) ->
                     not (Ident.tvar_equal p.name cand.name)))
                (k + 1)
        in
        let param_constrs, lexmap, preds = inner param_constrs lexmap preds 0 in
        if
          List.exists preds ~f:(fun pred ->
              QFL.Problem.level_of qfl pred.name = (2 * j) - 1)
        then None
        else loop param_constrs lexmap preds (j + 1)
    in
    loop param_constrs Map.Poly.empty qfl.preds 1

  (* [unit_multiplier_consecution unknowns constrs]: each closure obligation
     [P /\ l1 R1 0 => l2 R2 0] whose only premise atom mentioning an unknown
     of [unknowns] is the source's template atom [l1 R1 0] and whose
     conclusion is one template atom [l2 R2 0] (R1, R2 among >=, >), replaced
     by [P => l2 - l1 R2 0]; an obligation whose conclusion mentions no
     unknown loses its unknown premise atoms instead.  Every other formula is
     kept.  This is the consecution condition of Farkas-based linear
     invariant generation with the multiplier of the invariant's premise
     fixed to 1 (Colón, Sankaranarayanan and Sipma, CAV 2003; the case
     analysis StInG makes, Sankaranarayanan, Sipma and Manna, SAS 2004): the
     invariant's value does not decrease along the step.  Each replacement
     implies the obligation it replaces (from [l2 - l1 R2 0] and [l1 R1 0],
     [l2 R2 0]; dropping a premise strengthens), so a model of the result is
     a model of the original, and the unknowns now stand in conclusions
     only: the problem is linear where the original was bilinear.  It can
     have no model where the original has one (an invariant re-established
     by a guard rather than preserved), which is why the caller falls back
     to the original. *)
  let unit_multiplier_consecution unknowns constrs =
    let has_unknown phi =
      Set.exists (Formula.tvs_of phi) ~f:(Set.mem unknowns)
    in
    let affine_of = unit_affine_of in
    List.map constrs ~f:(fun phi ->
        match phi with
        | Formula.BinaryOp (Imply, p, c, _) when has_unknown p -> (
            let ps = Formula.conjuncts_list_of p in
            let us, ground = List.partition_tf ps ~f:has_unknown in
            if not (has_unknown c) then
              Formula.mk_imply (Formula.and_of ground) c
            else
              match (us, affine_of c) with
              | [ u ], Some (s2, strict2, l2) -> (
                  match affine_of u with
                  | Some (s1, _, l1) when Stdlib.( = ) s1 s2 ->
                      let d =
                        match s2 with
                        | `Real -> T_real.mk_rsub l2 l1
                        | `Int -> T_int.mk_sub l2 l1
                      in
                      let zero =
                        match s2 with
                        | `Real -> T_real.rzero ()
                        | `Int -> T_int.zero ()
                      in
                      Formula.mk_imply (Formula.and_of ground)
                        (if strict2 then Formula.gt d zero
                         else Formula.geq d zero)
                  | _ -> phi)
              | _ -> phi)
        | _ -> phi)

  (* [rounds]: the number of further solves after the first that found an
     invariant, each asked for one not a positive multiple of an earlier
     one *)
  let synthesize_invs ?(rounds = 5) ?(given = Map.Poly.empty)
      (qfl : QFL.Problem.t) (init, param_senv, param_constrs) =
    match init with
    | None -> (init, Map.Poly.empty, param_senv, param_constrs)
    | Some _ ->
        let inv_templ_paramss, inv_templ_preds =
          gen_inv_templ init param_senv qfl.preds
        in
        (* each template conjoined with the [given] invariant of its
           equation (inductive by itself), so it need only be inductive
           relative to it *)
        let inv_templ_preds =
          List.map inv_templ_preds ~f:(fun (name, (args, phi)) ->
              match Map.Poly.find given name with
              | None -> (name, (args, phi))
              | Some (args', g) ->
                  ( name,
                    ( args,
                      Formula.and_of
                        [
                          phi;
                          Formula.rename
                            (LogicOld.ren_of_sort_env_list args' args)
                            g;
                        ] ) ))
        in
        let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
        let r_taken = taken_in_problem qfl param_senv in
        let rec loop cnt invmap freshness_constrs param_constrs =
          let constrs_inv =
            gen_inv_constrs
              ~relative:config.qfl.templates.omega_regular.separate_inv_relative
              init inv_sub invmap qfl.preds
          in
          let constrs =
            Set.to_list param_constrs
            @ Set.to_list freshness_constrs
            @ constrs_inv
          in
          let templ_params =
            Map.force_merge_list
            @@ Map.Poly.of_alist_exn param_senv
               :: List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
          in
          let solved =
            match
              config.qfl.templates.omega_regular.separate_inv_consecution
            with
            | General -> solve_constrs templ_params constrs
            | Unit_multiplier_then_general -> (
                let unknowns =
                  Set.Poly.of_list
                  @@ List.concat_map inv_templ_paramss ~f:Map.Poly.keys
                in
                (* only the invariant obligations: the freshness and
                   parameter constraints keep their unknown premises *)
                let lin =
                  Set.to_list param_constrs
                  @ Set.to_list freshness_constrs
                  @ unit_multiplier_consecution unknowns constrs_inv
                in
                match solve_constrs templ_params lin with
                | Ok (Some _) as r ->
                    Debug.print ~id:None
                    @@ lazy "[omega] template invariants: unit multiplier solved";
                    r
                | _ ->
                    Debug.print ~id:None
                    @@ lazy
                         "[omega] template invariants: unit multiplier has no \
                          model; the general problem";
                    solve_constrs templ_params constrs)
          in
          match solved with
          | Ok (Some model) ->
              let tsub =
                Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
              in
              if false then print_endline @@ TermSubst.str_of tsub;
              let rat =
                List.map inv_templ_paramss ~f:(fun m ->
                    ( m,
                      Term.mk_var
                        (Ident.mk_fresh_tvar_avoiding ~prefix:"r_"
                           ~taken:(fun v ->
                             r_taken v || Map.Poly.mem model v
                             || List.exists inv_templ_paramss ~f:(fun m ->
                                 Map.Poly.mem m v))
                           ())
                        T_real.SReal ))
              in
              let freshness_constrs' =
                Set.add freshness_constrs
                  (Formula.mk_imply
                     (Formula.and_of
                        (Map.Poly.fold model
                           ~init:
                             (List.map rat ~f:(fun (_, r) ->
                                  Formula.mk_atom
                                  @@ T_real.mk_rgt r (T_real.rzero ())))
                           ~f:(fun ~key ~data eqs ->
                             if
                               List.Assoc.mem ~equal:Stdlib.( = ) param_senv key
                             then eqs
                             else
                               let _, r =
                                 List.find_exn rat ~f:(fun (m, _) ->
                                     Map.Poly.mem m key)
                               in
                               Formula.eq
                                 (Term.mk_var key T_real.SReal)
                                 (T_real.mk_rmul
                                    (Logic.ExtTerm.to_old_trm Map.Poly.empty
                                       Map.Poly.empty data)
                                    r)
                               :: eqs)))
                     (Formula.mk_false ()))
              in
              let param_constrs' = conv tsub param_senv constrs in
              Debug.print @@ lazy "*************************************";
              let invmap' =
                List.fold ~init:invmap inv_templ_preds
                  ~f:(fun invmap (name, (args, pred)) ->
                    let inv = Evaluator.simplify @@ Formula.subst tsub pred in
                    match Map.Poly.find invmap name with
                    | None ->
                        Debug.print
                        @@ lazy
                             (sprintf "synthesized invariant for %s: %s |-> %s"
                                (Ident.name_of_tvar name)
                                (str_of_sort_env_list Term.str_of_sort args)
                                (Formula.str_of inv));
                        if Formula.is_true inv then invmap
                        else Map.Poly.add_exn invmap ~key:name ~data:(args, inv)
                    | Some (args', inv') ->
                        let inv'' =
                          Evaluator.simplify
                          @@ Formula.and_of
                               [
                                 inv';
                                 Formula.rename
                                   (LogicOld.ren_of_sort_env_list args args')
                                   inv;
                               ]
                        in
                        Debug.print
                        @@ lazy
                             (sprintf "synthesized invariant for %s: %s |-> %s"
                                (Ident.name_of_tvar name)
                                (str_of_sort_env_list Term.str_of_sort args)
                                (Formula.str_of inv''));
                        Map.Poly.set invmap ~key:name ~data:(args', inv''))
              in
              Debug.print @@ lazy "*************************************";
              if cnt < rounds then
                loop (cnt + 1) invmap' freshness_constrs' param_constrs'
              else (init, invmap', param_senv, param_constrs')
          | Ok None -> (init, invmap, param_senv, param_constrs)
          | Error err -> raise (Backend_failed (Error.to_string_hum err))
        in
        let freshness_constrs =
          Set.Poly.singleton
          @@ Formula.mk_imply
               (Formula.and_of
                  (Set.to_list
                  @@ Set.Poly.map
                       (Set.Poly.union_list
                       @@ List.map ~f:Map.Poly.key_set inv_templ_paramss)
                       ~f:(fun x ->
                         Formula.eq
                           (Term.mk_var x T_real.SReal)
                           (T_real.rzero ()))))
               (Formula.mk_false ())
        in
        loop 0 Map.Poly.empty freshness_constrs param_constrs

  (* [domain_obligations_hold qfl (init, param_senv, param_constrs)]: whether
     the obligations of the [requires] domains that mention no template
     unknown hold, decided before any synthesis.  Without an initial call
     these are all the closure obligations ([domain_closure_obligations] with
     no invariant): a certificate is then asked from every state of the
     domains, which is sound only if no run leaves them.  With one, the
     initial call's arguments in its function's domain, when they do not
     mention a parameter (those, and the closure under the invariant
     templates, are constraints of the synthesis).  A parameter in an
     obligation is quantified universally under [param_constrs], stronger
     than the "some parameter" of the synthesis, so sound.  An obligation Z3
     does not prove valid (refuted, unknown, or past the budget) makes the
     answer [false]: the run then answers [unknown], never [sat] on the
     strength of a domain it has not shown closed.  The budget is the one
     the reachable-state invariant's validity questions use; every
     obligation of the shipped inputs is linear and decides at once. *)
  let domain_obligations_hold ?(shared_env = Map.Poly.empty) ?init_guard
      (qfl : QFL.Problem.t) (init, param_senv, param_constrs) =
    (* an obligation mentioning a shared unknown of the synthesis (a domain
       that depends on it) is a constraint of the synthesis, like one
       mentioning a parameter *)
    let mentions_param phi =
      Set.exists (Formula.tvs_of phi) ~f:(fun x ->
          List.Assoc.mem ~equal:Stdlib.( = ) param_senv x
          || Map.Poly.mem shared_env x)
    in
    let obligations =
      match init with
      | None -> domain_closure_obligations Map.Poly.empty qfl.preds
      | Some (g, args) ->
          List.filter (domain_of_call qfl.preds g args) ~f:(fun phi ->
              not (mentions_param phi))
    in
    (* a precondition of the query restricts the initial instances, so the
       initial call's domain is asked only under it *)
    let premise =
      Formula.and_of (Set.to_list param_constrs @ Option.to_list init_guard)
    in
    List.for_all obligations ~f:(fun ob ->
        let holds =
          try
            Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
              (LogicOld.get_fenv ())
              (Formula.mk_imply premise ob)
          with exn_ when not (Timer.is_async exn_) -> false
        in
        if not holds then
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "a domain declared by requires is not shown to be closed \
                   (or to hold at the initial call): %s is not proved valid; \
                   no certificate is sought"
                  (Formula.str_of ob));
        holds)

  (* [separate_invariants qfl ~init_name ~init_args (init, param_senv,
     param_constrs)]: invariants of the states reached from the initial
     call, computed before the supermartingale synthesis, as a map from an
     equation to its arguments and invariant (an equation it does not name
     has [true]).  Two sources, conjoined per equation: the reachable-state
     analysis in the configuration's [separate_inv_domain] (the boxes of
     [QflReachInv], interval abstract interpretation, or the polyhedra of
     [QflReachPoly], polyhedral abstract interpretation, or both), whose
     containment of the query's points and closure Z3 has proved (an
     equation no state reaches gets [false]), and the template invariants of
     [synthesize_invs] (the configuration's [separate_inv_rounds] solves,
     none when 0), each template conjoined with the box, whose initiation
     and closure are constraints of their own solve.  Each is an inductive invariant of the reachable states on
     its own, so their conjunction is one; the synthesis that fixes it is
     sound whatever it is, since it keeps the closure obligations.  This is
     the first step of the two-step search of LTL-VerP (Chatterjee,
     Goharshady, Goharshady, Karrabi, Žikelić, FM 2024), which computes
     invariants with polyhedral abstract interpretation (ASPIC) and
     Farkas-based generation (StInG) before a linear ranking synthesis. *)
  let separate_invariants ?init_guard (qfl : QFL.Problem.t) ~init_name
      ~init_args (init, param_senv, param_constrs) =
    let boxes =
      let is_valid phi =
        try
          Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
            (LogicOld.get_fenv ()) phi
        with exn_ when not (Timer.is_async exn_) -> false
      in
      let head =
        Term.mk_fvar_app init_name
          (List.map init_args ~f:(Fn.const T_real.SReal))
          T_real.SReal init_args
      in
      let query_params =
        Set.to_list
        @@ Set.Poly.filter_map
             (Set.Poly.union_list (List.map init_args ~f:Term.tvs_of))
             ~f:(fun x ->
               if List.Assoc.mem ~equal:Stdlib.( = ) param_senv x then None
               else Some (x, T_real.SReal))
      in
      let run label compute =
        match
          try compute ~is_valid ~preds:qfl.preds ~query_params
                ~query_left:init_guard head
          with exn_ when not (Timer.is_async exn_) -> None
        with
        | Some (guard, descr) ->
            Debug.print ~id:None
            @@ lazy (sprintf "[omega] reachable-state %s: %s" label descr);
            Some guard
        | None ->
            Debug.print ~id:None
            @@ lazy (sprintf "[omega] reachable-state %s: none proved" label);
            None
      in
      let guards =
        let boxes () = run "boxes" (QflReachInv.compute ~integer_states:false) in
        let polys () = run "polyhedra" QflReachPoly.compute in
        match config.qfl.templates.omega_regular.separate_inv_domain with
        | Boxes -> Option.to_list (boxes ())
        | Polyhedra -> Option.to_list (polys ())
        | Boxes_and_polyhedra -> List.filter_opt [ boxes (); polys () ]
      in
      (* each proved family is closed and contains the query's points on its
         own, so their conjunction is too *)
      if List.is_empty guards then Map.Poly.empty
      else
        Map.Poly.of_alist_exn
        @@ List.map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
            ( pred.name,
              ( pred.args,
                Formula.and_of
                  (List.concat_map guards ~f:(fun guard ->
                       guard pred.name pred.args)) ) ))
    in
    let templ =
      let rounds = config.qfl.templates.omega_regular.separate_inv_rounds in
      if rounds <= 0 then Map.Poly.empty
      else
        try
          let _, invmap, _, _ =
            synthesize_invs ~rounds:(rounds - 1) ~given:boxes qfl
              (init, param_senv, param_constrs)
          in
          invmap
        with Backend_failed msg ->
          Debug.print ~id:None
          @@ lazy ("[omega] template invariants: the back end failed: " ^ msg);
          Map.Poly.empty
    in
    let invmap =
      Map.Poly.merge boxes templ ~f:(fun ~key:_ -> function
        | `Left b -> Some b
        | `Right t -> Some t
        | `Both ((args, b), (args', t)) ->
            Some
              ( args,
                Evaluator.simplify
                @@ Formula.and_of
                     [
                       b;
                       Formula.rename
                         (LogicOld.ren_of_sort_env_list args' args)
                         t;
                     ] ))
    in
    Map.Poly.iteri invmap ~f:(fun ~key ~data:(_, inv) ->
        Debug.print ~id:None
        @@ lazy
             (sprintf "[omega] separate invariant for %s: %s"
                (Ident.name_of_tvar key) (Formula.str_of inv)));
    invmap

  (* [init] is the queried application [X t], its free variables universally
     quantified; [init_guard] restricts them to a precondition, so the
     reachable states over-approximated by the invariant are those reached
     from an instance of [X t] satisfying it *)
  let synthesize_omega_regular_supermartingale ?shared ?init_guard qfl
      (init, param_senv, param_constrs) =
    let shared_env =
      Option.value_map shared ~default:Map.Poly.empty ~f:fst
    in
    if
      not
        (domain_obligations_hold ~shared_env ?init_guard qfl
           (init, param_senv, param_constrs))
    then None
    else if
      Option.is_some shared
      && not
           (match
              ( config.qfl.templates.omega_regular.supermartingale,
                config.qfl.templates.omega_regular.nonneg )
            with
           | LexPMSM, Strong -> true
           | _ -> false)
    then (
      Debug.print ~id:None
      @@ lazy
           "[omega] unknowns shared by every solve are taken by the \
            lexicographic progress-measure synthesis with strong \
            non-negativity only";
      None)
    else
    let init =
      Option.map init ~f:(fun (name, args) -> (name, args, init_guard))
    in
    let invmap =
      match (config.qfl.templates.omega_regular.inv_search, init) with
      | Separate_then_joint, Some (name, args, _) ->
          separate_invariants ?init_guard qfl ~init_name:name ~init_args:args
            (init, param_senv, param_constrs)
      | _ -> Map.Poly.empty
    in
    (* [solved ()]: the PQE solves with a solution so far ([pqe_tally]) *)
    let solved () =
      let ns, _, _, _ = get_pqe_tally () in
      ns
    in
    let solved_before = solved () in
    (* [non_ranking_obligations_hold ()]: whether the obligations a
       certificate needs besides its rankings have a solution, asked alone:
       the existential parameters' constraint, the shared unknowns'
       conditions, and the invariant's (it holds at the initial call, is
       inductive, and keeps every run inside the [requires] domains).  The
       synthesis loops ask them inside each solve of a level, together with
       that level's ranking conditions, and when no solve of a level has a
       solution they still accept the level if no function of its odd
       priority remains (every ranking is then 0, which needs nothing): a
       system whose functions all have even priorities (the dual of an
       all-[mu] system, say) was so accepted with none of these obligations
       asked, and a domain a call leaves was taken as closed (a strict upper
       bound 1 was "proved" on a function whose call leaves [x >= 0], where
       the system leaves the value open). *)
    let non_ranking_obligations_hold (init, invmap, param_senv, param_constrs)
        =
      let inv_templ_paramss, inv_templ_preds =
        gen_inv_templ init param_senv qfl.QFL.Problem.preds
      in
      let inv_sub = Map.Poly.of_alist_exn inv_templ_preds in
      let constrs =
        Set.to_list param_constrs
        @ Option.value_map shared ~default:[] ~f:snd
        @ gen_inv_constrs init inv_sub invmap qfl.preds
      in
      if List.is_empty constrs then true
      else
        let templ_params =
          Map.force_merge_list
          @@ Map.Poly.of_alist_exn param_senv
             :: shared_env
             :: List.map ~f:Logic.to_old_sort_env_map inv_templ_paramss
        in
        Debug.print ~id:None
        @@ lazy
             "[omega] no solve of the synthesis had a solution: the \
              invariant, parameter and shared obligations asked alone";
        match solve_constrs templ_params constrs with
        | Ok (Some _) -> true
        | Ok None -> false
        | Error err -> raise (Backend_failed (Error.to_string_hum err))
    in
    try
      (let arg =
        if simul_inv_syn then (init, invmap, param_senv, param_constrs)
        else synthesize_invs qfl (None, param_senv, param_constrs)
      in
      let res =
    (match config.qfl.templates.omega_regular.supermartingale with
      | SSM -> synthesize_ssm qfl
      | GSSM -> synthesize_gssm qfl
      | LexGSSM -> synthesize_lexgssm qfl
      | PMSM -> synthesize_pmsm qfl
      | LexPMSM -> (
          match config.qfl.templates.omega_regular.nonneg with
          | Strong -> (
              match shared with
              | None -> (
                  (* With parameters to choose ([param_senv], the query's
                     [exists]), the level-by-level loop narrows their region
                     to what the first solve's model allows, and a later
                     solve can then have no model although another first
                     model would have left one: on a controlled random walk
                     [x' = x + k +- 1] kept below 100, one model of the first
                     solve ranked the safe states with [k] in [2, 2.19],
                     where the absorbing violation state is reached and can
                     never be ranked, while [k <= -1.5] makes it unreachable.
                     So a failure is retried with every level in one problem,
                     where the parameters are chosen once for all levels; its
                     solution is a certificate as the loop's is
                     ([synthesize_lexpmsm_one_shot]).  Only a failure is
                     retried, so an answer the loop finds is unchanged. *)
                  fun ((_, _, param_senv, _) as arg) ->
                    match synthesize_lexpmsm qfl arg with
                    | Some _ as r -> r
                    | None when not (List.is_empty param_senv) ->
                        Debug.print ~id:None
                        @@ lazy
                             "[omega] level by level failed: every level in \
                              one problem";
                        synthesize_lexpmsm_one_shot
                          ~shared:(Map.Poly.empty, []) qfl arg
                    | None -> None)
              | Some sh -> (
                  fun arg ->
                    match synthesize_lexpmsm_one_shot ~shared:sh qfl arg with
                    | Some _ as r -> r
                    | None ->
                        Debug.print ~id:None
                        @@ lazy
                             "[omega] no certificate with every level in one \
                              problem: level by level";
                        synthesize_lexpmsm ?shared qfl arg))
          | Lazy_mclc -> synthesize_lexpmsm_lazy qfl))
          arg
      in
      let _, _, arg_senv, _ = arg in
      match res with
      | Some _
        when solved () = solved_before
             && (Option.is_some shared
                || (not (List.is_empty arg_senv))
                || Option.is_some init
                   && List.exists qfl.preds ~f:(fun (p : QFL.Pred.t) ->
                          not (List.is_empty p.arg_constrs))) ->
          if non_ranking_obligations_hold arg then res else None
      | _ -> res)
    with Backend_failed msg ->
      Debug.print ~id:None @@ lazy ("the PQE back end failed: " ^ msg);
      None

  (* A query the backend could not settle used to be returned as
     [Or_error.error_string], which [main.ml]'s [ok_exn] printed as an OCaml
     backtrace -- the most common ending of this path, 69 of 246 QFL files and
     18 of 48 SGCL files.  "The backend did not settle this bound" is an
     ordinary answer, not a failure of the tool, so it is reported as one and
     the file's remaining queries are still run: the query that failed may have
     failed for a reason belonging to the backend rather than to the problem,
     and losing the whole file to that is out of proportion.

     Two things the reader has to be told, because neither is visible in a
     verdict on its own.  A query that runs after one with no answer looks at a
     pareto cache with a hole in it, so whatever bound it proves is weaker than
     the one it would have proved -- its line is marked.  And a run that ends
     with any query unsettled says so in one summary line, because otherwise
     the only way to know is to read every line of a three-minute log. *)
  let is_settled = function Verdict.Valid -> true | _ -> false
  let weakened_by_earlier sols = List.exists sols ~f:(Fn.non is_settled)

  (* what the run has answered so far, for the summary: the fold's accumulator
     cannot serve, because the other two query kinds return an empty one and a
     file may mix them *)
  (* [check_bounds] serves two callers: the fold over a file's queries, and
     [check_dist_bounds]'s CEGAR loop, which probes candidate bounds and passes
     [-1] for the index.  Only the first kind is a query of the file, so only
     those are counted in the summary and only those can be weakened by an
     earlier gap; a probe's verdict is not part of the file's tally, and its
     line is held and printed after the query's own ([print_probe_lines]). *)
  (* [deferred_verdict]: when [Some r], a verdict line is stored in [r]
     instead of printed, so that a caller trying two procedures in turn can
     print the line of the one whose verdict it keeps, as that procedure would
     have printed it *)
  (* [least_query_value]: when set, an upper-bound check asks its constraint
     solver for a certificate whose value at the query's arguments is least
     (the support-function probe of [check_dist_bounds_inner]), rather than
     for any certificate.  The least value is asked only where the solver can
     ask it exactly ([PCSPSolver.solve]'s [objective]); any certificate found
     is checked as without it, so the flag changes which bound is proved,
     never whether a proof is right. *)
  (* [print_query_verdict ... ?info sol time]: one verdict line, "verdict,
     count[, time][, witness][, weakened ...]".  [info] is the number of CEGIS
     iterations of the procedure that decided [sol]; a decided verdict ([valid],
     [invalid]) carries the count whenever [output_iteration] is on, [0] when
     the deciding procedure ran no CEGIS loop (the almost-sure procedure, the
     exponential templates, a closed form, a refutation of the negation), as
     MuVal's own verdicts decided without one print [,0].  So the line's shape
     is a function of the configuration and the verdict, never of which
     procedure answered: where two procedures race in forked copies on one
     query (a value-one lower bound raced against the almost-sure procedure, a
     bound raced against the refutation of its negation), the faster copy
     prints, and without the [0] one file would print "valid, 0" in one run
     and a bare "valid" in the next.  [unknown] and [timeout] lines carry no
     count: no procedure gives them one. *)
  let print_query_verdict ~print_sol ~top_level ~weakened ?(info = None)
      ?(witness = None) sol time =
    if top_level then (verdicts_printed_ref ()) := !(verdicts_printed_ref ()) @ [ sol ];
    let emit line =
      match !(deferred_verdict_ref ()) with
      | Some r -> r := Some line
      | None -> print_endline line
    in
    if print_sol then
      emit @@ String.concat ~sep:", "
      @@ MuCLP.Problem.(
           if config.output_yes_no then lts_str_of_solution else str_of_solution)
           sol
         ::
         (match info with
         | Some n when config.output_iteration -> [ sprintf "%d" n ]
         | None
           when config.output_iteration
                && (match sol with
                   | Verdict.Valid | Verdict.Invalid -> true
                   | _ -> false) ->
             [ "0" ]
         | _ -> [])
      @ (if config.qfl.output_time then [ time ] else [])
      @ (match witness with
        | Some w when config.qfl.output_witness -> [ w ]
        | _ -> [])
      @ if weakened then [ "weakened by an earlier unsettled query" ] else []

  let print_run_summary ~print_sol =
    let sols = !(verdicts_printed_ref ()) in
    if print_sol && List.length sols > 1 then
      let n_of f = List.count sols ~f in
      print_endline
      @@ sprintf "%d queries: %d settled, %d unsettled (%s)" (List.length sols)
           (n_of is_settled)
           (n_of (Fn.non is_settled))
           (String.concat ~sep:", "
           @@ List.filter_map
                MuCLP.Problem.[ Invalid; Unknown; Timeout ]
                ~f:(fun v ->
                  let n = n_of (Stdlib.( = ) v) in
                  if n = 0 then None
                  else Some (sprintf "%d %s" n (Verdict.str_of v))))

  (* The relaxation to the reals lives in [QFL.RelaxReals] (its contract:
     sound for proving an upper bound, never for a refutation); this solver
     only proves, and prints the relaxed problem in its trace. *)
  let mentions_int = QFL.RelaxReals.mentions_int

  (* [lb_widen_int_guards]: a lower bound reads the integer comparisons of
     the bodies and of the bound on the widest real region that agrees with
     them on the integers (see [QFL.RelaxReals.relaxers]); any reading that
     agrees on the integers is sound, and the wide one makes a loop guard
     [n < M] run [ceil (M - n)] rather than [floor (M - n)] times from a real
     state, so a bound linear in [M - n] stays true between the integers *)
  let widen_guards_for (query : QFL.Problem.check) =
    config.qfl.lb_widen_int_guards
    && match query.kind with LB -> true | UB -> false

  let relax_to_reals ?(widen_guards = false) (qfl : QFL.Problem.t)
      (query : QFL.Problem.check) =
    (* through binders: a binder ([unif], [draw], [sup], [rnd]) binds a real
       variable, so its body agrees on the integer states exactly when the
       body's operations do, which is what the relaxation checks; refusing
       every binder left a sample beside an integer loop counter [unknown] *)
    let res =
      QFL.RelaxReals.relax_to_reals ~through_binders:true ~widen_guards qfl
        query
    in
    (match res with
    | Ok (qfl', _) when not (phys_equal qfl qfl') ->
        Debug.print ~id:None
        @@ lazy
             (sprintf "relaxed from the integers to the reals: %s\n"
             @@ QFL.Problem.str_of qfl')
    | _ -> ());
    res

  (* Reading a relaxed problem at its integer states only.

     [integer_states qfl query], on the problem BEFORE [relax_to_reals], is
     [Some (positions, params)] when [config.qfl.integer_states] is on and
     some function argument is integral or some query parameter is
     integer-sorted: [positions] gives, per function, the indices of its
     integral arguments ([integral_positions]: the integer-sorted ones, and
     the real ones that hold an integer at every state the query reaches), and
     [params] the query's integer parameters; otherwise [None], and the
     checker states every obligation at every real state as before.

     Why this is sound.  Let [I] be the set of states whose arguments at
     [positions] are integers.  The relaxed problem agrees with the input at
     every state of [I] (the contract of [relax_to_reals]), the query's state
     is in [I], and a state of [I] applies the functions only at states of
     [I] (the guarantee of [integral_positions]).  So on [I] the least
     fixpoint is that of the equations restricted to [I] -- each value at a
     state of [I] depends only on values at states of [I] -- and the query
     reads it only there.  Park induction for an upper bound and the
     post-fixpoint-with-ranking rule for a lower bound hold over any state
     space, so their obligations need to hold on [I] only, and each
     obligation of a function is stated under [is_int] of its integral
     arguments ([integer_state_guard]).  An obligation left without the
     hypothesis (the acceleration's, the Pareto cache's, the unfolded
     functions' non-negativity) is only stronger.

     Why it can matter.  On the reals the value of [X x =mu if x >= 1 then 1 +
     X (x - 1) else 0] is [floor x] (for [x >= 0]), so no linear post-fixpoint
     valid at every real state exceeds [x - 1], and [X 3 >= 3] cannot be
     proved; at the integer states the post-fixpoint [x] proves it. *)
  (* [integral_positions qfl query]: per function, its arity and the indices
     of the arguments that are integers at every state the query reaches
     ([QflReachInv.integral_positions] from the query's own application).
     Guarantees: the set of states whose arguments at these positions are
     integers contains the query's state and is closed under the
     applications of every body. *)
  let integral_positions (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    QflReachInv.integral_positions ~preds:qfl.preds
      ~query_ints:
        (Set.Poly.of_list
        @@ List.filter_map query.params ~f:(fun (x, s) ->
            if Term.is_int_sort s then Some x else None))
      [ (query.name, query.args) ]

  (* [integer_states_reading qfl query]: the value [integer_states] has when
     [config.qfl.integer_states] is on, whatever the switch says (the raced
     copy of [qfl.integer_states_raced] reads it with the switch off) *)
  let integer_states_reading (qfl : QFL.Problem.t) (query : QFL.Problem.check)
      =
    let positions = integral_positions qfl query in
    let params =
      List.filter_map query.params ~f:(fun (x, s) ->
          if Term.is_int_sort s then Some x else None)
    in
    if List.is_empty positions && List.is_empty params then None
    else Some (positions, params)

  let integer_states (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    if not config.qfl.integer_states then None
    else integer_states_reading qfl query

  (* [integer_state_guard positions name args]: [is_int] of each argument of
     [args] at an integer position of the function [name] *)
  let integer_state_guard positions name args =
    match List.Assoc.find positions ~equal:Ident.tvar_equal name with
    | Some (arity, is) when List.length args = arity ->
        List.map is ~f:(fun i ->
            let x, s = List.nth_exn args i in
            Formula.mk_atom @@ T_irb.mk_is_int @@ Term.mk_var x s)
    | _ -> []

  (* [refuse_unsound_query_shape ~fsub ~recursive query] refuses, through
     [Common.Refusal], a bound query whose certificate below would not be one,
     and returns [()] otherwise.

     The checker certifies [F args ⋈ bound] by replacing EVERY recursive
     function [G] (a predicate [unfold] keeps) by a template of the query's
     direction: a pre-fixpoint [P_G >= lfp G] for an upper bound, a
     post-fixpoint [Q_G <= lfp G] for a lower one.  That proves the query only
     if the query is monotone in the replaced applications in the direction
     that makes the approximation safe, so the contract, read after inlining
     [fsub] into the query, is:
     - [bound], [args] and the antecedent [left] apply no recursive function:
       there the approximation goes the wrong way round (for [F 1 <= G 1] the
       pre-fixpoint [P_G] over-approximates [G], and [F 1 <= P_G 1] says
       nothing about [F 1 <= G 1]: with [F x = 1] and [G x =mu 0.5 * G x],
       least fixpoint 0, the template [P_G = 1] satisfies every constraint and
       the false bound was answered valid);
     - the head [F args], once inlined, is nondecreasing in every recursive
       application it contains, seen per branch of its conditionals (whose
       conditions must be free of them): a branch is built from them by sums,
       products with and divisions by a factor free of them that is not a
       negative constant, a subtraction of a term free of them, and [max] or
       [min] of any arity and nesting, or it is a combination of them whose
       constant coefficients, equal applications summed, are all nonnegative
       ([1 - G x <= b] is a lower bound on [G], again the wrong direction).
     A comparison between two fixpoints needs the two sides approximated in
     opposite directions in one certificate, which this checker does not
     build.

     The same test is applied to the body of every recursive equation in
     [preds] (already inlined by [unfold]): Park induction -- a pre-fixpoint
     [P >= Phi(P)] bounds [lfp Phi] from above (Knaster-Tarski) -- and the
     post-fixpoint-with-ranking argument for lower bounds both need [Phi]
     monotone, and the templates do not check it.  Without the test the
     equation [X x =mu if x > 0 then 1 - X (x - 1) else 0], whose solution has
     [X 1 = 1], admitted the pre-fixpoint [X = 1/2] ([1/2 >= 1 - 1/2],
     [1/2 >= 0]), and the false bound [X 1 <= 1/2] was answered valid.  A
     factor mentioning a variable is assumed nonnegative here as in the head:
     that assumption is the program's obligation and is not checked. *)
  let refuse_unsound_query_shape ~fsub ~recursive ~(preds : QFL.Pred.t list)
      (query : QFL.Problem.check) =
    let applied t =
      Set.Poly.filter_map (Term.fvar_apps_of t) ~f:(function
        | Term.FunApp (FVar (name, _, _), _, _) when Set.mem recursive name ->
            Some name
        | _ -> None)
    in
    let free t = Set.is_empty (applied t) in
    let constant t =
      if free t && Set.is_empty (Term.tvs_of t) then
        match Evaluator.simplify_term t with
        | t when T_real.is_real t -> Some (T_real.let_real t)
        | t when T_int.is_int t -> Some (Q.of_bigint (T_int.let_int t))
        | _ -> None
      else None
    in
    (* a factor free of recursive functions that is not a negative constant;
       one that mentions a variable is taken to be nonnegative, the same
       obligation every recursive body already carries (a choice weight [p] in
       [p * G x + (1 - p) * G y] is a probability by the program's contract) *)
    let factor t =
      free t
      && ((not (Set.is_empty (Term.tvs_of t)))
         || Option.exists (constant t) ~f:(fun c -> Q.(geq c zero)))
    in
    (* [minmax t]: [Some (op, args)] when [t] applies [max] or [min]
       (of any arity), with [args] flattened through nested applications of
       the same operator and sorted by their printed form.  Both operators
       are associative and commutative, so [max (max a b) c], [max a (max b
       c)] and [max c b a] denote the same value and get one argument list,
       and so one key in [linear] below. *)
    let rec minmax t =
      match t with
      | Term.FunApp (FVar (Ident.Tvar (("max" | "min") as op), _, _), args, _)
        ->
          let args =
            List.concat_map args ~f:(fun a ->
                match minmax a with
                | Some (op', args') when String.equal op op' -> args'
                | _ -> [ a ])
          in
          Some
            ( op,
              List.sort args ~compare:(fun a b ->
                  String.compare (Term.str_of a) (Term.str_of b)) )
      | _ -> None
    in
    let key t =
      match minmax t with
      | Some (op, args) ->
          sprintf "%s(%s)" op (String.concat_map_list ~sep:", " args ~f:Term.str_of)
      | None -> Term.str_of t
    in
    (* [nondecreasing t]: [t] is nondecreasing in the value of every recursive
       application it contains.  The test is compositional: a sum of
       nondecreasing terms is one, as is a product with or a quotient by a
       [factor], a subtraction of a term free of recursive functions, a
       conditional whose condition is free of them and whose branches are
       nondecreasing, an integral or an expectation of a nondecreasing
       integrand, and a [max] or [min] of nondecreasing arguments (both
       operators are nondecreasing in each argument, at any arity and any
       nesting).  Or [t] is a combination ([linear]) of atoms each
       nondecreasing with non-negative coefficients, which admits a
       subtraction that cancels: [G a + G b * 1/2 - G a * 1/2].

       It used to read a [max]/[min] by selecting, for [i = 0, 1, ...], the
       [i]-th argument of every application at once, which is unsound twice
       over: [max (G x) 1 - max (G x) 0] was accepted because each selection
       cancels ([G x - G x], [1 - 0]) although the term falls from 1 to 0 as
       [G x] goes from 0 to 1, and with two applications of different arity
       the selection stopped at the shorter one, so the longer one's last
       arguments were never read.  It also refused [max (max a b) c] for any
       [a], [b], [c], since a selection could return a [max] itself. *)
    let memo = Hashtbl.create (module String) in
    let rec nondecreasing t =
      free t
      ||
      let k = Term.str_of t in
      match Hashtbl.find memo k with
      | Some b -> b
      | None ->
          let b =
            structural t
            || Option.exists (linear t) ~f:(Map.for_all ~f:(fun c -> Q.(geq c zero)))
          in
          Hashtbl.set memo ~key:k ~data:b;
          b
    and structural t =
      match QFL.Unif.let_unif t with
      | Some (_, body) ->
          (* the integral is monotone in its integrand *)
          nondecreasing body
      | None -> (
      match QFL.Moments.let_draw t with
      | Some (_, _, _, body) ->
          (* so is an expectation against any probability distribution *)
          nondecreasing body
      | None -> (
      match minmax t with
      | Some (_, args) -> List.for_all args ~f:nondecreasing
      | None -> (
      match t with
      | Term.FunApp (FVar (name, _, _), args, _) when Set.mem recursive name ->
          List.for_all args ~f:free
      | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ t1; t2 ], _) ->
          nondecreasing t1 && nondecreasing t2
      | Term.FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ t1; t2 ], _) ->
          nondecreasing t1 && free t2
      | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ t1; t2 ], _) ->
          (factor t1 && nondecreasing t2) || (factor t2 && nondecreasing t1)
      | Term.FunApp ((T_real.RDiv | T_num.NDiv _), [ t1; t2 ], _) ->
          nondecreasing t1 && factor t2
      | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) ->
          free c && nondecreasing t1 && nondecreasing t2
      | _ -> false)))
    (* [linear t]: [t] as a combination of atoms with constant coefficients,
       each atom keyed by [key] so that equal atoms are summed, plus a part
       free of recursive functions; [None] when [t] is not of that shape.  An
       atom is a recursive application to arguments free of recursive
       functions, or a [max]/[min] whose arguments are [nondecreasing] (so
       the atom is): a combination of nondecreasing atoms with non-negative
       coefficients is nondecreasing.  A head normalised to [G a + G b * 1/2
       - G a * 1/2] is nondecreasing although it subtracts an application:
       the coefficient of [G a] is [1/2]. *)
    and linear t =
      let scale c = Map.Poly.map ~f:(fun d -> Q.(c * d)) in
      let sum m1 m2 =
        Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
          | `Both (c, d) -> Some Q.(c + d)
          | `Left c | `Right c -> Some c)
      in
      if free t then Some Map.Poly.empty
      else
        match t with
        | Term.FunApp (FVar (name, _, _), args, _)
          when Set.mem recursive name && List.for_all args ~f:free ->
            Some (Map.Poly.singleton (key t) Q.one)
        | _ when Option.is_some (minmax t) ->
            let _, args = Option.value_exn (minmax t) in
            if List.for_all args ~f:nondecreasing then
              Some (Map.Poly.singleton (key t) Q.one)
            else None
        | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ t1; t2 ], _)
          ->
            Option.map2 (linear t1) (linear t2) ~f:sum
        | Term.FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ t1; t2 ], _)
          ->
            Option.map2 (linear t1) (linear t2) ~f:(fun m1 m2 ->
                sum m1 (scale Q.minus_one m2))
        | Term.FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ t1 ], _) ->
            Option.map (linear t1) ~f:(scale Q.minus_one)
        | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ t1; t2 ], _)
          -> (
            match (constant t1, constant t2) with
            | Some c, _ -> Option.map (linear t2) ~f:(scale c)
            | _, Some c -> Option.map (linear t1) ~f:(scale c)
            | None, None -> None)
        | Term.FunApp ((T_real.RDiv | T_num.NDiv _), [ t1; t2 ], _) -> (
            match constant t2 with
            | Some c when not (Q.equal c Q.zero) ->
                Option.map (linear t1) ~f:(scale Q.(one / c))
            | _ -> None)
        | _ -> None
    in
    let head =
      Term.subst_funcs fsub
      @@ Term.mk_fvar_app query.name
           (List.map query.args ~f:(Fn.const T_real.SReal))
           T_real.SReal query.args
    in
    let wrong_side =
      Set.Poly.union_list
      @@ List.map ~f:(Term.subst_funcs fsub >> applied)
      @@ (query.bound :: query.args)
      @ Option.to_list (Option.map query.left ~f:T_bool.of_formula)
    in
    match Set.min_elt wrong_side with
    | Some name ->
        Common.Refusal.refuse
          "the bound or the antecedent of the query applies %s, a recursive \
           function: the bound checker approximates every recursive function \
           in the direction of the query, so a comparison between two \
           fixpoints is not certified soundly"
          (Ident.name_of_tvar name)
    | None ->
        (* per branch of the conditionals lifted to the top, so that a
           cancellation across a branch is seen; or as it stands, which reads
           a conditional inside an operand without the lifting's product of
           branches *)
        let seen_nondecreasing t =
          nondecreasing t
          || List.for_all (Term.elim_ite t) ~f:(fun (cond, t) ->
                 free (T_bool.of_formula cond) && nondecreasing t)
        in
        if not (seen_nondecreasing head) then
          Common.Refusal.refuse
            "the query's function, once its non-recursive definition is \
             inlined, is not seen to be nondecreasing in the recursive \
             functions it applies (%s), so approximating them in the direction \
             of the query does not bound it in that direction"
            (Term.str_of head);
        List.iter preds ~f:(fun (pred : QFL.Pred.t) ->
            if not (seen_nondecreasing pred.body) then
              Common.Refusal.refuse
                "the body of %s is not seen to be nondecreasing in the \
                 recursive functions it applies (%s): the bound checker's \
                 certificates (a pre-fixpoint for an upper bound, a \
                 post-fixpoint with a ranking function for a lower one) bound \
                 a least fixpoint only of a monotone equation"
                (Ident.name_of_tvar pred.name)
                (Term.str_of pred.body))

  (* whether a term or formula satisfying [term_mentions] or
     [formula_mentions] occurs in the equations or the query *)
  let problem_mentions ~term_mentions ~formula_mentions (qfl : QFL.Problem.t) =
    List.exists qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
        term_mentions pred.body
        || List.exists (pred.annots @ pred.arg_constrs) ~f:formula_mentions)
    ||
    match qfl.query with
    | Check q ->
        List.exists (q.bound :: q.args) ~f:term_mentions
        || Option.exists q.left ~f:formula_mentions
        || formula_mentions q.econstr
    | DistCheck q ->
        List.exists q.args ~f:term_mentions || formula_mentions q.bound
    | Finite q ->
        List.exists q.args ~f:term_mentions
        || Option.exists q.left ~f:formula_mentions

  (* whether a sampling binder ([unif r. F] or [draw z ~ D. F]) occurs in
     the equations or the query: both are integrated by the checker, and both
     need the templates without conditions of their own *)
  let mentions_unif =
    problem_mentions ~term_mentions:QFL.Moments.sample_term_mentions
      ~formula_mentions:QFL.Moments.sample_formula_mentions

  (* [bound_domains_check qfl query]: [Ok ()] when the domains the functions'
     [requires] declare are proved closed and the query starts in one: every
     obligation of [domain_closure_obligations] with no invariant (every call
     a body reaches under its guards, from a state of the caller's domain,
     lands in the callee's), and the query's own call in its function's
     domain under the query's antecedent, is valid (a query parameter or a
     free variable is quantified universally) -- the closure obligations at
     every real state of the domains, or else at their integer states (the
     comment of [closed] below); else [Error reason], naming
     the kind of the first obligation not proved: a call leaving a domain,
     or the query's own call outside its function's domain.  [Ok ()] at once
     when no function declares [requires].

     The meaning it serves: a function declaring [requires D] is defined by
     its equation at the states of [D] only, and its value elsewhere is not
     determined by the system (the almost-sure procedure reads [requires]
     the same way).  Contract: [Ok ()] licenses asking every pre-fixpoint,
     post-fixpoint, ranking and non-negativity condition of a function only
     at the states of its domain, and the bound is then a consequence of the
     system.  Why: the query starts in a domain and no call leaves the
     domains, so every value the runs from the query read is one the
     restricted equations define, and the least fixpoint of the restricted
     system is the value asked.  With [Error] the bound checker answers
     [unknown]: some call reads a value the system leaves open, so a
     certificate read inside the domains alone could under-state it (an
     upper bound 1/2 was accepted where a body's call leaves [x >= 0] and the
     value read everywhere is 1), and reading the equation at every state
     instead would answer a question the input did not ask.  An obligation
     Z3 does not prove valid (refuted, unknown, or past the 5 s budget the
     reachable-state invariant's questions use) is not proved. *)
  let bound_domains_check (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    let valid ob =
      let holds =
        try
          Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
            (LogicOld.get_fenv ()) ob
        with exn_ when not (Timer.is_async exn_) -> false
      in
      if not holds then
        Debug.print ~id:None
        @@ lazy
             (sprintf
                "a domain declared by requires is not shown to be closed (or \
                 to hold at the query): %s is not proved valid"
                (Formula.str_of ob));
      holds
    in
    (* closed at every real state of the domains, or else at their integer
       states: with [I] the states whose arguments at [integral_positions]
       are integers, which contains the query's state and is closed under
       every call, the runs from the query stay in [D /\ I] once every call
       from a state of [D /\ I] lands in [D]; the conditions are still asked
       on all of [D], a superset, so [Ok] keeps its contract.  Why: a
       problem relaxed from the integers (or one over the reals that only
       ever steps by integers) has guards such as [x != 0] whose real reading
       lets [x - 1] leave [x >= 0] from [x] in [(0, 1)], a state no run
       reaches; without this its query was answered [unknown] at once. *)
    let closed () =
      List.for_all (domain_closure_obligations Map.Poly.empty qfl.preds) ~f:valid
      ||
      match integral_positions qfl query with
      | [] -> false
      | positions ->
          let closed_at_ints =
            List.for_all
              (domain_closure_obligations
                 ~guard:(fun (pred : QFL.Pred.t) ->
                   integer_state_guard positions pred.name pred.args)
                 Map.Poly.empty qfl.preds)
              ~f:valid
          in
          if closed_at_ints then (
            ActCensus.note "qfl.domains_closed_at_integer_states";
            Debug.print ~id:None
            @@ lazy
                 "the domains declared by requires are closed at their \
                  integer states (the query's state and every call keep the \
                  integral arguments integers)");
          closed_at_ints
    in
    if List.for_all qfl.preds ~f:(fun p -> List.is_empty p.arg_constrs) then
      Ok ()
    else if not (closed ()) then Error "a call leaves the requires domain"
    else
      let premise = Option.value query.left ~default:(Formula.mk_true ()) in
      if
        List.for_all (domain_of_call qfl.preds query.name query.args)
          ~f:(fun phi -> valid (Formula.mk_imply premise phi))
      then Ok ()
      else Error "the query's call is outside the requires domain"

  (* [eliminate_known qfl]: [QFL.UnitInterval.eliminate_constant_functions]
     on [qfl], taking the functions with a declared domain too when
     [si_closed_domains] is on and the domains are proved closed: every
     obligation of [domain_closure_obligations] with no invariant (each call
     a body reaches under its guards from a state of its function's domain
     lands in the callee's) valid by Z3 within 5 s.  Exact in both cases
     (the closed system restricted to its domains has the solution the input
     means there, and the rules hold of it); with a domain not proved
     closed, such functions are taken as they are, as before. *)
  let eliminate_known (qfl : QFL.Problem.t) =
    let has_domain =
      List.exists qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          not (List.is_empty p.arg_constrs))
    in
    let domains_closed =
      config.qfl.templates.omega_regular.si_closed_domains && has_domain
      && List.for_all
           (domain_closure_obligations Map.Poly.empty qfl.preds)
           ~f:(fun ob ->
             try
               Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
                 (LogicOld.get_fenv ()) ob
             with exn_ when not (Timer.is_async exn_) -> false)
    in
    let ((_, elim) as res) =
      QFL.UnitInterval.eliminate_constant_functions ~domains_closed qfl
    in
    if
      domains_closed
      && List.exists elim ~f:(fun (y, _) ->
             List.exists qfl.preds ~f:(fun (p : QFL.Pred.t) ->
                 Ident.tvar_equal p.name y
                 && not (List.is_empty p.arg_constrs)))
    then ActCensus.note "qfl.si_closed_domains";
    res

  (* [domain_guard preds name args]: the domain of the function [name]
     ([requires], declared over its own arguments) restated over [args], the
     names a condition on that function uses; [[]] when it declares none or
     is not one of [preds]. *)
  let domain_guard (preds : QFL.Pred.t list) name args =
    match
      List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name name)
    with
    | None -> []
    | Some p when List.is_empty p.arg_constrs -> []
    | Some p ->
        let ren = LogicOld.ren_of_sort_env_list p.args args in
        List.map p.arg_constrs ~f:(Formula.rename ren)

  (* [mode_arguments preds pred]: the arguments of [pred] that every call of
     [pred] in the bodies of [preds] (the recursive functions) passes either
     as a variable of the same name (the caller's copy of it, unchanged) or
     as a closed term (a constant), e.g. a failure flag that the loops keep
     or set to [-1].  Through the recursion such an argument takes only the
     values it entered with and those constants; [[]] when no function of
     [preds] calls [pred].  Names matter here only as a heuristic: a wrong
     guess costs a template split, never soundness. *)
  let mode_arguments (preds : QFL.Pred.t list) (pred : QFL.Pred.t) =
    let calls =
      List.concat_map preds ~f:(fun (p : QFL.Pred.t) ->
          List.filter_map (calls_under_guards [] p.body)
            ~f:(fun (_, g, args) ->
              if Ident.tvar_equal g pred.name then Some args else None))
    in
    if List.is_empty calls then []
    else
      List.filter_mapi pred.args ~f:(fun i (x, s) ->
          if
            List.for_all calls ~f:(fun args ->
                match List.nth args i with
                | Some (Term.Var (y, _, _)) -> Ident.tvar_equal x y
                | Some t -> Set.is_empty (Term.tvs_of t)
                | None -> false)
          then Some (x, s)
          else None)

  (* [guard_atoms t]: the atoms of every if-then-else condition in [t] *)
  let rec guard_atoms t =
    match t with
    | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) ->
        let pos, neg =
          Formula.atoms_of ~nrec:true (Formula.of_bool_term c)
        in
        List.map (Set.to_list (Set.union pos neg)) ~f:(fun a ->
            Formula.mk_atom a)
        @ guard_atoms t1 @ guard_atoms t2
    | Term.FunApp (_, ts, _) -> List.concat_map ts ~f:guard_atoms
    | Term.LetTerm (_, _, def, body, _) -> guard_atoms def @ guard_atoms body
    | Term.Var _ -> []

  (* [with_mode_guard_annots preds all_preds]: [preds] with each function's
     template hints ([annots]) extended by the guard atoms, taken from every
     body of [all_preds], that mention only that function's mode arguments
     ([mode_arguments], over the calls in [preds]) by name.  Why: a lower
     bound on reaching a region that a flag closes (a loop that may set [safe := -1], after which the
     run can only end outside the region) needs a post-fixpoint that is 0
     where the flag is set and decreases along the loop where it is not; a
     template affine on a piece that holds both flag values cannot be both
     (non-negative and at most its successors' value where the flag is set
     forces it to 0 there, hence constant and then non-positive where it is
     not), so no certificate exists until the template splits on the flag's
     guard.  Annotations change only the template shape: every obligation is
     unchanged, so the result is sound whatever the hints are.  They do not
     refine it, though: each annotation's branch is one affine piece, which
     may merge branches of the body's own conditionals, so the caller keeps
     the unsplit templates as a retry.
     Guarantees: [preds] in the same order, each with its [annots] extended
     (never shortened), and every other field unchanged. *)
  let with_mode_guard_annots (preds : QFL.Pred.t list)
      (all_preds : QFL.Pred.t list) =
    let atoms =
      List.dedup_and_sort ~compare:(fun a b ->
          String.compare (Formula.str_of a) (Formula.str_of b))
      @@ List.concat_map all_preds ~f:(fun (p : QFL.Pred.t) ->
          guard_atoms p.body)
    in
    List.map preds ~f:(fun (pred : QFL.Pred.t) ->
        let modes =
          Set.Poly.of_list @@ List.map (mode_arguments preds pred) ~f:fst
        in
        let extra =
          List.filter atoms ~f:(fun a ->
              let vs = Formula.tvs_of a in
              (not (Set.is_empty vs))
              && Set.is_subset vs ~of_:modes
              && not
                   (List.exists pred.annots ~f:(fun b ->
                        String.equal (Formula.str_of a) (Formula.str_of b))))
        in
        if List.is_empty extra then pred
        else (
          Debug.print ~id:None
          @@ lazy
               (sprintf "template split on mode guards: %s: %s"
                  (Ident.name_of_tvar pred.name)
                  (String.concat_map_list ~sep:", " extra ~f:Formula.str_of));
          { pred with annots = pred.annots @ extra }))

  (* [?int_states]: [integer_states] of the problem as read, for a caller
     that relaxed it already; absent, it is computed here from [qfl] *)
  let rec check_bounds ?(finite = false) ~print_sol ?int_states
      (i, sols, pareto_cache) qfl (query : QFL.Problem.check) =
    let int_states =
      match int_states with
      | Some int_states -> int_states
      | None -> integer_states qfl query
    in
    match relax_to_reals ~widen_guards:(widen_guards_for query) qfl query with
    | Ok (qfl', query') ->
        check_bounds_over_reals ~finite ~print_sol ~int_states
          (i, sols, pareto_cache) qfl' query'
    | Error reason ->
        Debug.print ~id:None
        @@ lazy
             (sprintf
                "[8. Solver result]\n\
                 result: unknown\n\
                 reason: the problem is over the integers and cannot be \
                 relaxed to the reals soundly: %s"
                reason);
        print_query_verdict ~print_sol ~top_level:(i >= 0)
          ~weakened:(weakened_by_earlier sols) Verdict.Unknown "0.000000s";
        Or_error.return (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ])

  (* [templates.retry]: the bound check with two template shapes, the
     configured one ([None]) and the retry's ([Some (r.prefp, r.postfp)]).
     Sound whichever answers: only the templates differ between the
     attempts, and each attempt's certificate is checked against the same
     pre-/post-fixpoint, non-negativity and query obligations, so a [valid]
     of either attempt is a certificate of the query, and an [invalid] of
     either is the refutation the shapes do not enter.  The query counts
     once: [verdicts_printed] is reset to what it was before the attempts
     and only the kept attempt's verdict is re-added (when the query is one
     of the file's, [i >= 0]), and only its verdict line is printed.  A
     problem with integrals is not retried: [templates_for] forces its shape.

     Two schedules.  Raced ([shapes_raced]): both shapes at once, each in a
     forked copy of this process ([PCSatCommon.ForkedQuery.race_all]); the
     first copy to send back [valid] or [invalid] is kept and the other is
     killed with its descendants; when neither settles, the result is the
     one the sequence below would keep (the configured shape's refusal,
     otherwise the retry's answer, otherwise the configured shape's).  Why:
     neither shape subsumes the other -- the body-guard partition answers
     most loops in a few linear rounds but cannot split a piece the body
     does not split, and on a query where its search does not end, the
     sequence never reaches the free-hyperplane shape that answers in
     seconds; raced, the time is that of the faster shape, at the cost of a
     second copy's CPU while both run.  A decisive value is one the sequence
     could have produced (each copy starts from this process's state and
     its changes are lost), so the race changes which certificate is found
     first, never whether a verdict is right.  Contract of a copy: it sends
     back plain data (its verdict, its held-back line, an error's text or a
     refusal's reason; [Marshal], no extensible variant) and prints no
     verdict line.  The cache entry of the query is [None], so the race runs
     only where no caller reads the entry: without a pareto cache, and only
     for a query of the file ([i >= 0]).  A probe of [check_dist_bounds]
     ([i < 0]) reads its entry, the upper bound's pre-fixpoint, to evaluate
     the bound at the query's arguments; a copy cannot send that certificate
     back (its terms hold extensible-variant constructors, which [Marshal]
     does not preserve), and an entry dropped there made every probe
     unsettled and the distribution query [unknown] where either shape alone
     answers [valid].  In sequence (otherwise: a probe, a stated
     [first_budget_s], a pareto cache, or another domain alive, since OCaml
     refuses to fork beside a running domain): the configured shape first,
     and the retry's only when the first ends unsettled ([unknown], a
     back-end failure, or its budget spent), whose result, cache entry
     included, is returned as it is. *)
  and check_bounds_over_reals ~finite ~print_sol ~int_states
      (i, sols, pareto_cache) qfl (query : QFL.Problem.check) =
    match config.qfl.templates.retry with
    | Some retry when not (mentions_unif qfl) ->
        let saved = !(verdicts_printed_ref ()) in
        let outer = !(deferred_verdict_ref ()) in
        let emit line =
          Option.iter line ~f:(fun l ->
              match outer with Some r -> r := Some l | None -> print_endline l)
        in
        let counted v = saved @ if i >= 0 then Option.to_list v else [] in
        let decides = function
          | Some v -> is_settled v || Stdlib.(v = Verdict.Invalid)
          | None -> false
        in
        let retry_shape = Some (retry.prefp, retry.postfp) in
        let shapes_raced =
          i >= 0
          && Option.is_none retry.first_budget_s
          && (match config.qfl.pareto_cache with No_cache -> true | _ -> false)
          && not (Common.Util.Task.other_domains_live ())
        in
        if shapes_raced then (
          (* in a copy: one shape's attempt, its line held back *)
          let in_copy shape () =
            let line = ref None in
            (deferred_verdict_ref ()) := Some line;
            let r =
              try
                match
                  check_bounds_over_reals_shaped ~finite ~shape ~print_sol
                    ~int_states (i, sols, pareto_cache) qfl query
                with
                | Ok (sols', _) -> `Ran (List.last sols', None)
                | Error e -> `Ran (None, Some (Error.to_string_hum e))
              with Common.Refusal.Refused why -> `Refused why
            in
            (r, !line)
          in
          let keep (r, line) =
            match r with
            | `Refused why ->
                (verdicts_printed_ref ()) := saved;
                raise (Common.Refusal.Refused why)
            | `Ran (v, error) -> (
                (verdicts_printed_ref ()) := counted v;
                emit line;
                match error with
                | Some e -> Error (Error.of_string e)
                | None ->
                    Or_error.return
                      ( sols @ [ Option.value v ~default:Verdict.Unknown ],
                        pareto_cache @ [ None ] ))
          in
          Common.PhaseTime.event "qfl-template-race";
          match
            Common.PhaseTime.with_phase "qfl-template-race" (fun () ->
                PCSatCommon.ForkedQuery.race_all ~tree:true
                  ~ms:(86_400 * 1000)
                  ~names:[ "template"; "template-retry" ]
                  ~decisive:(function `Ran (v, _), _ -> decides v | _ -> false)
                  [ in_copy None; in_copy retry_shape ])
          with
          | `First (k, r) ->
              if k = 1 then Common.PhaseTime.event "qfl-template-retry";
              Debug.print ~id:None
              @@ lazy
                   (sprintf "[retry] the %s template shape settled the query first"
                      (if k = 0 then "configured" else "retry"));
              keep r
          | `None_decisive got -> (
              match (got.(0), got.(1)) with
              | (Some ((`Refused _, _) as r), _) | (_, Some r) | (Some r, None) ->
                  keep r
              | None, None ->
                  (* both copies died (a memory cap, a signal) or raised;
                     the sequence would have ended the run there, the race
                     reports the query unsettled *)
                  (verdicts_printed_ref ()) := saved;
                  print_query_verdict ~print_sol ~top_level:(i >= 0)
                    ~weakened:(weakened_by_earlier sols) Verdict.Unknown
                    "0.000000s";
                  Or_error.return
                    (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ])))
        else
        let attempt ?budget shape =
          let line = ref None in
          (deferred_verdict_ref ()) := Some line;
          let timers = !Timer.timers in
          let res =
            Exn.protect
              ~finally:(fun () -> (deferred_verdict_ref ()) := outer)
              ~f:(fun () ->
                let run () =
                  check_bounds_over_reals_shaped ~finite ~shape ~print_sol
                    ~int_states (i, sols, pareto_cache) qfl query
                in
                match budget with
                | Some s when s > 0 ->
                    Timer.enable_timeout s Fn.id ignore run
                      (fun _ res -> res)
                      (fun _ -> function
                        | Timer.Timeout ->
                            (* the stopwatch the interrupted attempt pushed is
                               dropped with it *)
                            Timer.timers := timers;
                            Debug.print ~id:None
                            @@ lazy
                                 (sprintf
                                    "[retry] the first template shape spent \
                                     its %d s"
                                    s);
                            Or_error.return
                              (sols @ [ Verdict.Timeout ], pareto_cache @ [ None ])
                        | e -> raise e)
                | _ -> run ())
          in
          let v =
            match res with Ok (sols', _) -> List.last sols' | Error _ -> None
          in
          (res, v, !line)
        in
        let keep (res, v, line) =
          (verdicts_printed_ref ()) := counted v;
          emit line;
          res
        in
        let ((_, v1, _) as a1) =
          attempt ?budget:retry.first_budget_s None
        in
        if decides v1 then keep a1
        else (
          Common.PhaseTime.event "qfl-template-retry";
          Debug.print ~id:None
          @@ lazy "[retry] the first template shape did not settle the query";
          keep (attempt retry_shape))
    | _ ->
        check_bounds_over_reals_shaped ~finite ~shape:None ~print_sol
          ~int_states (i, sols, pareto_cache) qfl query

  (* [shape]: [Some (prefp, postfp)] replaces the configured pre- and
     post-fixpoint template shapes for this check.  [finite]: the query is
     [QFL.Problem.check_of_finite] of a finiteness query, an upper bound
     whose own obligation is dropped: the certificate is then a pre-fixpoint
     with real values, which bounds the least solution at every state its
     obligations are asked at, so the solution is finite there *)
  and check_bounds_over_reals_shaped ~finite ~shape ~print_sol ~int_states
      (i, sols, pareto_cache) qfl (query : QFL.Problem.check) =
    Timer.start ();
    let state_guard, query =
      match int_states with
      | None -> ((fun _ _ -> []), query)
      | Some (positions, params) ->
          ActCensus.note "qfl.integer_states.guarded";
          (* a quantified integer parameter of the query ranges over the
             integers: [is_int] of it joins the query's antecedent *)
          let param_guards =
            List.filter_map query.params ~f:(fun (x, s) ->
                if List.mem params x ~equal:Ident.tvar_equal then
                  Some (Formula.mk_atom @@ T_irb.mk_is_int @@ Term.mk_var x s)
                else None)
          in
          ( integer_state_guard positions,
            if List.is_empty param_guards then query
            else
              {
                query with
                left =
                  Some
                    (Formula.and_of
                       (param_guards @ Option.to_list query.left));
              } )
    in
    (* a refusal of the input, not an internal error: the bound checking below
       is built for least fixpoints only *)
    if not @@ QFL.Problem.has_only_mu qfl then
      Common.Refusal.refuse
        "the QFL bound checker handles least fixpoints (=mu) only, and this \
         problem defines a greatest fixpoint (=nu)";
    (* The domains [requires] declares are read only when shown closed
       ([bound_domains_check]): then every condition on a function is asked
       at the states of its domain alone.  Otherwise the answer is
       [unknown], with the reason: a call reads a value the system leaves
       undetermined. *)
    match
      if List.for_all qfl.preds ~f:(fun p -> List.is_empty p.arg_constrs) then
        Ok (qfl, state_guard)
      else
        match bound_domains_check qfl query with
        | Ok () ->
            Debug.print ~id:None
            @@ lazy
                 "the domains declared by requires are closed and hold at the \
                  query: every condition is asked inside them";
            let preds = qfl.preds in
            Ok
              ( qfl,
                fun name args -> state_guard name args @ domain_guard preds name args
              )
        | Error reason -> Error reason
    with
    | Error reason ->
        Debug.print ~id:None
        @@ lazy
             (sprintf "[8. Solver result]\nresult: unknown\nreason: %s" reason);
        print_query_verdict ~print_sol ~top_level:(i >= 0)
          ~weakened:(weakened_by_earlier sols) Verdict.Unknown
          (sprintf "%fs" (Timer.stop ()));
        Or_error.return (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ])
    | Ok (qfl, state_guard) ->
    (* every non-recursive function with a finite call tree whose closed body
       is not proved non-negative under its domain gets the body
       [if c >= 0 then c else 0], its exact value
       ([QFL.Problem.truncate_closed_bodies]).  Without it the inlined body
       [c] is read untruncated: a lower bound asked [c >= 0] at every state
       ([x] for [Post x = x], false at [x < 0]), and a query at an argument
       where a callee's body is negative read the callee below its value
       ([F (-1)] as [-1 + 1] for [F x = G x + 1], [G x = x], whose value is
       [1]); both cost the refutation of a false upper bound.  Not under the
       geometric acceleration, which reads the bodies' original shape, nor
       with integrals, whose bodies are rewritten below. *)
    let qfl =
      if config.qfl.enable_geometric_pla || mentions_unif qfl then qfl
      else
        let is_nonnegative (pred : QFL.Pred.t) c =
          let phi =
            Formula.mk_imply
              (Formula.and_of pred.arg_constrs)
              (Formula.geq c (T_real.rzero ()))
          in
          (not (Z3Smt.Z3interface.may_not_return phi))
          &&
          try
            match
              Z3Smt.Z3interface.check_valid ~fresh_solver:true
                ~timeout:(Some 5000) ~id:None (LogicOld.get_fenv ()) phi
            with
            | `Valid -> true
            | _ -> false
          with exn_ when not (Timer.is_async exn_) -> false
        in
        let qfl', truncated =
          QFL.Problem.truncate_closed_bodies ~is_nonnegative qfl
        in
        if not (List.is_empty truncated) then (
          Common.PhaseTime.event "qfl-truncate-closed-body";
          Debug.print ~id:None
          @@ lazy
               (sprintf "truncated at 0 (closed bodies not shown non-negative): %s"
                  (String.concat ~sep:", "
                  @@ List.map truncated ~f:Ident.name_of_tvar)));
        qfl'
    in
    let qfl_before_unfold = qfl in
    let has_unif = mentions_unif qfl in
    (* the geometric acceleration, when configured, except on a problem whose
       infima [open_infs] opened: that problem is read by the ranking rule
       with every obligation stated for every value of the opened variables,
       and the acceleration's exact operator was not shown to keep that
       reading *)
    let geometric =
      config.qfl.enable_geometric_pla && Set.is_empty !(opened_inf_vars_ref ())
    in
    let templates =
      (* counted, so that a run's phase account says whether the configured
         shapes were read (a problem with integrals has its shapes forced) *)
      if not has_unif then Common.PhaseTime.event "qfl-template-bound-check";
      let templates = templates_for ~has_unif in
      match shape with
      | Some (prefp, postfp) when not has_unif ->
          { templates with prefp; postfp }
      | _ -> templates
    in
    if has_unif && config.qfl.enable_geometric_pla then
      Common.Refusal.refuse
        "the geometric PLA acceleration does not read integrals (unif); run \
         without enable_geometric_pla";
    let accel_problem = QFL.Accel.accelerate_applicable qfl_before_unfold in
    let fsub, qfl =
      QFL.Problem.unfold ~keep:carries_opened_choice qfl_before_unfold
    in
    (* the functions the query applies outside its head: they are inlined
       only by [unfold]'s rule and their non-negativity stays asked at every
       state ([call_site] below) *)
    let applied_off_head =
      Set.Poly.union_list
        ([
           Term.fvs_of query.bound;
           Formula.fvs_of query.econstr;
           Option.value_map query.left ~default:Set.Poly.empty ~f:Formula.fvs_of;
         ]
        @ List.map query.args ~f:Term.fvs_of)
    in
    (* upper bounds only: a chain of non-recursive functions reached only from
       the query's head is inlined whole, so its non-negativity is asked at
       the query's instances ([call_site] below); a lower bound keeps
       [unfold]'s inlining, whose obligations it asks at every state *)
    let fsub, qfl =
      match query.kind with
      | UB when not config.qfl.enable_geometric_pla ->
          let fsub', qfl' =
            QFL.Problem.inline_query_reached ~keep:carries_opened_choice
              ~other:applied_off_head (fsub, qfl)
          in
          if List.length qfl'.preds < List.length qfl.preds then
            Debug.print ~id:None
            @@ lazy
                 (sprintf "inlined as reached only from the query: %s"
                    (String.concat ~sep:", "
                    @@ List.filter_map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
                           if Map.Poly.mem fsub' pred.name then
                             Some (Ident.name_of_tvar pred.name)
                           else None)));
          (fsub', qfl')
      | UB | LB -> (fsub, qfl)
    in
    let fsub, qfl =
      if not has_unif then (fsub, qfl)
      else
        let unknowns = Set.Poly.of_list @@ QFL.Pred.pvars_of_list qfl.preds in
        let rewrite = QFL.Unif.rewrite_min_max ~unknowns in
        ( Map.Poly.map fsub ~f:(fun (args, body) -> (args, rewrite body)),
          {
            qfl with
            preds =
              List.map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
                  { pred with body = rewrite pred.body });
          } )
    in
    refuse_unsound_query_shape ~fsub
      ~recursive:(Set.Poly.of_list @@ QFL.Pred.pvars_of_list qfl.preds)
      ~preds:qfl.preds query;
    Debug.print ~id:None
    @@ lazy (sprintf "inlined: %s\n" @@ QFL.Problem.str_of ~fsub:(Some fsub) qfl);
    (* [gen ~split templates]: the constraint problem for the given template
       shapes, with ([~split:true]) or without the mode-guard split
       ([with_mode_guard_annots]); what does not depend on the shapes (the
       acceleration, the reachable-state invariant, the mode-guard
       annotations) is computed once, before the first call.  [split_fired]:
       whether the split changed some template (only on the lower-bound path
       without the geometric acceleration), i.e. whether [~split:false] asks
       a different problem *)
    (* [reachable_state_invariant ()]: [QflReachInv.compute] of this query on
       the inlined system, [Some inv] with [inv name args] the hypotheses on
       a state of [name] when its closure under the equations and its
       containing the query's points were proved valid.  A certificate whose
       obligations are asked only under these hypotheses bounds the least
       solution on that family alone (its restriction to a closed family is
       the least solution of the restricted equations), which contains every
       state the query reads *)
    let reachable_state_invariant () =
      let is_valid phi =
        try
          Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
            (LogicOld.get_fenv ()) phi
        with exn_ when not (Timer.is_async exn_) -> false
      in
      let head =
        Term.subst_funcs fsub
        @@ Term.mk_fvar_app query.name
             (List.map query.args ~f:(Fn.const T_real.SReal))
             T_real.SReal query.args
      in
      let run label compute =
        match
          compute ~is_valid ~preds:qfl.preds ~query_params:query.params
            ~query_left:query.left head
        with
        | Some (inv, descr) ->
            Debug.print ~id:None
            @@ lazy (sprintf "reachable-state invariant%s: %s" label descr);
            Some inv
        | None ->
            Debug.print ~id:None
            @@ lazy (sprintf "reachable-state invariant%s: none proved" label);
            None
      in
      let boxes () = run "" (QflReachInv.compute ~integer_states:true) in
      let polys () =
        run " (polyhedra)" (fun ~is_valid ~preds ~query_params ~query_left h ->
            try
              QflReachPoly.compute ~is_valid ~preds ~query_params ~query_left h
            with exn_ when not (Timer.is_async exn_) -> None)
      in
      (* each proved family is closed and contains the query's points on its
         own, so their conjunction is too *)
      match
        match config.qfl.bound_inv_domain with
        | Boxes -> Option.to_list (boxes ())
        | Polyhedra -> Option.to_list (polys ())
        | Boxes_and_polyhedra -> List.filter_opt [ boxes (); polys () ]
      with
      | [] -> None
      | [ guard ] -> Some guard
      | guards ->
          Some
            (fun name args ->
              List.concat_map guards ~f:(fun guard -> guard name args))
    in
    (* [on_invariant]: the certificate's obligations were restricted to the
       reachable-state invariant of this query, so the certificate bounds the
       solution only there and is not offered to a later query's cache *)
    let on_invariant = ref false in
    let gen, split_fired, gen_max_cert =
      let query_fml =
        if finite then Formula.mk_true ()
        else
          Formula.subst_funcs fsub @@ QFL.Problem.formula_of_query (Check query)
      in
      match query.kind with
      | LB -> (
          match
            if geometric then
              QFL.Accel.accelerated_problem_to_qfl_if_exact accel_problem
            else None
          with
          | Some accel_qfl ->
              let preds_for_fsub_domain = accel_qfl.preds in
              let fsub, qfl =
                QFL.Problem.unfold ~keep:carries_opened_choice accel_qfl
              in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "geometric PLA lower-bound acceleration used\n\
                       exact accelerated problem:\n\
                       %s\n"
                      (QFL.Problem.str_of ~fsub:(Some fsub) qfl));
              let query_fml =
                Formula.subst_funcs fsub
                @@ QFL.Problem.formula_of_query (Check query)
              in
              ( (fun ~split:_ templates ->
                  cgen_pqes_lb ~templates qfl ~preds_for_fsub_domain query_fml
                    fsub pareto_cache),
                false,
                None )
          | None ->
              Debug.print ~id:None
              @@ lazy
                   (if geometric then
                      "geometric PLA lower-bound acceleration fallback: exact \
                       accelerated QFL body not available"
                    else "geometric PLA lower-bound acceleration disabled");
              (* the invariant is computed at most once, whether the first
                 attempt or [lb_ladder_retry]'s retry asks for it *)
              let inv = lazy (reachable_state_invariant ()) in
              let base_guard = state_guard in
              let on_inv inv name args = base_guard name args @ inv name args in
              let state_guard, max_cert =
                if geometric then (base_guard, false)
                else if config.qfl.lb_max_on_invariant then (
                  match Lazy.force inv with
                  | Some inv -> (on_inv inv, true)
                  | None -> (base_guard, true))
                else if config.qfl.lb_on_invariant then (
                  (* the certificate then bounds the solution on the
                     invariant of this query only: kept out of the cache *)
                  match Lazy.force inv with
                  | Some inv ->
                      ActCensus.note "qfl.lb_on_invariant";
                      on_invariant := true;
                      (on_inv inv, false)
                  | None -> (base_guard, false))
                else (base_guard, false)
              in
              let gen ~state_guard ~max_cert templates preds =
                cgen_pqes_lb ~templates { qfl with preds } ~state_guard
                  ~max_cert
                  ?accel_problem:
                    (if geometric then Some accel_problem
                     else None)
                  ~preds_for_fsub_domain:qfl_before_unfold.preds query_fml
                  fsub pareto_cache
              in
              let split_preds =
                with_mode_guard_annots qfl.preds
                  (qfl.preds @ qfl_before_unfold.preds)
              in
              let split_fired =
                not
                @@ List.for_all2_exn qfl.preds split_preds
                     ~f:(fun (p : QFL.Pred.t) (q : QFL.Pred.t) ->
                       List.length p.annots = List.length q.annots)
              in
              (* [lb_ladder_retry]'s generator: the [lb_max_on_invariant]
                 certificate shape, its obligations on the invariant when one
                 is proved, exactly as that option builds them; [None] under
                 the geometric acceleration, which reads neither *)
              let gen_max_cert =
                if geometric then None
                else
                  Some
                    (fun templates ->
                      let state_guard =
                        match Lazy.force inv with
                        | Some inv -> on_inv inv
                        | None -> base_guard
                      in
                      gen ~state_guard ~max_cert:true templates split_preds)
              in
              ( (fun ~split templates ->
                  gen ~state_guard ~max_cert templates
                    (if split then split_preds else qfl.preds)),
                split_fired,
                gen_max_cert ))
      | UB ->
          let state_guard =
            if
              (not config.qfl.ub_on_invariant)
              || config.qfl.enable_geometric_pla
            then state_guard
            else
              match reachable_state_invariant () with
              | Some inv ->
                  on_invariant := true;
                  fun name args -> state_guard name args @ inv name args
              | None -> state_guard
          in
          (* [call_site]: the inlined functions whose non-negativity is asked
             at the query's instances only, not at every state.  Park
             induction needs [P >= 0] and [P >= Phi(P)] of the recursive
             templates alone; an inlined function matters to it only where a
             recursive body applies it, and there its body must be
             non-negative wherever the template's obligations range (its
             value is the body truncated at 0, which the inlined body
             under-reads where it is negative).  A function reached only
             from the query's head -- directly or through other such
             functions' bodies, a chain [inline_query_reached] above inlined
             whole -- is evaluated only at the query's
             instances, so its body's non-negativity there (under the
             query's antecedent, [QFL.Problem.call_site_nonnegative_formulas])
             makes the inlined query read the truncated value exactly.  Kept
             at every state: a function applied by a recursive (or kept)
             equation, by the query's bound, arguments, antecedent or
             existential constraint, or by the body of a function kept at
             every state.  Not under the geometric PLA, whose accelerated
             obligations read [fsub] at every state on their own, and not
             when the head applies one where its arguments cannot be read
             off (inside an integral): there everything stays at every
             state.  With every obligation an instance of the every-state
             one, this only weakens the constraints.  A finiteness query
             needs neither: truncation does not change finiteness. *)
          let call_site, query_fml =
            if config.qfl.enable_geometric_pla then (Set.Poly.empty, query_fml)
            else
              let defs = qfl_before_unfold.preds in
              let inlined = Set.Poly.of_list @@ Map.Poly.keys fsub in
              let applied_in (pred : QFL.Pred.t) =
                Set.inter (QFL.Pred.fvs_of pred) inlined
              in
              let rec close every =
                let every' =
                  Set.Poly.union_list
                  @@ every
                     :: List.filter_map defs ~f:(fun (pred : QFL.Pred.t) ->
                            if Set.mem every pred.name then Some (applied_in pred)
                            else None)
                in
                if Set.length every' = Set.length every then every
                else close every'
              in
              let every =
                close @@ Set.Poly.union_list
                @@ Set.inter inlined applied_off_head
                   :: List.filter_map defs ~f:(fun (pred : QFL.Pred.t) ->
                          if Set.mem inlined pred.name then None
                          else Some (applied_in pred))
              in
              let call_site = Set.diff inlined every in
              let head =
                Term.mk_fvar_app query.name
                  (List.map query.args ~f:(Fn.const T_real.SReal))
                  T_real.SReal query.args
              in
              match
                QFL.Problem.call_site_nonnegative_formulas ~defs ~fsub
                  ~call_site head
              with
              | None -> (Set.Poly.empty, query_fml)
              | Some _ when finite -> (call_site, query_fml)
              | Some side_conditions ->
                  ( call_site,
                    Formula.subst_funcs fsub
                    @@ QFL.Problem.formula_of_check ~side_conditions query )
          in
          if not (Set.is_empty call_site) then
            Debug.print ~id:None
            @@ lazy
                 (sprintf "non-negativity at the query's instances only: %s"
                    (String.concat ~sep:", "
                    @@ List.map (Set.to_list call_site) ~f:Ident.name_of_tvar));
          ( (fun ~split:_ templates ->
              cgen_pqes_ub ~templates qfl ~state_guard ~call_site accel_problem
                query_fml fsub pareto_cache),
            false,
            None )
    in
    let ((ua_preds, prefp, rank, postfp), pqes), backup =
      gen ~split:true templates
    in
    (* the pre-fixpoint template's value at the query's arguments, a term
       over the template's coefficients ([least_query_value]); [None] when
       it is not asked, or the query's head has no template term this reads
       (then the probe asks for any certificate, as without the flag) *)
    let objective =
      match (query.kind, backup) with
      | UB, None when !(least_query_value_ref ()) -> (
          let fp_map = Map.Poly.of_alist_exn prefp in
          let def =
            match List.Assoc.find prefp ~equal:Stdlib.( = ) query.name with
            | Some def -> Some def
            | None ->
                Option.map (Map.Poly.find fsub query.name)
                  ~f:(fun (args, body) -> (args, Term.subst_funcs fp_map body))
          in
          match def with
          | None -> None
          | Some (senv, body) -> (
              match List.zip senv query.args with
              | Ok pairs ->
                  Some
                    (Evaluator.simplify_term
                       (Term.subst
                          (Map.Poly.of_alist_exn
                             (List.map pairs ~f:(fun ((x, _), t) -> (x, t))))
                          body))
              | Unequal_lengths -> None))
      | _ -> None
    in
    (* [lb_rank_deg2_fallback]: whether a failure of this check is retried
       with a quadratic ranking.  The detector reads the problem the
       constraints are generated from (relaxed, non-recursive functions
       inlined); it selects templates only.  The retry generates the same
       obligations with a ranking template of degree 2, so a certificate it
       finds proves the bound exactly as one from the first attempt would;
       the retry runs only after the first attempt ended without one, so it
       can turn an [unknown] into [valid] or into a time-out, never change a
       [valid] *)
    let rank_deg2_retry =
      config.qfl.lb_rank_deg2_fallback
      && (match query.kind with LB -> true | UB -> false)
      && Option.is_none backup
      && (not geometric)
      && templates.rank.term_degree < 2
      &&
      (* counted: a lower-bound check the detector is asked about *)
      (Common.PhaseTime.event "qfl-lb-rank-deg2-asked";
      match QFL.AccumulatorLoop.detect qfl query with
      | Some a ->
          (* counted, so that a run's phase account shows where the retry is
             armed (an instrument; it changes nothing) *)
          Common.PhaseTime.event "qfl-lb-rank-deg2-armed";
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "a loop of constant translations accumulating %s: a \
                   quadratic ranking is tried if this check fails"
                  (Ident.name_of_tvar a));
          true
      | None -> false)
    in
    (* [lb_ladder_retry]: the generator of the retry when it is armed for
       this check -- a lower bound stated by the input (not the negation of
       an upper bound, which [negation_prover] asks to refute it), with no
       backup problem, outside the geometric acceleration, under a
       configuration that does not already ask the retry's question.
       [ladder_used]: the retry ran, so a certificate found now is the
       [max(0, L)] shape, which bounds the solution only on the invariant of
       its query.

       Why not on a negation.  The retry's system multiplies each leaf's
       scale (an unknown) by the template's coefficients (unknowns), so it
       is nonlinear in the unknowns, and the PQE solver's call on it carries
       no limit: on a negated upper bound of a [max]-branching loop the call
       did not return within 120 s where the first attempt had already shown
       (complete at degree 1) that no affine certificate exists.  A negation
       is proved only when the upper bound is false, so on every true upper
       bound the retry there can only cost time; and the copy that proves
       nothing is waited for by the race when the bound's own attempt
       answers [unknown], so the query's [unknown] became the run's time
       out.  Without the retry the negated check is the one the
       configuration asks without [lb_ladder_retry], so an upper-bound query
       runs exactly as without the option *)
    let ladder_used = ref false in
    let ladder_gen =
      if
        config.qfl.lb_ladder_retry
        && (match query.kind with LB -> true | UB -> false)
        && (not !(on_negation_ref ()))
        && Option.is_none backup && (not geometric)
        && not
             (config.qfl.lb_max_on_invariant
             && Option.equal Int.equal templates.underapprox.term_degree
                  (Some 0))
      then gen_max_cert
      else None
    in
    let timeout =
      (* a backup problem is built only by the Pareto cache *)
      match (backup, config.qfl.pareto_cache) with
      | Some _, Cache_after { timeout; _ } -> timeout
      | _ -> None
    in
    Debug.print ~id:None
    @@ lazy
         (sprintf "[7. Generated PQE constraints]\n******* Generated PQEs:\n%s"
         @@ PCSP.Problem.str_of pqes);
    let open Or_error.Monad_infix in
    pcsp_solver ~primal:true >>= fun (module PCSPSolver) ->
    pcsp_solver ~primal:false >>= fun (module PCSPSolverPC) ->
    (* the primal solver's answer, with what a native PQE call learned
       besides it printed to the trace: the answer is [PCSPSolver.solve]'s
       own ([solve_with_pqe_evidence]'s contract), and the evidence is only
       read here *)
    let solve_primal ~what ?objective pqes =
      PCSPSolver.solve_with_pqe_evidence ?objective ~timeout pqes
      >>| fun (sol, n, ev) ->
      Option.iter ev ~f:(fun (ev : PolyQEnt.Solver.evidence) ->
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "[7a. PQE evidence] %s: %s; refuted (complete): %b; failed checks with a point: %d%s; without one: %d; %s"
                  what
                  (PCSP.Problem.str_of_solution sol)
                  ev.refuted (List.length ev.points)
                  (String.concat
                     (List.map ev.points ~f:(fun (p : PolyQEnt.Solver.cex_point) ->
                          sprintf "\n  at %s (%s)"
                            (LogicOld.str_of_model p.point)
                            p.where)))
                  ev.undecided ev.account));
      (sol, n)
    in
    ( (match backup with
      | None -> solve_primal ~what:"templates" ?objective pqes
      | Some _ -> PCSPSolverPC.solve ?objective:None ~timeout pqes)
    >>= (fun ((res, _) as first) ->
          match (res, backup) with
          | (PCSP.Problem.Unsat _ | Unknown), None when split_fired ->
              (* The split is not a refinement of the unsplit templates: an
                 annotation's branch is one affine piece ([Templ.gen_quant_template]
                 without [annot_branches_follow_ite]), so a guard atom that
                 covers both a loop branch and an exit branch of the body
                 (e.g. [x <= 1] where the loop runs while [x = y /\ x <= 1 /\ y
                 <= 1]) merges pieces the body kept apart, and a certificate
                 of the unsplit shape may have none of the split shape.  The
                 retry asks the same obligations of the unsplit templates, so
                 a certificate it finds proves the bound exactly as one of the
                 first attempt would; it runs only after the first attempt
                 ended with no certificate ([Unsat] or [Unknown], not a time
                 out), so it can turn an [unknown] into [valid] or into a time
                 out, and never changes a [valid] *)
              let (shapes, pqes), _ = gen ~split:false templates in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "[7. Generated PQE constraints] (templates without the \
                       mode-guard split)\n\
                       %s"
                   @@ PCSP.Problem.str_of pqes);
              solve_primal ~what:"templates without the mode-guard split" pqes
              >>| fun second -> (second, shapes)
          | _ -> Ok (first, (ua_preds, prefp, rank, postfp)))
    >>= (fun (((res, _) as prev), prev_shapes) ->
          match res with
          | (PCSP.Problem.Unsat _ | Unknown) when rank_deg2_retry ->
              (* the affine ranking failed on the shape where none exists:
                 the same question with a quadratic ranking, by the solver
                 configured for it *)
              Common.PhaseTime.event "qfl-lb-rank-deg2-retry";
              let templates =
                { templates with rank = { templates.rank with term_degree = 2 } }
              in
              let (shapes, pqes), _ = gen ~split:true templates in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "[7. Generated PQE constraints] (quadratic ranking)\n\
                       %s"
                   @@ PCSP.Problem.str_of pqes);
              pcsp_solver_of_file config.qfl.lb_rank_deg2_solver
              >>= fun (module S) ->
              S.solve pqes >>| fun second -> (second, shapes)
          | _ -> Ok (prev, prev_shapes))
    >>= (fun (((res, _) as prev), prev_shapes) ->
          match (res, ladder_gen) with
          | (PCSP.Problem.Unsat _ | Unknown), Some gen_max_cert ->
              (* [lb_ladder_retry]: every attempt above ended with no
                 certificate; the same obligations with leaves scaled by a
                 constant in the under-approximation and the [max(0, L)]
                 certificate shape, by the same solver.  Its certificate,
                 like that option's, bounds the solution only on the query's
                 invariant, so it is kept out of the cache *)
              Common.PhaseTime.event "qfl-lb-ladder-retry";
              ActCensus.note "qfl.lb_ladder_retry";
              ladder_used := true;
              (* in a portfolio's stage, the next stage starts now, beside
                 the retry, rather than after it.  The retry can only find a
                 certificate of a true bound, its system is nonlinear in the
                 unknowns and its solver call carries no limit, so on a false
                 lower bound it is a long shot that ran to the run's limit;
                 meanwhile the copies proving the bound kept running, so the
                 refutation race never let the next stage start, and an
                 [invalid] the next stage gives in a few seconds was lost (a
                 false lower bound answered in 2-5 s with the retry off and
                 within 120 s in 1 run of 3 with it on).  Contract: this
                 changes only when the next stage starts, never what this
                 check returns or prints; every answer the portfolio prints
                 is still one a stage printed for the question.  A no-op
                 outside a portfolio's copy, in its last stage and once
                 released; the release channel is inherited by a raced copy,
                 so the call acts from the copy this check runs in *)
              if Common.SequentialPortfolio.release_pending () then (
                ActCensus.note "qfl.lb_ladder_retry_release";
                Common.SequentialPortfolio.release_next ());
              let templates =
                {
                  templates with
                  underapprox =
                    { templates.underapprox with term_degree = Some 0 };
                }
              in
              let (shapes, pqes), _ = gen_max_cert templates in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "[7. Generated PQE constraints] (ladder: \
                       under-approximation of term degree 0, max(0, L) \
                       certificate)\n\
                       %s"
                   @@ PCSP.Problem.str_of pqes);
              solve_primal ~what:"ladder templates" pqes >>| fun second ->
              (second, shapes)
          | _ -> Ok (prev, prev_shapes))
    >>= fun (result, (ua_preds, prefp, rank, postfp)) ->
      match result with
      | PCSP.Problem.Sat model, info ->
          Debug.print ~id:None @@ lazy "[8. Solver result]\nresult: valid";
          let tsub =
            Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
          in
          let prefp =
            List.map prefp ~f:(fun (name, (args, quant_pred)) ->
                ( name,
                  (args, Evaluator.simplify_term @@ Term.subst tsub quant_pred)
                ))
          in
          let rank =
            List.map rank ~f:(fun (name, (args, quant_pred)) ->
                ( name,
                  (args, Evaluator.simplify_term @@ Term.subst tsub quant_pred)
                ))
          in
          let postfp =
            List.map postfp ~f:(fun (name, (args, quant_pred)) ->
                ( name,
                  (args, Evaluator.simplify_term @@ Term.subst tsub quant_pred)
                ))
          in
          (match ua_preds with
          | None -> ()
          | Some ua_preds ->
              let ua_preds =
                List.map ua_preds ~f:(fun pred ->
                    { pred with body = Term.subst tsub pred.body })
              in
              Debug.print ~id:None
              @@ lazy
                   (sprintf "\nunderapproximated:\n%s"
                   @@ QFL.Pred.str_of_list ua_preds));
          if not @@ List.is_empty prefp then (
            Debug.print @@ lazy "\nsynthesized prefixpoint:";
            print_templ prefp);
          if not @@ List.is_empty rank then (
            Debug.print @@ lazy "\nsynthesized ranking supermartingales:";
            print_templ rank);
          if not @@ List.is_empty postfp then (
            Debug.print @@ lazy "\nsynthesized postfixpoint:";
            print_templ postfp);
          Ok
            ( Verdict.Valid,
              Some (match query.kind with LB -> postfp | UB -> prefp),
              info )
      | Unsat _, info ->
          Debug.print ~id:None
          @@ lazy
               "[8. Solver result]\nresult: unknown\nreason: unsat/no witness";
          Debug.print @@ lazy "the templates used may not be expressive enough";
          Ok (Unknown, None, info)
      | Unknown, info ->
          Debug.print ~id:None @@ lazy "[8. Solver result]\nresult: unknown";
          Debug.print
          @@ lazy
               "the backend PQE solver failed or the templates used may not be \
                expressive enough";
          Ok (Unknown, None, info)
      | OutSpace _, _ -> failwith "out of space" (* TODO *)
      | Timeout, info ->
          Debug.print ~id:None @@ lazy "[8. Solver result]\nresult: timeout";
          Ok (Timeout, None, info) )
    >>= function
    | (Verdict.Valid as sol), Some fp, info ->
        let time = Timer.stop () in
        Debug.print @@ lazy "=========================";
        let fp =
          fp
          @ List.map (Map.Poly.to_alist fsub)
              ~f:(fun (name, (args, quant_pred)) ->
                ( name,
                  (args, Term.subst_funcs (Map.Poly.of_alist_exn fp) quant_pred)
                ))
        in
        print_query_verdict ~print_sol ~top_level:(i >= 0)
          ~weakened:(weakened_by_earlier sols) ~info:(Some info)
          ~witness:(Some (str_of_templ fp))
          sol
          (match backup with
          | Some _ -> sprintf "%fs (cache)" time
          | None -> sprintf "%fs" time);
        Or_error.return
          ( sols @ [ sol ],
            pareto_cache
            @ [
                (match backup with
                | None
                  when (not config.qfl.lb_max_on_invariant)
                       && (not !on_invariant) && not !ladder_used ->
                    Some fp
                | None
                  when i < 0
                       && (match query.kind with UB -> true | LB -> false) ->
                    (* a probe of [check_dist_bounds] ([i < 0]) passes an
                       empty cache and discards the returned one: it reads
                       this entry only to evaluate the pre-fixpoint at the
                       query's own arguments.  The reachable-state invariant
                       contains the query's application points and is closed
                       under the equations, so a pre-fixpoint on it bounds the
                       least solution there from above (Park induction on the
                       restricted equations); withholding it made every probe
                       whose check had used the invariant unsettled, and the
                       distribution query [unknown] after its probes had
                       answered [valid] *)
                    Some fp
                | _ ->
                    (* a [lb_max_on_invariant] certificate, or an upper
                       bound's pre-fixpoint asked on the reachable-state
                       invariant, bounds the solution only on the invariant
                       of its query *)
                    None);
              ] )
    | sol0, _, _ -> (
        match backup with
        | None ->
            let time = Timer.stop () in
            Debug.print
            @@ lazy
                 (sprintf "Problem %d was not settled by the backend" (i + 1));
            print_query_verdict ~print_sol ~top_level:(i >= 0)
              ~weakened:(weakened_by_earlier sols) sol0 (sprintf "%fs" time);
            Or_error.return (sols @ [ sol0 ], pareto_cache @ [ None ])
        | Some ((ua_preds, prefp, rank, postfp), pqes) -> (
            Debug.print @@ lazy "\npareto cache did not help, try backup";
            Debug.print ~id:None
            @@ lazy
                 (sprintf "******* Generated PQEs:\n%s"
                 @@ PCSP.Problem.str_of pqes);
            let open Or_error.Monad_infix in
            pcsp_solver ~primal:true >>= fun (module PCSPSolver) ->
            ( PCSPSolver.solve pqes >>= function
              | PCSP.Problem.Sat model, info ->
                  let tsub =
                    Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty
                      model
                  in
                  let prefp =
                    List.map prefp ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Evaluator.simplify_term
                            @@ Term.subst tsub quant_pred ) ))
                  in
                  let rank =
                    List.map rank ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Evaluator.simplify_term
                            @@ Term.subst tsub quant_pred ) ))
                  in
                  let postfp =
                    List.map postfp ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Evaluator.simplify_term
                            @@ Term.subst tsub quant_pred ) ))
                  in
                  (match ua_preds with
                  | None -> ()
                  | Some ua_preds ->
                      let ua_preds =
                        List.map ua_preds ~f:(fun (pred : QFL.Pred.t) ->
                            { pred with body = Term.subst tsub pred.body })
                      in
                      Debug.print ~id:None
                      @@ lazy
                           (sprintf "\nunderapproximated:\n%s"
                           @@ QFL.Pred.str_of_list ua_preds));
                  if not @@ List.is_empty prefp then (
                    Debug.print @@ lazy "\nsynthesized prefixpoint:";
                    print_templ prefp);
                  if not @@ List.is_empty rank then (
                    Debug.print
                    @@ lazy "\nsynthesized ranking supermartingales:";
                    print_templ rank);
                  if not @@ List.is_empty postfp then (
                    Debug.print @@ lazy "\nsynthesized postfixpoint:";
                    print_templ postfp);
                  Ok
                    ( Verdict.Valid,
                      Some (match query.kind with LB -> postfp | UB -> prefp),
                      info )
              | Unsat _, info ->
                  Debug.print
                  @@ lazy "the templates used may not be expressive enough";
                  Ok (Unknown, None, info)
              | Unknown, info ->
                  Debug.print
                  @@ lazy
                       "the backend PQE solver failed or the templates used \
                        may not be expressive enough";
                  Ok (Unknown, None, info)
              | OutSpace _, _ -> failwith "out of space" (* TODO *)
              | Timeout, info -> Ok (Timeout, None, info) )
            >>= function
            | (Verdict.Valid as sol), Some fp, info ->
                let time = Timer.stop () in
                Debug.print @@ lazy "=========================";
                let fp =
                  fp
                  @ List.map (Map.Poly.to_alist fsub)
                      ~f:(fun (name, (args, quant_pred)) ->
                        ( name,
                          ( args,
                            Term.subst_funcs (Map.Poly.of_alist_exn fp)
                              quant_pred ) ))
                in
                print_query_verdict ~print_sol ~top_level:(i >= 0)
                  ~weakened:(weakened_by_earlier sols) ~info:(Some info)
                  ~witness:(Some (str_of_templ fp))
                  sol (sprintf "%fs" time);
                Or_error.return (sols @ [ sol ], pareto_cache @ [ Some fp ])
            | sol0, _, _ ->
                let time = Timer.stop () in
                Debug.print
                @@ lazy
                     (sprintf
                        "Problem %d was not settled by the backend, and the \
                         backup did not settle it either"
                        (i + 1));
                print_query_verdict ~print_sol ~top_level:(i >= 0)
                  ~weakened:(weakened_by_earlier sols) sol0 (sprintf "%fs" time);
                Or_error.return (sols @ [ sol0 ], pareto_cache @ [ None ])))

  (* Raised when the backend settles neither the bound asked for nor, at the
     one site that offers alternatives, any of them.  It is a named exception
     rather than [failwith] for two reasons: the search below uses it as control
     flow -- "that bound did not work, try the next" -- and a catch-all there
     would also swallow the timer's asynchronous [Timeout], continuing the
     search as if the budget had not run out; and what escapes the search is an
     ordinary "no answer", which the caller turns into an [unknown] verdict
     instead of a backtrace. *)
  exception Dist_check_unsettled

  (* the backend settled none of the bounds the search offered it: an answer
     about the problem's difficulty, not a failure of the tool, so it is
     reported as one and the caller's fold carries on with the file's remaining
     queries *)
  let report_unsettled_dist_check ~print_sol ub_time opt_time =
    print_query_verdict ~print_sol ~top_level:true ~weakened:false
      Verdict.Unknown
      (sprintf "%fs (UB checker), %fs (OMT solver)" ub_time opt_time);
    Or_error.return ([], [])

  (* [refuse_nonconvex_dist_region q] refuses, through [Common.Refusal], a
     distribution query whose region [{p >= 0 | q.bound}] is not seen to be
     convex, and returns [()] otherwise.

     The checker below proves [for all schedulers, phi(P)] by a polytope
     [{p >= 0 | w_j . p <= u_j for every j}] that contains every reachable
     vector [P] (each [(w_j, u_j)] a proved bound [w_j . P <= u_j]) and whose
     vertices all satisfy [phi].  A bounded polytope is the convex hull of its
     vertices, so the polytope lies in [phi]'s region when that region is
     convex; for a region that is not, all vertices inside says nothing about
     the points between them ([p1 * p2 <= 1/8] holds at [(1, 0)] and [(0,
     1)] and fails at their midpoint).  So convexity is a premise
     of every [valid] the checker prints, and it is decided here from
     [phi]'s shape alone, exactly, without a solver call:

     - [phi] is a conjunction of atoms; a disjunction, a negation or a
       quantifier is not read (an intersection of convex sets is convex, a
       union need not be);
     - each atom compares two polynomials in the parameters with constant
       rational coefficients: [l <= r] and [l < r] need [l - r] convex,
       [l >= r] and [l > r] need [r - l] convex (a sublevel set, strict or
       not, of a convex function is convex), [l = r] needs [l - r] affine;
     - a polynomial is convex on the non-negative orthant (where the vertices,
       and so their hull, lie) when it is an affine part, plus a quadratic
       form whose symmetric matrix is positive semidefinite (convex on all of
       R^n), plus monomials [c * x^k] of a single parameter with [k >= 3] and
       [c >= 0] ([x^k] is convex for [x >= 0]).  Every quadratic part is
       decided exactly, by symmetric elimination over the rationals.

     Everything else is refused, convex or not: the test is sufficient, not
     necessary ([sqrt]-free, polynomial shapes only). *)
  (* [dist_region_reader q]: the pair [(why_not, parts)] of the shape test
     described above.  [why_not phi] is [None] when the conjunct [phi] of
     [q.bound] is seen to be convex, and the reason otherwise; for such a
     [phi], [parts phi] is its region as the intersection of the regions [m <=
     0] ([m < 0] when the flag is [true]) of the polynomials [m] it lists,
     each convex on the non-negative orthant.  A polynomial maps a monomial,
     the sorted list of the indices into [q.params] of its parameters (with
     repetition), to its non-zero rational coefficient. *)
  let dist_region_reader (q : QFL.Problem.dist_check) =
    let params = List.map q.params ~f:fst in
    let index x = List.findi params ~f:(fun _ y -> Ident.tvar_equal x y) in
    let mentions t =
      Set.exists (Term.tvs_of t) ~f:(fun x -> Option.is_some (index x))
    in
    let constant t =
      if mentions t then None
      else
        try
          match Evaluator.eval_term t with
          | Value.Real r -> Some r
          | Value.Int i -> Some (Q.of_bigint i)
          | _ -> None
        with exn_ when not (Common.Timer.is_async exn_) -> None
    in
    (* a polynomial: monomial (the sorted list of the indices of its
       parameters, with repetition) to its non-zero coefficient *)
    let norm m = Map.Poly.filter m ~f:(fun c -> not (Q.equal c Q.zero)) in
    let add m1 m2 =
      norm
      @@ Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
           | `Both (c, d) -> Some Q.(c + d)
           | `Left c | `Right c -> Some c)
    in
    let scale c m = norm (Map.Poly.map m ~f:(fun d -> Q.(c * d))) in
    let mul m1 m2 =
      Map.Poly.fold m1 ~init:Map.Poly.empty ~f:(fun ~key:k1 ~data:c1 acc ->
          Map.Poly.fold m2 ~init:acc ~f:(fun ~key:k2 ~data:c2 acc ->
              add acc
                (Map.Poly.singleton
                   (List.sort (k1 @ k2) ~compare:Int.compare)
                   Q.(c1 * c2))))
    in
    let rec poly t =
      match constant t with
      | Some c -> Some (norm (Map.Poly.singleton [] c))
      | None -> (
          match t with
          | Term.Var (x, _, _) ->
              Option.map (index x) ~f:(fun (i, _) ->
                  Map.Poly.singleton [ i ] Q.one)
          | FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ t1; t2 ], _) ->
              Option.map2 (poly t1) (poly t2) ~f:add
          | FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ t1; t2 ], _) ->
              Option.map2 (poly t1) (poly t2) ~f:(fun m1 m2 ->
                  add m1 (scale Q.minus_one m2))
          | FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ t1 ], _) ->
              Option.map (poly t1) ~f:(scale Q.minus_one)
          | FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ t1; t2 ], _) ->
              Option.map2 (poly t1) (poly t2) ~f:mul
          | FunApp ((T_real.RDiv | T_num.NDiv _), [ t1; t2 ], _) -> (
              match constant t2 with
              | Some c when not (Q.equal c Q.zero) ->
                  Option.map (poly t1) ~f:(scale Q.(one / c))
              | _ -> None)
          | FunApp ((T_real.RPower | T_int.Power | T_num.NPower _), [ t1; t2 ], _)
            -> (
              match constant t2 with
              | Some k
                when Q.(geq k zero)
                     && Z.equal (Q.den k) Z.one
                     && Z.leq (Q.num k) (Z.of_int 64) ->
                  Option.map (poly t1) ~f:(fun m ->
                      Fn.apply_n_times ~n:(Z.to_int (Q.num k)) (mul m)
                        (Map.Poly.singleton [] Q.one))
              | _ -> None)
          | _ -> None)
    in
    (* [psd a]: the symmetric rational matrix [a] is positive semidefinite,
       by symmetric Gaussian elimination: a negative pivot refutes it, a zero
       pivot needs a zero row (a PSD matrix with a zero diagonal entry has a
       zero row and column there), and each elimination step keeps the
       Schur complement, which is PSD iff the matrix is *)
    let psd (a : Q.t array array) =
      let n = Array.length a in
      let rec go k =
        k >= n
        ||
        let p = a.(k).(k) in
        if Q.(p < zero) then false
        else if Q.equal p Q.zero then
          List.for_all (List.range (k + 1) n) ~f:(fun j ->
              Q.equal a.(k).(j) Q.zero)
          && go (k + 1)
        else (
          for i = k + 1 to n - 1 do
            for j = k + 1 to n - 1 do
              a.(i).(j) <- Q.(a.(i).(j) - (a.(i).(k) * a.(k).(j) / p))
            done
          done;
          go (k + 1))
      in
      go 0
    in
    (* [convex m]: the polynomial [m] is convex on the non-negative orthant
       by the sufficient condition of the header *)
    let convex m =
      let n = List.length params in
      let a = Array.init n ~f:(fun _ -> Array.create ~len:n Q.zero) in
      Map.Poly.for_alli m ~f:(fun ~key ~data:c ->
          match key with
          | [] | [ _ ] -> true
          | [ i; j ] ->
              if i = j then a.(i).(i) <- Q.(a.(i).(i) + c)
              else (
                a.(i).(j) <- Q.(a.(i).(j) + (c / of_int 2));
                a.(j).(i) <- Q.(a.(j).(i) + (c / of_int 2)));
              true
          | i :: rest -> Q.(geq c zero) && List.for_all rest ~f:(( = ) i))
      && psd a
    in
    let affine m =
      Map.Poly.for_alli m ~f:(fun ~key ~data:_ -> List.length key <= 1)
    in
    let why_not phi =
      if Formula.is_true phi then None
      else if Formula.is_atom phi then
        let atm, _ = Formula.let_atom phi in
        if Atom.is_psym_app atm then
          let op, args, _ = Atom.let_psym_app atm in
          let diff l r =
            Option.map2 (poly l) (poly r) ~f:(fun m1 m2 ->
                add m1 (scale Q.minus_one m2))
          in
          match (op, args) with
          | ( ( T_real.(RLeq | RLt)
              | T_int.(Leq | Lt)
              | T_num.(NLeq _ | NLt _) ),
              [ l; r ] ) ->
              if Option.exists (diff l r) ~f:convex then None
              else Some "its left side minus its right side is not seen to be convex"
          | ( ( T_real.(RGeq | RGt)
              | T_int.(Geq | Gt)
              | T_num.(NGeq _ | NGt _) ),
              [ l; r ] ) ->
              if Option.exists (diff r l) ~f:convex then None
              else Some "its right side minus its left side is not seen to be convex"
          | T_bool.Eq, [ l; r ] ->
              if Option.exists (diff l r) ~f:affine then None
              else Some "an equation between terms that are not affine"
          | _ -> Some "a comparison this test does not read"
        else Some "not a comparison"
      else Some "a disjunction, a negation or a quantifier"
    in
    let parts phi =
      if Formula.is_true phi then []
      else
        let atm, _ = Formula.let_atom phi in
        let op, args, _ = Atom.let_psym_app atm in
        let diff l r =
          match (poly l, poly r) with
          | Some m1, Some m2 -> add m1 (scale Q.minus_one m2)
          | _ -> assert false (* [why_not phi] read both sides *)
        in
        let strict =
          match op with
          | T_real.(RLt | RGt) | T_int.(Lt | Gt) | T_num.(NLt _ | NGt _) -> true
          | _ -> false
        in
        match (op, args) with
        | ( ( T_real.(RLeq | RLt)
            | T_int.(Leq | Lt)
            | T_num.(NLeq _ | NLt _) ),
            [ l; r ] ) ->
            [ (diff l r, strict) ]
        | ( ( T_real.(RGeq | RGt)
            | T_int.(Geq | Gt)
            | T_num.(NGeq _ | NGt _) ),
            [ l; r ] ) ->
            [ (diff r l, strict) ]
        | T_bool.Eq, [ l; r ] ->
            let m = diff l r in
            [ (m, false); (scale Q.minus_one m, false) ]
        | _ -> assert false (* [why_not phi] read the comparison *)
    in
    (why_not, parts)

  let refuse_nonconvex_dist_region (q : QFL.Problem.dist_check) =
    let why_not, _ = dist_region_reader q in
    List.iter (Formula.conjuncts_list_of q.bound) ~f:(fun phi ->
        match why_not phi with
        | None -> ()
        | Some why ->
            Common.Refusal.refuse
              "the region of the distribution query, %s, is not seen to be \
               convex at %s (%s): the checker proves it only by testing the \
               vertices of a polytope, which is sound for a convex region \
               (a conjunction of comparisons whose sides differ by an \
               affine term, a positive semidefinite quadratic form or \
               non-negative powers of single parameters)"
              (Formula.str_of q.bound) (Formula.str_of phi) why)

  (* [convex_dist_parts q]: for each conjunct [phi] of [q.bound], in order,
     [(phi, Ok (parts phi))] when it is seen to be convex and [(phi, Error
     why)] otherwise (see [dist_region_reader]) *)
  let convex_dist_parts (q : QFL.Problem.dist_check) =
    let why_not, parts = dist_region_reader q in
    List.map (Formula.conjuncts_list_of q.bound) ~f:(fun phi ->
        match why_not phi with
        | None -> (phi, Ok (parts phi))
        | Some why -> (phi, Error why))

  (* [tangent_cut ~bisection_steps parts ps]: a half-space [w . x <= b]
     ([w . x < b] when the flag is [true]) that contains the region of the
     [parts] and excludes the point [ps] (one rational per parameter), or
     [None].

     Each part [(f, strict)] is a polynomial convex on the non-negative
     orthant whose region is [f <= 0] ([f < 0] when [strict]), as
     [convex_dist_parts] reads them.  For any [c >= 0] the tangent plane gives
     [f(x) >= f(c) + grad f(c) . (x - c)] for every [x >= 0], so
     [grad f(c) . x <= grad f(c) . c - f(c)] holds on the region, strictly
     when the region is strict: the cut is valid whatever [c] is, and [c] is
     chosen only so that the cut is tight and excludes [ps].  When the origin
     is strictly inside, [c] is the last feasible point of a rational
     bisection of the segment from the origin to [ps] ([bisection_steps]
     halvings), or failing that its first infeasible point, which always
     excludes [ps] (on that segment [f] is convex and already increasing
     past the boundary, so [f(c) + grad f(c) . (ps - c) >= f(c) > 0]);
     otherwise [c] is [ps] itself, excluded because [f(ps) > 0] (Kelley's
     cutting plane).  Every number is exact.  Among the violated parts the cut farthest from [ps] is
     returned, scaled so that [w . ps - b] is its squared distance to [ps];
     the closest-point cut [w = ps - c*], [c*] the point of the region closest
     to [ps], has the same scale, which the relaxed alternative bound
     [b + r] of the caller assumes.  [None] when no part is violated, or no
     cut found has a non-zero gradient and [w . ps > b] (a strict part with
     [f(ps) = 0] and the origin outside it): the caller must then not read
     [ps] as satisfied, since it is not.

     Soundness does not rest on the cut: the bound it proposes is proved by
     the checker before it is used.  Validity says only that the proposal is
     not false, so the checker is not asked a question with no proof. *)
  let tangent_cut ~bisection_steps parts (ps : Q.t list) =
    let p = Array.of_list ps in
    let n = Array.length p in
    let monomial key (x : Q.t array) =
      List.fold key ~init:Q.one ~f:(fun acc i -> Q.(acc * x.(i)))
    in
    let eval m x =
      Map.Poly.fold m ~init:Q.zero ~f:(fun ~key ~data:c acc ->
          Q.(acc + (c * monomial key x)))
    in
    let grad m x =
      Array.init n ~f:(fun i ->
          Map.Poly.fold m ~init:Q.zero ~f:(fun ~key ~data:c acc ->
              let k = List.count key ~f:(fun j -> j = i) in
              if k = 0 then acc
              else
                let rec drop = function
                  | [] -> []
                  | j :: js -> if j = i then js else j :: drop js
                in
                Q.(acc + (c * of_int k * monomial (drop key) x))))
    in
    let dot a b =
      Array.fold2_exn a b ~init:Q.zero ~f:(fun acc x y -> Q.(acc + (x * y)))
    in
    let feasible strict v = if strict then Q.(v < zero) else Q.(v <= zero) in
    let cut_at (m, strict) c =
      let g = grad m c in
      if Array.for_all g ~f:(fun x -> Q.equal x Q.zero) then None
      else
        let b = Q.(dot g c - eval m c) in
        let gp = dot g p in
        if Q.(gp > b) then Some (g, b, strict)
        else None
    in
    let cut_of (m, strict) =
      if feasible strict (eval m p) then None
      else
        let at t = Array.map p ~f:(fun x -> Q.(t * x)) in
        if Q.(eval m (at zero) < zero) then
          let rec bisect k lo hi =
            if k <= 0 then (lo, hi)
            else
              let mid = Q.((lo + hi) / of_int 2) in
              if feasible strict (eval m (at mid)) then bisect (k - 1) mid hi
              else bisect (k - 1) lo mid
          in
          let lo, hi = bisect bisection_steps Q.zero Q.one in
          match cut_at (m, strict) (at lo) with
          | Some cut -> Some cut
          | None -> cut_at (m, strict) (at hi)
        else cut_at (m, strict) p
    in
    (* [cut_at] returns only cuts with [gap > 0], so [s > 0] *)
    let scaled (g, b, strict) =
      let gp = dot g p in
      let gg = dot g g in
      let gap = Q.(gp - b) in
      let s = Q.(gap / gg) in
      ( Q.(gap * gap / gg),
        (Array.to_list (Array.map g ~f:(fun x -> Q.(s * x))), Q.(s * b), strict)
      )
    in
    List.filter_map parts ~f:(fun part -> Option.map (cut_of part) ~f:scaled)
    |> List.max_elt ~compare:(fun (d1, _) (d2, _) -> Q.compare d1 d2)
  (* [print_probe_lines ~print_sol lines]: the verdict lines of a distribution
     query's probes, oldest first, each after "probe: ".  They are printed
     only after the query's own verdict line, because that line must be the
     first verdict of the output: a reader of the answer (the sequential
     portfolio, which takes a stage's output as decided when its first line
     is a decided verdict, or a script reading the first verdict line) would
     otherwise read the first probe's verdict as the query's -- an [unknown]
     probe hid a [valid] query, and a [valid] probe could pass for the answer
     of a query that ended [unknown] *)
  let print_probe_lines ~print_sol lines =
    if print_sol then
      List.iter (List.rev lines) ~f:(fun l -> print_endline ("probe: " ^ l))

  (* [probe_lines]: the verdict lines of the probes asked so far, newest
     first; each probe's line is held here instead of printed (see
     [print_probe_lines]) *)
  let check_dist_bounds_inner ~print_sol ~ub_time ~opt_time ~probe_lines qfl
      (q : QFL.Problem.dist_check) =
    refuse_nonconvex_dist_region q;
    (* the convex parts of the region, for the tangent-plane cuts of [refine];
       [None] (some conjunct not read) keeps the optimiser *)
    let dist_parts =
      let rs = convex_dist_parts q in
      if List.for_all rs ~f:(fun (_, r) -> Result.is_ok r) then
        Some
          (List.concat_map rs ~f:(fun (_, r) ->
               match r with Ok l -> l | Error _ -> []))
      else None
    in
    let check_bounds_held ~print_sol arg qfl query =
      let line = ref None in
      let outer = !(deferred_verdict_ref ()) in
      (deferred_verdict_ref ()) := Some line;
      Exn.protect
        ~finally:(fun () ->
          (deferred_verdict_ref ()) := outer;
          Option.iter !line ~f:(fun l -> probe_lines := l :: !probe_lines))
        ~f:(fun () -> check_bounds ~print_sol arg qfl query)
    in
    let check ?(strict = false) bound sub =
      Timer.start ();
      let query : QFL.Problem.check =
        {
          eparams = [];
          econstr = Formula.mk_true ();
          params = [];
          left = None;
          kind = UB;
          name = q.name;
          args = q.args;
          bound;
          strict;
        }
      in
      let qfl =
        let sub =
          Map.Poly.of_alist_exn
            (List.map sub ~f:(fun (x, v) -> (x, T_real.mk_real v)))
        in
        QFL.Problem.
          {
            preds = List.map qfl.preds ~f:(QFL.Pred.subst sub);
            query = Check query;
          }
      in
      Debug.print ~id:None
      @@ lazy (sprintf "\ninput: %s\n" @@ QFL.Problem.str_of qfl);
      let outer_least = !(least_query_value_ref ()) in
      (least_query_value_ref ()) := config.qfl.dist_bound.support_probe;
      match
        Exn.protect
          ~finally:(fun () -> (least_query_value_ref ()) := outer_least)
          ~f:(fun () -> check_bounds_held ~print_sol (-1, [], []) qfl query)
      with
      | Ok (_, [ Some sol ]) ->
          ub_time := !ub_time +. Timer.stop ();
          let senv, t = List.Assoc.find_exn ~equal:Stdlib.( = ) sol q.name in
          let bound =
            Value.real_of @@ Evaluator.eval_term
            @@ Term.subst
                 (Map.Poly.of_alist_exn
                 @@ List.map2_exn senv q.args ~f:(fun (x, _) t -> (x, t)))
                 t
          in
          Debug.print @@ lazy (sprintf "found bound: %s\n" (Q.to_string bound));
          (List.map sub ~f:snd, bound)
      | _ ->
          ub_time := !ub_time +. Timer.stop ();
          raise Dist_check_unsettled
    in
    let h =
      let res =
        if Formula.is_atom q.bound then
          let atm, _ = Formula.let_atom q.bound in
          if Atom.is_psym_app atm then
            let op, args, _ = Atom.let_psym_app atm in
            match (op, args) with
            | T_real.RLeq, [ t; bound ] -> (
                try
                  let bound =
                    match Evaluator.eval_term bound with
                    | Value.Real r -> r
                    | _ -> failwith "unexpected"
                  in
                  let monomials =
                    Normalizer.linear_real_monomials_of (Value.Real Q.one) t
                  in
                  let c0 =
                    match Map.Poly.find monomials None with
                    | Some const -> Value.real_of const
                    | None -> Q.zero
                  in
                  let b = Q.(bound - c0) in
                  let cs =
                    List.map q.params ~f:(fun (var, _) ->
                        match
                          Map.Poly.find monomials
                            (Some (Term.mk_var var T_real.SReal))
                        with
                        | Some coeff -> Q.(Value.real_of coeff / b)
                        | None -> Q.zero)
                  in
                  Some cs
                with exn_ when not (Common.Timer.is_async exn_) -> None)
            | _ -> None
          else None
        else None
      in
      match res with
      | None ->
          if config.qfl.dist_bound.initialize_standard_basis then
            List.map ~f:(check ((*ToDo*) T_real.rone ()))
            @@ List.init (List.length q.params) ~f:(fun i ->
                List.init (List.length q.params) ~f:(fun j ->
                    ( Ident.Tvar ("@" ^ string_of_int (j + 1)),
                      if i = j then Q.one else Q.zero )))
          else
            List.init (List.length q.params) ~f:(fun i ->
                ( List.init (List.length q.params) ~f:(fun j ->
                      if i = j then Q.one else Q.zero),
                  Q.one ))
      | Some ws ->
          [
            check (T_real.rone ())
            @@ List.mapi ws ~f:(fun i w ->
                (Ident.Tvar ("@" ^ string_of_int (i + 1)), w));
          ]
    in
    let generators_of h =
      let vs = List.map q.params ~f:fst in
      let vmap = MuCyc.ApronInterface.mk_varmap vs in
      let atoms =
        List.map ~f:Normalizer.normalize_atom
        @@ List.map vs ~f:(fun v ->
            T_real.mk_rleq (T_real.rzero ()) (Term.mk_var v T_real.SReal))
        @ List.map h ~f:(fun (ws, b) ->
            T_real.mk_rleq
              (T_real.mk_rsum (T_real.rzero ())
              @@ List.map2_exn ws vs ~f:(fun w v ->
                  T_real.mk_rmul (T_real.mk_real w) (Term.mk_var v T_real.SReal))
              )
              (T_real.mk_real b))
      in
      let polyhedron = MuCyc.ApronInterface.mk_real_polyhedron vmap atoms in
      let vertices = MuCyc.ApronInterface.mk_vertex polyhedron vmap in
      List.map vertices ~f:(fun vertex ->
          List.map vs ~f:(Map.Poly.find_exn vertex))
    in
    (* [support_probe ~fallback ~strict g b p]: the cut [g' . x <= v'] of a
       tangent-plane cut [g . x <= b] that separates the counterexample
       vertex [p] (so [g . p > b]).  [g'] is [g] scaled to largest entry 1
       and rounded to the nearest point of the grid of step [2^-k]; the
       probe asks the checker for a bound [b'] in direction [g'] with the
       least value the checker can give ([least_query_value]), where [b'] is
       the scaled [b] plus the rounding error [|g' - g / m|_1], rounded up
       to the grid: on [0, 1]^n, which contains every reachable
       distribution, the support in direction [g'] exceeds that in the
       scaled direction by at most that error, so [b'] is not a false
       proposal when [b] was not.  The proved bound [v] is rounded up to
       [v'] on the grid: [g' . x <= v <= v'] for every reachable
       distribution, so the weaker cut is valid (rounding down would claim a
       bound nothing proved).  The cut is kept when it still separates [p]
       ([g' . p > v']); otherwise, and while [b'] does not lie below
       [g' . p], the grid is halved, from step [2^-6] down to [2^-24], after
       which (and whenever a probe is unsettled, or [g] has a negative entry)
       [fallback] asks today's question, the tangent plane's own bound in
       direction [g].  Every cut is a bound the checker proved: the rounding
       changes which valid cut is added and keeps the cuts' numbers on a
       grid (bounded numerators and denominators), never whether a cut is
       valid. *)
    let support_probe ~fallback ~strict g b p =
      let m = List.fold g ~init:Q.zero ~f:Q.max in
      if Q.(m <= zero) || List.exists g ~f:(fun x -> Q.(x < zero)) then
        fallback ()
      else
        let gn = List.map g ~f:(fun x -> Q.(x / m)) in
        let bn = Q.(b / m) in
        let dot a b =
          List.fold2_exn a b ~init:Q.zero ~f:(fun acc x y -> Q.(acc + (x * y)))
        in
        let on_grid round step v =
          let r = Q.(v / step) in
          Q.(step * of_bigint (round (Q.num r) (Q.den r)))
        in
        let up = on_grid Z.cdiv in
        let nearest step v =
          on_grid Z.fdiv step Q.(v + (step / of_int 2))
        in
        let rec go k =
          if k > 24 then fallback ()
          else
            let step = Q.(one / of_bigint (Z.shift_left Z.one k)) in
            let g' = List.map gn ~f:(nearest step) in
            let err =
              List.fold2_exn g' gn ~init:Q.zero ~f:(fun acc a b ->
                  Q.(acc + abs (a - b)))
            in
            let asked = up step Q.(bn + err) in
            let gp = dot g' p in
            if List.for_all g' ~f:(Q.equal Q.zero) || Q.(gp <= asked) then
              go (k + 1)
            else (
              Common.PhaseTime.event "qfl-dist-support-probe";
              Debug.print ~id:None
              @@ lazy
                   (sprintf "support-function probe: [%s] . x <= %s (grid 2^-%d)"
                      (String.concat_map_list ~sep:", " g' ~f:Q.to_string)
                      (Q.to_string asked) k);
              match
                check ~strict (T_real.mk_real asked)
                  (List.mapi g' ~f:(fun i w ->
                       (Ident.Tvar ("@" ^ string_of_int (i + 1)), w)))
              with
              | exception Dist_check_unsettled -> fallback ()
              | ws, v ->
                  let v' = up step v in
                  if Q.(gp > v') then (ws, v')
                  else (
                    Debug.print ~id:None
                    @@ lazy
                         (sprintf
                            "support-function probe: the rounded bound %s does \
                             not separate the vertex; halving the grid"
                            (Q.to_string v'));
                    go (k + 1)))
        in
        go 6
    in
    let refine h =
      let gens = generators_of h in
      (* the tangent-plane cut the fold below chose, with its constant, the
         counterexample vertex it separates and its strictness; [None] when
         the chosen cut is the optimiser's or none is chosen *)
      let tangent_choice = ref None in
      Debug.print ~id:None
      @@ lazy
           (sprintf "generators: %s"
              (String.concat_map_list ~sep:", " gens ~f:(fun ps ->
                   sprintf "[%s]"
                     (String.concat_map_list ~sep:", " ps ~f:Term.str_of))));
      let eps, weight, bounds =
        List.fold gens
          ~init:
            ( Q.zero,
              List.init (List.length q.params) ~f:(fun _ -> Q.zero),
              [ (Q.one, config.qfl.dist_bound.use_strict_bound) ] )
          ~f:(fun (eps, weight, bounds) ps ->
            if
              let sub =
                Map.Poly.of_alist_exn
                @@ List.map2_exn q.params ps ~f:(fun param p -> (fst param, p))
              in
              Evaluator.eval (Formula.subst sub q.bound)
            then (
              Debug.print ~id:None
              @@ lazy
                   (sprintf "non-cex generator: [%s]"
                      (String.concat_map_list ~sep:", " ps ~f:Term.str_of));
              (eps, weight, bounds))
            else (
              Debug.print ~id:None
              @@ lazy
                   (sprintf "cex generator: [%s]"
                      (String.concat_map_list ~sep:", " ps ~f:Term.str_of));
              (* sixteen halvings put the cut's point within 1/65536 of the
                 segment's length from the boundary, and keep its
                 denominators, which the checker's linear arithmetic then
                 carries, at 2^16 times those of the vertex *)
              let tangent =
                Option.bind dist_parts ~f:(fun parts ->
                    tangent_cut ~bisection_steps:16 parts
                      (List.map ps ~f:(fun t ->
                           Value.real_of (Evaluator.eval_term t))))
              in
              match tangent with
              | Some (eps', (weight', b, strict)) ->
                  Debug.print ~id:None
                  @@ lazy
                       (sprintf "tangent-plane cut: [%s] . x %s %s"
                          (String.concat_map_list ~sep:", " weight'
                             ~f:Q.to_string)
                          (if strict then "<" else "<=")
                          (Q.to_string b));
                  if Q.(eps < eps') then
                    let bound =
                      (b, strict || config.qfl.dist_bound.use_strict_bound)
                    in
                    let () =
                      tangent_choice :=
                        Some
                          ( b,
                            List.map ps ~f:(fun t ->
                                Value.real_of (Evaluator.eval_term t)),
                            snd bound )
                    in
                    let bounds =
                      match config.qfl.dist_bound.relax with
                      | None -> [ bound ]
                      | Some r ->
                          let w_p =
                            List.fold2_exn weight' ps ~init:Q.zero
                              ~f:(fun acc w t ->
                                Q.(acc + (w * Value.real_of (Evaluator.eval_term t))))
                          in
                          [ bound; (Q.(min (b + of_float r) w_p), true) ]
                    in
                    (eps', weight', bounds)
                  else (eps, weight, bounds)
              | None ->
              let qs =
                (* the new variables replace the bound's parameters, so they
                   must not be a variable the bound already mentions *)
                let bound_tvs = Formula.tvs_of q.bound in
                List.init (List.length q.params) ~f:(fun _ ->
                    Term.mk_var
                      (Ident.mk_fresh_tvar_avoiding ~prefix:"q_"
                         ~taken:(Set.mem bound_tvs) ())
                      T_real.SReal)
              in
              let constrs =
                let sub =
                  Map.Poly.of_alist_exn
                  @@ List.map2_exn q.params qs ~f:(fun param q ->
                      (fst param, q))
                in
                Formula.subst sub q.bound
                :: Formula.leq
                     (T_real.mk_rsum (T_real.rzero ()) qs)
                     (T_real.rone ())
                :: List.map qs ~f:(fun q -> Formula.leq (T_real.rzero ()) q)
                @ List.map2_exn qs ps ~f:Formula.leq
              in
              let obj =
                let f =
                  if config.qfl.dist_bound.use_l1_norm then T_real.mk_rsub
                  else fun ?(info = Dummy) p q ->
                    let d = T_real.mk_rsub p q in
                    T_real.mk_rmul ~info d d
                in
                T_real.mk_rsum (T_real.rzero ()) (List.map2_exn ps qs ~f)
              in
              let fenv = Map.Poly.empty in
              Timer.start ();
              match
                if config.qfl.dist_bound.use_optimathsat then
                  OptiMathSAT.Solver.minimize constrs obj
                else
                  Z3Smt.Z3interface.check_opt ~id:None fenv constrs ~max:false
                    obj
              with
              | Some (eps', _, model) ->
                  opt_time := !opt_time +. Timer.stop ();
                  let sub =
                    Map.Poly.of_alist_exn
                    @@ List.map model ~f:(fun ((x, s), v) ->
                        let v =
                          match v with None -> Term.mk_dummy s | Some v -> v
                        in
                        if false then
                          print_endline
                          @@ sprintf "%s -> %s" (Ident.name_of_tvar x)
                               (Term.str_of v);
                        (x, v))
                  in
                  let eps' =
                    match eps' with
                    | Some eps' when false -> (
                        match Evaluator.eval_term eps' with
                        | Value.Real eps' -> eps'
                        | Value.Int eps' -> Q.of_bigint eps'
                        | eps' -> failwith ("eps' = " ^ Value.str_of eps'))
                    | _ -> (
                        match Evaluator.eval_term (Term.subst sub obj) with
                        | Value.Real eps' -> eps'
                        | eps' -> failwith ("eps' = " ^ Value.str_of eps'))
                  in
                  let qs = List.map qs ~f:(Term.subst sub) in
                  if Q.(eps < eps') then
                    let () = tangent_choice := None in
                    let ws = List.map2_exn ps qs ~f:T_real.mk_rsub in
                    let bound =
                      if config.qfl.dist_bound.use_l1_norm then Q.one
                      else
                        let q_w =
                          T_real.mk_rsum (T_real.rzero ())
                            (List.map2_exn qs ws ~f:T_real.mk_rmul)
                        in
                        match Evaluator.eval_term q_w with
                        | Value.Real q_w -> q_w
                        | q_w -> failwith ("q_w = " ^ Value.str_of q_w)
                    in
                    let bound =
                      match config.qfl.dist_bound.relax with
                      | None -> [ (bound, config.qfl.dist_bound.use_strict_bound) ]
                      | Some r ->
                          let bound' =
                            let p_w =
                              T_real.mk_rsum (T_real.rzero ())
                                (List.map2_exn ps ws ~f:T_real.mk_rmul)
                            in
                            match Evaluator.eval_term p_w with
                            | Value.Real p_w -> p_w
                            | p_w -> failwith ("p_w = " ^ Value.str_of p_w)
                          in
                          [
                            (bound, config.qfl.dist_bound.use_strict_bound);
                            (Q.(min (bound + of_float r) bound'), true);
                          ]
                    in
                    ( eps',
                      List.map ws ~f:(fun w ->
                          match Evaluator.eval_term w with
                          | Value.Real w -> w
                          | w -> failwith ("w = " ^ Value.str_of w)),
                      bound )
                  else (eps, weight, bounds)
              | None ->
                  (* No optimum was found for this generator: the optimiser
                     left the question undecided (under the run's budget, or
                     a solver's own unknown), or the constraints have no
                     model.  Skipping the generator would be unsound: a
                     refinement that skips every counterexample generator
                     ends with [eps = 0], which this loop reads as the
                     bound holding.  So the distance check is unsettled,
                     which the caller reports as [unknown]. *)
                  opt_time := !opt_time +. Timer.stop ();
                  Debug.print ~id:None
                  @@ lazy
                       "the optimiser found no closest point for a \
                        counterexample generator; the distance check is \
                        unsettled";
                  raise Dist_check_unsettled))
      in
      if Q.(eps = zero) then None
      else (
        Debug.print ~id:None
        @@ lazy
             (sprintf
                "abstraction refinement with the new weight [%s] and upper \
                 bound %s"
                (String.concat_map_list ~sep:", " weight ~f:Q.to_string)
                (Q.to_string (fst @@ List.hd_exn bounds)));
        let sub =
          List.mapi weight ~f:(fun i w ->
              (Ident.Tvar ("@" ^ string_of_int (i + 1)), w))
        in
        let tangent_probe () =
          let rec loop = function
            | [] -> assert false
            | (bound, strict) :: bounds -> (
                try check ~strict (T_real.mk_real bound) sub
                with Dist_check_unsettled when Fn.non List.is_empty bounds ->
                  loop bounds)
          in
          loop bounds
        in
        let res =
          match !tangent_choice with
          | Some (b, p, strict) when config.qfl.dist_bound.support_probe ->
              support_probe ~fallback:tangent_probe ~strict weight b p
          | _ -> tangent_probe ()
        in
        Some (res :: h))
    in
    let rec cegar h =
      match refine h with
      | None ->
          if print_sol then (
            print_endline
            @@ String.concat ~sep:", "
                 [
                   Verdict.str_of Verdict.Valid;
                   sprintf "%fs (UB checker)" !ub_time;
                   sprintf "%fs (OMT solver)" !opt_time;
                 ];
            List.iter h ~f:(fun (ws, b) ->
                print_endline
                @@ sprintf "weight: [%s], bound: %s"
                     (String.concat_map_list ~sep:", " ws ~f:Q.to_string)
                     (Q.to_string b)));
          print_probe_lines ~print_sol !probe_lines;
          Ok ([], [])
      | Some h -> cegar h
    in
    match cegar h with
    | Ok (_, _) -> Or_error.return ([], [])
    | Error err -> Or_error.error_string (Error.to_string_hum err)
    | exception Dist_check_unsettled ->
        let res = report_unsettled_dist_check ~print_sol !ub_time !opt_time in
        print_probe_lines ~print_sol !probe_lines;
        res

  let check_dist_bounds ~print_sol qfl (q : QFL.Problem.dist_check) =
    let ub_time = ref 0.0 and opt_time = ref 0.0 and probe_lines = ref [] in
    try check_dist_bounds_inner ~print_sol ~ub_time ~opt_time ~probe_lines qfl q
    with Dist_check_unsettled ->
      let res = report_unsettled_dist_check ~print_sol !ub_time !opt_time in
      print_probe_lines ~print_sol !probe_lines;
      res

  (* [refuse_ill_formed qfl query] refuses, through [Common.Refusal], a bound
     query outside the quantitative fixpoint logic of Kura, Unno and Tsukada,
     "Supermartingales for Unique Fixed Points: A Unified Approach to Lower
     Bound Verification" (PLDI 2026), and returns [()] otherwise.  There the
     values are [[0, inf]] and a body is
       F ::= X(e) | t | F1 + F2 | t * F | if phi then F1 else F2
     with [t] a non-negative real term; an expectation of mixed sign is not
     an input but two (its positive and negative parts, split before the
     query is written).  Every certificate below reads its input that way:
     the lower-bound under-approximation replaces a body by [0] where a guard
     template is negative, which is below the body only where the body is
     non-negative, and the ranking argument uses [lfp >= 0].  The equation
     [X =mu -1 + 0.5 * X] (real solution [-2]) was answered valid on the
     query [X >= 0] with every template [0].

     The check, per equation and per query:
     - a body is decomposed by the grammar, with [t / c] read as [(1/c) * F]
       (so [c > 0] is required), [min] and [max] read as their arguments, and
       [if phi then ... else ...] adding [phi] or its negation to the guards;
       anything else applying an unknown (a subtraction or a negation of one,
       a product of two, an unknown in a condition) is refused as outside the
       grammar;
     - every maximal subterm [t] free of unknowns (a divisor: [t > 0]; the
       query's bound: under its antecedent [left]) is judged in two
       strengths, where the guards are the enclosing conditions and the
       equation's argument constraints:
       (1) refused when [guards /\ t >= 0] has no model, i.e. [t] is negative
           at every state satisfying the guards (a closed negative [t] under
           no guard, such as [-1] in [X =mu -1 + 0.5 * X], is refused without
           asking);
       (2) accepted with a note on stderr, once per equation naming its
           terms, when [t] may be negative at some such state (or the
           question is undecided within 10 s): [guards => t >= 0] is not
           shown valid, but some state makes [t] non-negative.
       A [t] for which [guards => t >= 0] is valid (a closed one by
       evaluation) is accepted silently.
     CONTRACT.  When this returns [()], every body is in the grammar above
     and every term in it is non-negative at some state satisfying its
     guards; it is NOT established that each is non-negative at every such
     state.  A verdict on an input accepted under (2) ASSUMES that every term
     named in the note is non-negative at every state reachable from the
     query, which is what the certificates rely on (the under-approximation
     and [lfp >= 0] above); nothing checks it.  Requiring it at every
     guard-satisfying state, as the paper's semantics does, refused 58
     shipped inputs whose term (a counter or a coordinate returned at
     termination, a reward [1/2 * b]) carries no sign guard and is never
     negative on a reachable state.  The check runs on the input as written,
     before the integers are relaxed to the reals, so an integer variable is
     read as one. *)
  let refuse_ill_formed (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    let unknowns = Set.Poly.of_list @@ QFL.Pred.pvars_of_list qfl.preds in
    (* a nullary unknown is read as a term variable, any other as an
       application of a function variable *)
    let free t =
      Set.for_all (Term.tvs_of t) ~f:(Fn.non (Set.mem unknowns))
      && Set.for_all (Term.fvar_apps_of t) ~f:(function
           | Term.FunApp (FVar (name, _, _), _, _) ->
               not (Set.mem unknowns name)
           | _ -> true)
    in
    let zero_of t =
      if Stdlib.( = ) (Term.sort_of t) T_int.SInt then T_int.zero ()
      else T_real.rzero ()
    in
    let str_of_guards = function
      | [] -> "true"
      | guards -> Formula.str_of @@ Formula.and_of (List.rev guards)
    in
    (* the terms of the current equation accepted under strength (2), newest
       first, each with its guards *)
    let assumed = ref [] in
    (* every question below gets at most 10 s (or the run's remaining budget
       if smaller): an undecided one only costs the silent acceptance, never
       a refusal *)
    let budget () =
      Some
        (match Z3Smt.Z3interface.armed_budget_ms () with
        | Some ms -> Int.min ms 10_000
        | None -> 10_000)
    in
    (* a fresh solver: the question is asked before the integers are relaxed,
       and asked in the pooled context it left the later solving of an input
       over [y : int] (relaxed to [y : real]) not returning within 60 s where
       it had answered in 5 s *)
    let ask_valid phi =
      if Z3Smt.Z3interface.may_not_return phi then
        `Undecided "a question Z3 may not return from"
      else
        match
          Z3Smt.Z3interface.check_valid ~fresh_solver:true ~timeout:(budget ())
            ~id:None (LogicOld.get_fenv ()) phi
        with
        | `Valid -> `Valid
        | `Invalid _ -> `Invalid
        | `Timeout -> `Undecided "timeout"
        | `Unknown reason -> `Undecided reason
        | `Sat _ | `Unsat -> `Undecided "not a validity answer"
    in
    let ask_sat phi =
      if Z3Smt.Z3interface.may_not_return phi then
        `Undecided "a question Z3 may not return from"
      else
        match
          Z3Smt.Z3interface.check_sat ~fresh_solver:true ~timeout:(budget ())
            ~id:None (LogicOld.get_fenv ()) [ phi ]
        with
        | `Sat _ -> `Sat
        | `Unsat -> `Unsat
        | `Timeout -> `Undecided "timeout"
        | `Unknown reason -> `Undecided reason
        | _ -> `Undecided "not a satisfiability answer"
    in
    (* [show ~what ~strict guards t] judges [t > 0] (strict) or [t >= 0]
       under [guards] in the two strengths of the contract above: returns
       [()] when it holds at every guard-satisfying state, records [t] in
       [assumed] when it holds at some, and refuses naming [t] and [guards]
       when it holds at none *)
    let show ~what ~strict guards t =
      let goal = (if strict then Formula.gt else Formula.geq) t (zero_of t) in
      let closed = Set.is_empty (Term.tvs_of t) in
      let closed_value =
        if not closed then None
        else
          try Some (Evaluator.eval goal)
          with exn when not (Timer.is_async exn) -> None
      in
      let trace question answer =
        Debug.print ~id:None
        @@ lazy
             (sprintf "[well-formedness] %s: %s" (Formula.str_of question)
                answer)
      in
      let refuse () =
        Common.Refusal.refuse
          "not a QFL input: %s %s is %s at every state satisfying the guard \
           %s (QFL values are in [0, inf]; split a mixed-sign expectation \
           into its positive and negative parts)"
          what (Term.str_of t)
          (if strict then "non-positive" else "negative")
          (str_of_guards guards)
      in
      let decided =
        match closed_value with
        | Some true -> `Valid
        (* the shape decides strength (1): a closed term of the wrong sign
           under no guard is wrong at every state *)
        | Some false when List.is_empty guards -> `Never
        | _ -> (
            let valid_q = Formula.mk_imply (Formula.and_of guards) goal in
            let valid_a = ask_valid valid_q in
            trace valid_q
              (match valid_a with
              | `Valid -> "valid"
              | `Invalid -> "invalid"
              | `Undecided r -> "undecided: " ^ r);
            match valid_a with
            | `Valid -> `Valid
            | (`Invalid | `Undecided _) as valid_a -> (
                let sat_q = Formula.and_of (goal :: guards) in
                let sat_a = ask_sat sat_q in
                trace sat_q
                  (match sat_a with
                  | `Sat -> "sat"
                  | `Unsat -> "unsat"
                  | `Undecided r -> "undecided: " ^ r);
                match (sat_a, valid_a) with
                | `Unsat, _ -> `Never
                | `Sat, _ -> `Sometimes
                | `Undecided _, `Undecided r -> `Undecided r
                | `Undecided r, `Invalid -> `Undecided r))
      in
      match decided with
      | `Valid -> ()
      | `Never -> refuse ()
      | `Sometimes | `Undecided _ ->
          assumed :=
            sprintf "%s%s%s" (Term.str_of t)
              (if strict then " > 0" else " >= 0")
              (match guards with
              | [] -> ""
              | _ -> " under " ^ str_of_guards guards)
            :: !assumed
    in
    (* one note per equation (or for the query's bound) accepted under
       strength (2), naming its terms *)
    let note ~whose =
      match List.rev !assumed with
      | [] -> ()
      | terms ->
          assumed := [];
          Out_channel.output_string Out_channel.stderr
            (sprintf
               "note: QFL values are in [0, inf], and %s is not shown \
                non-negative at every state: the answer assumes %s at every \
                state reachable from the query\n"
               whose
               (String.concat ~sep:", " terms));
          Out_channel.flush Out_channel.stderr
    in
    let scalar ~what guards t =
      List.iter (Term.elim_min_max_list t) ~f:(show ~what ~strict:false guards)
    in
    (* a conditional is split before its freedom is asked, so that a refusal
       names the offending branch and the guard that leads to it *)
    let rec walk ~name guards t =
      match QFL.Moments.let_draw t with
      | Some _ when free t -> scalar ~what:"the term" guards (QFL.Moments.integrate t)
      | Some (d, _, z, body) ->
          (* an expectation of an integrand non-negative on a superset of
             the support is non-negative; [QFL.Moments.range] is that
             superset (the naturals' [z >= 0], the beta's [0 <= z <= 1],
             nothing for a sample over all reals) *)
          let zt = Term.mk_var z T_real.SReal in
          walk ~name (QFL.Moments.range d zt @ guards) body
      | None ->
      match QFL.Unif.let_unif t with
      | Some _ when free t -> scalar ~what:"the term" guards (QFL.Unif.integrate t)
      | Some (r, body) ->
          (* an integral over [0, 1] of an integrand non-negative there is
             non-negative *)
          let rt = Term.mk_var r T_real.SReal in
          walk ~name
            (Formula.leq rt (T_real.rone ())
            :: Formula.geq rt (T_real.rzero ())
            :: guards)
            body
      | None -> (
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) when free c ->
          let c = Formula.of_bool_term c in
          walk ~name (c :: guards) t1;
          walk ~name (Formula.mk_neg c :: guards) t2
      | _ when free t -> scalar ~what:"the term" guards t
      | _ -> (
        match t with
        | Term.FunApp (FVar (f, _, _), _, _) when Set.mem unknowns f -> ()
        | Term.Var (x, _, _) when Set.mem unknowns x -> ()
        | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), args, _) ->
            List.iter args ~f:(walk ~name guards)
        | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ t1; t2 ], _)
          ->
            walk ~name guards t1;
            walk ~name guards t2
        | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ t1; t2 ], _)
          when free t1 || free t2 ->
            let c, f = if free t1 then (t1, t2) else (t2, t1) in
            scalar ~what:"the factor" guards c;
            walk ~name guards f
        | Term.FunApp ((T_real.RDiv | T_num.NDiv _), [ t1; t2 ], _) when free t2
          ->
            List.iter (Term.elim_min_max_list t2)
              ~f:(show ~what:"the divisor" ~strict:true guards);
            walk ~name guards t1
        | _ ->
            Common.Refusal.refuse
              "not a QFL input: %s in the body of %s applies an unknown \
               outside the grammar X(e) | t | F + F | t * F | if phi then F \
               else F (QFL values are in [0, inf]; split a mixed-sign \
               expectation into its positive and negative parts)"
              (Term.str_of t) name))
    in
    List.iter qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
        let name = Ident.name_of_tvar pred.name in
        walk ~name (List.rev pred.arg_constrs) pred.body;
        note ~whose:("a term of the body of " ^ name));
    if free query.bound then (
      scalar ~what:"the query's bound"
        (Option.to_list query.left)
        query.bound;
      note ~whose:"the query's bound")

  (* [exists_of q]: the existential parameters of a bound query and their
     constraint as the synthesis takes them (a set of conjuncts, empty for
     none) *)
  let exists_of (q : QFL.Problem.check) =
    ( q.eparams,
      if Formula.is_true q.econstr then Set.Poly.empty
      else Formula.conjuncts_of q.econstr )

  (* [prove_lower_by_stochastic_invariant qfl query b]: proves
     [query.name query.args >= b] (or [> b]) on an affine [0,1] system by the
     certificate of a post-fixed point restricted to its non-negative region
     plus a progress measure there.  Two steps, as invariant-first tools do:

     1. Find [l] (one template per function) with, wherever [l_X >= 0],
        [l_X <= 1] and [l_X <= f_X(l+)], where [f_X(l+)] reads each
        application [Y t] as [max(l_Y t, 0)], and [l] at the query point at
        least [b].  The region [I_X = {l_X >= 0}] is the stochastic invariant;
        [1 - l] is the indicator of leaving it.
     2. With [l] fixed, find progress-measure supermartingales for the system
        of difference functions (constants replaced by 0) restricted to [I]
        (each body [if l_X >= 0 then f_X else 0]).

     Then [max(l, 0)] is a post-fixed point of the greatest-fixpoint version
     of the restricted system, which (2) shows equal to its least version,
     which is below the original: so [l] at the query point bounds the value
     from below.  Fixing [l] before (2) keeps both problems small and can miss
     a certificate that only a joint choice finds: step 1 may keep inside the
     region a loop of value 0, where no progress measure exists.

     [search = `Joint] runs the joint search instead (the caller asks it
     after every cheaper attempt failed): [l]'s coefficients are unknowns
     shared by every solve of the progress-measure synthesis, with the
     conditions of step 1 asked in each, on the system whose function [X] is
     read only on [{l_X >= 0}] (a domain, an antecedent of every ranking
     condition) and whose applications [Y t] outside an integral are read as
     [if l_Y t >= 0 then Y t else 0].  That system is below the restricted one
     of (2) (a body only loses terms), so the argument above goes through with
     it, and its applications outside the region are constants 0, about which
     no ranking condition is asked.  An application under an integral keeps
     its successor in the region by a closure condition instead, since the
     integration takes no guard with unknown coefficients.

     A function whose equation carries a certificate ([cert], supplied by the
     input) has [l] fixed to it in both searches: step 1 then checks it
     rather than finds it, and a certificate that is not a post-fixed point
     on its region, or whose region has no progress measure, gives [false].

     Existential parameters ([query.eparams], constrained by [query.econstr])
     are unknowns of the progress-measure synthesis (step 2, and the joint
     search), chosen once for every level.  Step 1 reads them as free, that
     is universally: its [l] is then a post-fixed point for every value of
     them, in particular for the one step 2 chooses, so the argument above
     holds at that value. *)
  (* [irrelevant_args preds]: for each function, the arguments its solution
     does not depend on ([QFL.Pred.irrelevant_args], every argument of a
     function with a declared domain or a supplied certificate relevant) *)
  let irrelevant_args preds = QFL.Pred.irrelevant_args preds

  (* [arg_conds_of pred]: the distinct conditions on [pred]'s arguments
     (every free variable an argument; [true] and [false] left out) that its
     body tests in an if-then-else, anywhere, including under a sampling
     binder, in the order met; and whether one of them is tested under a
     sampling binder, where the input-following template ([use_orig_ite])
     does not reach. *)
  let arg_conds_of (pred : QFL.Pred.t) =
    let argvars = Set.Poly.of_list (List.map pred.args ~f:fst) in
    let acc = ref [] in
    let sampled_seen = ref false in
    let add ~sampled c =
      if
        Set.is_subset (Term.fvs_of c) ~of_:argvars
        && (not (T_bool.is_true c))
        && not (T_bool.is_false c)
      then (
        if sampled then sampled_seen := true;
        if
          not
            (List.exists !acc ~f:(fun c' ->
                 String.equal (Term.str_of c) (Term.str_of c')))
        then acc := c :: !acc)
    in
    let rec go ~sampled t =
      match QFL.Moments.let_sample t with
      | Some (_, _, body) -> go ~sampled:true body
      | None -> (
          match t with
          | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
              add ~sampled c;
              go ~sampled a;
              go ~sampled b
          | Term.FunApp (T_bool.Formula _, _, _) -> ()
          | Term.FunApp (_, ts, _) -> List.iter ts ~f:(go ~sampled)
          | Term.LetTerm (_, _, def, body, _) ->
              go ~sampled def;
              go ~sampled body
          | _ -> ())
    in
    go ~sampled:false pred.body;
    (List.rev !acc, !sampled_seen)

  (* [cell_formula cell]: the conjunction a cell (each condition with the
     truth value it is given) states, over the function's own arguments *)
  let cell_formula cell =
    Formula.and_of
    @@ List.map cell ~f:(fun (c, b) ->
        if b then Formula.of_bool_term c else Formula.of_neg_bool_term c)

  (* [cell_template ~term_degree ~zeros args conds]: the template that tests
     every condition of [conds] in turn and has one affine template of
     degree [term_degree] over [args] in each cell, except the cells of
     [zeros], which are the constant [-1]. *)
  let cell_template ~term_degree ~zeros args conds : Templ.templ_quant_pred =
    let is_zero cell =
      List.exists zeros ~f:(fun z ->
          List.length z = List.length cell
          && List.for_all2_exn z cell ~f:(fun (c, b) (c', b') ->
                 Bool.equal b b'
                 && String.equal (Term.str_of c) (Term.str_of c')))
    in
    let rec build assigned = function
      | [] ->
          if is_zero (List.rev assigned) then
            {
              Templ.templ_params = Map.Poly.empty;
              templ_constrs = [];
              quant_pred = T_real.mk_real (Q.of_int (-1));
            }
          else Templ.mk_affine @@ Templ.terms_of term_degree args
      | c :: cs ->
          let a = build ((c, true) :: assigned) cs in
          let b = build ((c, false) :: assigned) cs in
          {
            Templ.templ_params = Map.force_merge a.templ_params b.templ_params;
            templ_constrs = a.templ_constrs @ b.templ_constrs;
            quant_pred = T_bool.mk_if_then_else c a.quant_pred b.quant_pred;
          }
    in
    build [] conds

  (* [zero_cells_of pvars preds cells_of]: for each function with no declared
     domain and no supplied certificate, the cells (of [cells_of]) shown to be
     of value 0: the greatest set [Z] of such cells meeting both conditions
     below, found by removing, until none fails, the cells that fail one.
     (Z1) The body, with the cell's conditions decided (and a constant [true]
     or [false] condition taken as such), is 0 at every state of the cell
     when each application [Y t] reached under the path's guards [pi] (the
     conditions not decided, and a sample's range) with [cell /\ pi =>
     Z_Y(t)] valid (Z3, 5 s; [Z_Y] the disjunction of [Y]'s cells in [Z]) is
     read as 0: a constant 0, an application so landing, a sum of such, a
     product with such a factor, a conditional or a [min]/[max] whose every
     branch is such.
     (Z2) A cell of a greatest-fixpoint function reaches, through definite
     steps between cells of [Z], a cell of [Z] of a least-fixpoint function
     that comes earlier in the system (an earlier equation has the higher
     priority).  A definite step from a cell [C] of [X] to a cell [C'] of [Y]
     is a path of [X]'s body to an application [Y t] through uniform samples,
     conditionals whose condition is decided by [C] or mentions only the
     samples, sums and products with a positive constant, whose probability
     (the integral of its indicator, exact) is a positive constant, and with
     [C /\ pi => C'(t)] valid.
     GUARANTEES: every state of a cell returned has the value 0.  By (Z1)
     the states of [Z]'s cells form a set closed under the applications
     their bodies read, where every constant is 0; so in the run reading of
     an affine system every run from such a state stays there and collects
     no constant, whatever the [min]/[max] choices, and its value is the
     probability that the earliest function it unfolds infinitely often is
     a greatest fixpoint.  By (Z2) and the finitely many cells, from every
     state of a greatest-fixpoint cell of [Z] an earlier least-fixpoint cell
     is reached within a bounded number of steps with probability at least
     a constant [delta > 0], so on the runs that visit that cell infinitely
     often an earlier least-fixpoint function is unfolded infinitely often,
     almost surely (Levy's zero-one law): the earliest function unfolded
     infinitely often is a least fixpoint almost surely, and the value is 0.
     With no greatest-fixpoint cell in [Z] this is the plain fixpoint fact:
     0 is a fixpoint of the closed subsystem, values are non-negative, so its
     least solution is 0.  A question Z3 does not decide, or a path whose
     probability is not computed exactly, counts as failing, which only
     shrinks [Z]; that is safe: the cells are used to restrict a template. *)
  let zero_cells_of pvars (preds : QFL.Pred.t list) cells_of =
    ActCensus.note "qfl.si_zero_cells.computed";
    let z = Hashtbl.Poly.create () in
    List.iter preds ~f:(fun (p : QFL.Pred.t) ->
        if List.is_empty p.arg_constrs && Option.is_none p.cert then
          match cells_of p.name with
          | [] -> ()
          | cells -> Hashtbl.set z ~key:p.name ~data:cells);
    let pred_of y =
      List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name y)
    in
    let index_of y =
      List.findi preds ~f:(fun _ (p : QFL.Pred.t) -> Ident.tvar_equal p.name y)
      |> Option.map ~f:fst
    in
    let is_mu y =
      match pred_of y with
      | Some p -> Stdlib.(p.kind = Predicate.Mu)
      | None -> false
    in
    let valid phi =
      try
        Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
          (LogicOld.get_fenv ()) phi
      with exn_ when not (Timer.is_async exn_) -> false
    in
    let subst_args (callee : QFL.Pred.t) args =
      Map.Poly.of_alist_exn
      @@ List.map2_exn callee.args args ~f:(fun (x, _) t -> (x, t))
    in
    let lands g path y args =
      match (Hashtbl.find z y, pred_of y) with
      | Some (_ :: _ as cells), Some callee ->
          let sub = subst_args callee args in
          valid
            (Formula.mk_imply
               (Formula.and_of (g :: path))
               (Formula.or_of
               @@ List.map cells ~f:(fun cell ->
                   Formula.subst sub (cell_formula cell))))
      | _ -> false
    in
    (* the truth value a cell gives a condition, a constant condition its own *)
    let decide cell c =
      if T_bool.is_true c then Some true
      else if T_bool.is_false c then Some false
      else
        List.find_map cell ~f:(fun (c', b) ->
            if String.equal (Term.str_of c) (Term.str_of c') then Some b
            else None)
    in
    let is_zero (pred : QFL.Pred.t) cell =
      let g = cell_formula cell in
      let rec zero path t =
        match QFL.UnitInterval.const_of t with
        | Some q -> Q.equal q Q.zero
        | None -> (
            match QFL.Moments.let_sample t with
            | Some (_, range, body) -> zero (range @ path) body
            | None -> (
                match t with
                | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) -> (
                    match decide cell c with
                    | Some true -> zero path a
                    | Some false -> zero path b
                    | None ->
                        zero (Formula.of_bool_term c :: path) a
                        && zero (Formula.of_neg_bool_term c :: path) b)
                | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y ->
                    lands g path y args
                | Term.Var (y, _, _) when Set.mem pvars y -> lands g path y []
                | Term.FunApp ((T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
                    zero path a && zero path b
                | Term.FunApp ((T_real.RMul | T_num.NMul _), [ a; b ], _) ->
                    zero path a || zero path b
                | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), us, _)
                  when not (List.is_empty us) ->
                    List.for_all us ~f:(zero path)
                | _ -> false))
      in
      zero [] pred.body
    in
    (* a cell's key: its function and the truth values of its conditions
       (the conditions of one function are fixed, so these identify it) *)
    let key_of y cell = (Ident.name_of_tvar y, List.map cell ~f:snd) in
    (* [steps_of pred cell]: the cells (keys) a definite step from [cell]
       reaches, computed once per cell *)
    let steps_memo = Hashtbl.Poly.create () in
    let steps_of (pred : QFL.Pred.t) cell =
      Hashtbl.find_or_add steps_memo (key_of pred.name cell) ~default:(fun () ->
          let g = cell_formula cell in
          let paths = ref [] in
          let rec go rs conds w t =
            match QFL.Unif.let_unif t with
            | Some (r, body) -> go (r :: rs) conds w body
            | None -> (
                match t with
                | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) -> (
                    match decide cell c with
                    | Some true -> go rs conds w a
                    | Some false -> go rs conds w b
                    | None ->
                        if
                          Set.is_subset (Term.fvs_of c)
                            ~of_:(Set.Poly.of_list rs)
                        then (
                          go rs (Formula.of_bool_term c :: conds) w a;
                          go rs (Formula.of_neg_bool_term c :: conds) w b))
                | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y ->
                    paths := (y, args, rs, conds, w) :: !paths
                | Term.Var (y, _, _) when Set.mem pvars y ->
                    paths := (y, [], rs, conds, w) :: !paths
                | Term.FunApp ((T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
                    go rs conds w a;
                    go rs conds w b
                | Term.FunApp ((T_real.RMul | T_num.NMul _), [ a; b ], _) -> (
                    match
                      ( QFL.UnitInterval.const_of a,
                        QFL.UnitInterval.const_of b )
                    with
                    | Some q, _ when Q.gt q Q.zero -> go rs conds (Q.mul w q) b
                    | _, Some q when Q.gt q Q.zero -> go rs conds (Q.mul w q) a
                    | _ -> ())
                | _ -> ())
          in
          go [] [] Q.one pred.body;
          List.filter_map !paths ~f:(fun (y, args, rs, conds, w) ->
              (* the path's probability: its indicator integrated over its
                 samples, innermost first; a constant, as no condition on
                 it mentions the state *)
              let prob =
                try
                  QFL.UnitInterval.const_of
                  @@ Evaluator.simplify_term
                  @@ List.fold rs
                       ~init:
                         (T_bool.ifte (Formula.and_of conds) (T_real.mk_real w)
                            (T_real.rzero ()))
                       ~f:(fun t r -> QFL.Unif.integral r t)
                with exn_ when not (Timer.is_async exn_) -> None
              in
              match (prob, pred_of y) with
              | Some p, Some callee when Q.gt p Q.zero ->
                  let ranges =
                    List.concat_map rs ~f:(fun r ->
                        let rt = Term.mk_var r T_real.SReal in
                        [
                          Formula.geq rt (T_real.rzero ());
                          Formula.leq rt (T_real.rone ());
                        ])
                  in
                  let sub = subst_args callee args in
                  let premise = Formula.and_of ((g :: ranges) @ conds) in
                  List.find_map (cells_of y) ~f:(fun cell' ->
                      if
                        valid
                          (Formula.mk_imply premise
                             (Formula.subst sub (cell_formula cell')))
                      then Some (key_of y cell')
                      else None)
              | _ -> None))
    in
    let in_z (name, bools) =
      List.exists (Hashtbl.to_alist z) ~f:(fun (y, cells) ->
          String.equal (Ident.name_of_tvar y) name
          && List.exists cells ~f:(fun cell ->
                 List.equal Bool.equal (List.map cell ~f:snd) bools))
    in
    let cell_of_key (name, bools) =
      List.find_map (Hashtbl.to_alist z) ~f:(fun (y, cells) ->
          if String.equal (Ident.name_of_tvar y) name then
            List.find_map cells ~f:(fun cell ->
                if List.equal Bool.equal (List.map cell ~f:snd) bools then
                  Option.map (pred_of y) ~f:(fun p -> (p, cell))
                else None)
          else None)
    in
    (* (Z2) for a cell of the greatest-fixpoint function [pred] *)
    let reaches_earlier_mu (pred : QFL.Pred.t) cell =
      let bound = index_of pred.name in
      let seen = Hash_set.Poly.create () in
      let rec visit = function
        | [] -> false
        | k :: rest ->
            if Hash_set.mem seen k then visit rest
            else (
              Hash_set.add seen k;
              match cell_of_key k with
              | None -> visit rest
              | Some (p, c) ->
                  let earlier =
                    match (index_of p.name, bound) with
                    | Some i, Some j -> i < j
                    | _ -> false
                  in
                  if is_mu p.name && earlier then true
                  else
                    visit
                      (List.filter (steps_of p c) ~f:in_z @ rest))
      in
      visit (List.filter (steps_of pred cell) ~f:in_z)
    in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter (Hashtbl.to_alist z) ~f:(fun (key, data) ->
          match pred_of key with
          | None -> ()
          | Some pred ->
              let kept =
                List.filter data ~f:(fun cell ->
                    is_zero pred cell
                    && (is_mu pred.name || reaches_earlier_mu pred cell))
              in
              if List.length kept < List.length data then (
                changed := true;
                Hashtbl.set z ~key ~data:kept))
    done;
    if
      List.exists (Hashtbl.to_alist z) ~f:(fun (y, cells) ->
          (not (List.is_empty cells)) && not (is_mu y))
    then ActCensus.note "qfl.si_zero_cells.nu";
    Map.Poly.of_alist_exn
    @@ List.filter_map (Hashtbl.to_alist z) ~f:(fun (y, cells) ->
        if List.is_empty cells then None else Some (y, cells))

  let prove_lower_by_stochastic_invariant ~search (qfl : QFL.Problem.t)
      (query : QFL.Problem.check) b =
    let qfl =
      if config.qfl.templates.omega_regular.si_constant_functions then (
        let qfl', elim = eliminate_known qfl in
        if not (List.is_empty elim) then
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "[omega] stochastic invariant: functions of known solution \
                   substituted: %s; the system:\n%s"
                  (String.concat_map_list ~sep:", " elim ~f:(fun (y, v) ->
                       Ident.name_of_tvar y ^ " = " ^ v))
                  (QFL.Problem.str_of qfl'));
        qfl')
      else qfl
    in
    let exists_ = exists_of query in
    let pvars = Set.Poly.of_list @@ QFL.Pred.pvars_of_list qfl.preds in
    let irrelevant =
      if config.qfl.templates.omega_regular.si_irrelevant_args then (
        let m = irrelevant_args qfl.preds in
        if not (Map.Poly.is_empty m) then (
          ActCensus.note "qfl.si_irrelevant_args";
          Debug.print ~id:None
          @@ lazy
               (sprintf
                  "[omega] stochastic invariant: arguments the solution does \
                   not depend on, fixed to 0 in the templates: %s"
                  (String.concat_map_list ~sep:"; " (Map.Poly.to_alist m)
                     ~f:(fun (y, xs) ->
                       Ident.name_of_tvar y ^ " "
                       ^ String.concat_map_list ~sep:"," xs ~f:(fun (x, _) ->
                             Ident.name_of_tvar x)))));
        m)
      else Map.Poly.empty
    in
    (* the guard cells: for a function whose body tests a condition on its
       arguments under a sampling binder, the first [si_guard_cells] distinct
       conditions on its arguments its body tests (anywhere), whose truth
       assignments are the cells of its template *)
    let max_cells = config.qfl.templates.omega_regular.si_guard_cells in
    let cell_conds =
      if max_cells <= 0 then Map.Poly.empty
      else
        Map.Poly.of_alist_exn
        @@ List.filter_map qfl.preds ~f:(fun (pred : QFL.Pred.t) ->
            if Option.is_some pred.cert || not (List.is_empty pred.annots)
            then None
            else
              let conds, sampled = arg_conds_of pred in
              if sampled then Some (pred.name, List.take conds max_cells)
              else None)
    in
    let cells_of name =
      match Map.Poly.find cell_conds name with
      | None -> []
      | Some conds ->
          List.fold_right conds ~init:[ [] ] ~f:(fun c cells ->
              List.concat_map cells ~f:(fun cell ->
                  [ (c, true) :: cell; (c, false) :: cell ]))
    in
    let zero_cells =
      if
        Map.Poly.is_empty cell_conds
        || not config.qfl.templates.omega_regular.si_zero_cells
      then Map.Poly.empty
      else zero_cells_of pvars qfl.preds cells_of
    in
    if not (Map.Poly.is_empty cell_conds) then (
      ActCensus.note "qfl.si_guard_cells";
      if Map.Poly.exists zero_cells ~f:(Fn.non List.is_empty) then
        ActCensus.note "qfl.si_zero_cells";
      Debug.print ~id:None
      @@ lazy
           (sprintf
              "[omega] stochastic invariant: templates split on the guard \
               cells %s; cells of value 0 (template -1): %s"
              (String.concat_map_list ~sep:"; " (Map.Poly.to_alist cell_conds)
                 ~f:(fun (y, cs) ->
                   Ident.name_of_tvar y ^ " "
                   ^ String.concat_map_list ~sep:"," cs ~f:Term.str_of))
              (String.concat_map_list ~sep:"; " (Map.Poly.to_alist zero_cells)
                 ~f:(fun (y, cells) ->
                   Ident.name_of_tvar y ^ " "
                   ^ String.concat_map_list ~sep:" | " cells
                       ~f:(fun cell -> Formula.str_of (cell_formula cell))))))
    ;
    let templ_paramss, templ_preds =
      List.unzip
      @@ List.map qfl.preds ~f:(fun pred ->
          match pred.cert with
          | Some cert -> (Map.Poly.empty, (pred.name, (pred.args, cert)))
          | None ->
          let t = config.qfl.templates.postfp in
          let template =
            match Map.Poly.find cell_conds pred.name with
            | Some conds ->
                let zeros =
                  Option.value ~default:[] (Map.Poly.find zero_cells pred.name)
                in
                cell_template ~term_degree:t.term_degree ~zeros pred.args conds
            | None ->
            Templ.gen_quant_template
              ~fixed_leaf:(fixed_leaf_of t pred.args)
              ~num_conds:t.num_conds
              ~use_orig_ite:t.use_orig_ite
              ~lift_arith_ites:t.lift_arith_ites
              ~annot_branches_follow_ite:t.annot_branches_follow_ite
              ~cond_branches_follow_ite:t.cond_branches_follow_ite
              ~cond_degree:t.cond_degree ~term_degree:t.term_degree pred.args
              pred.body pred.annots
          in
          (* an argument the solution does not depend on is fixed to 0 in
             the template.  This only narrows the candidates, so a
             certificate found is still checked by both steps.  It loses no
             certificate of the templates built here: they are affine in
             the argument on cells cut by conditions that do not read it, so
             the argument ranges over all values in each cell, and a
             non-zero coefficient would put [l > 1] inside [{l >= 0}].  (An
             arbitrary certificate can be lost: a caller may pass a draw [r]
             into such a position; [Y y = 1], [X = unif r. Y r],
             [l_Y y = min(y, 1)], [l_X = 1/2] is a certificate, and [y]
             fixed to 0 breaks it.)  The gain: an application under an integral whose successor state
             carries the integration variable only in such an argument then
             has a sign test without it, which the exact integration needs *)
          let quant_pred =
            match Map.Poly.find irrelevant pred.name with
            | None -> template.quant_pred
            | Some xs ->
                Term.subst
                  (Map.Poly.of_alist_exn
                  @@ List.filter_map xs ~f:(fun (x, s) ->
                         match s with
                         | T_real.SReal -> Some (x, T_real.rzero ())
                         | T_int.SInt -> Some (x, T_int.zero ())
                         | _ -> None))
                  template.quant_pred
          in
          (template.templ_params, (pred.name, (pred.args, quant_pred))))
    in
    List.iter qfl.preds ~f:(fun pred ->
        Option.iter pred.cert ~f:(fun cert ->
            Debug.print ~id:None
            @@ lazy
                 (sprintf "[omega] the certificate supplied for %s, checked: %s"
                    (Ident.name_of_tvar pred.name)
                    (Term.str_of cert))));
    let l_sub = Map.Poly.of_alist_exn templ_preds in
    let l_at name args =
      let params, body = Map.Poly.find_exn l_sub name in
      Term.subst
        (Map.Poly.of_alist_exn
        @@ List.map2_exn params args ~f:(fun (x, _) t -> (x, t)))
        body
    in
    let args_of (pred : QFL.Pred.t) =
      List.map pred.args ~f:(fun (x, s) -> Term.mk_var x s)
    in
    (* every application [Y t] read as [max(l_Y t, 0)] *)
    let rec plus t =
      match t with
      | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y ->
          let v = l_at y args in
          T_bool.ifte (Formula.geq v (T_real.rzero ())) v (T_real.rzero ())
      | Term.Var (y, _, _) when Set.mem pvars y ->
          let v = l_at y [] in
          T_bool.ifte (Formula.geq v (T_real.rzero ())) v (T_real.rzero ())
      | Term.FunApp (sym, args, info) ->
          Term.mk_fsym_app ~info sym (List.map args ~f:plus)
      | t -> t
    in
    let goal =
      let at = l_at query.name query.args in
      let goal =
        if query.strict then Formula.gt at (T_real.mk_real b)
        else Formula.geq at (T_real.mk_real b)
      in
      match query.left with Some left -> Formula.mk_imply left goal | None -> goal
    in
    (* [plus_in_cell cell t]: [plus t] at the states of [cell] (a cell of the
       function whose body [t] is, over its own arguments), with every
       conditional whose condition the cell decides replaced by its branch:
       in the body, and in each template [l_Y t] read at an application.  A
       condition is decided when it is, as a term, one of the cell's
       conditions and none of its variables is rebound on the way down (a
       [let] or a sampling binder), or when it is closed and simplifies to a
       constant.  Exact: at a state of the cell the result has the value
       [plus t] has.  Why: the condition of a function split into cells read
       every cell template of the callee under every cell of its own, and
       the cases multiplied past what the exact elimination reads (more than
       4096 on a three-function server loop); decided per cell, each
       template collapses to the one cell its arguments are in. *)
    let plus_in_cell cell =
      let decide shadow c =
        let fvs = Term.fvs_of c in
        if not (Set.is_empty (Set.inter fvs shadow)) then None
        else
          match
            List.find_map cell ~f:(fun (c', b) ->
                if String.equal (Term.str_of c) (Term.str_of c') then Some b
                else None)
          with
          | Some b -> Some b
          | None when Set.is_empty fvs ->
              let c = Evaluator.simplify_term c in
              if T_bool.is_true c then Some true
              else if T_bool.is_false c then Some false
              else None
          | None -> None
      in
      let rec dec shadow t =
        match QFL.Moments.let_sample t with
        | Some (z, _, _) ->
            QFL.Moments.map_sample_body t ~f:(dec (Set.add shadow z))
        | None -> (
            match t with
            | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) -> (
                match decide shadow c with
                | Some true -> dec shadow a
                | Some false -> dec shadow b
                | None ->
                    Term.mk_fsym_app ~info T_bool.IfThenElse
                      [ c; dec shadow a; dec shadow b ])
            | Term.FunApp ((T_bool.Formula _ | T_array.ALambda _), _, _) ->
                plus t
            | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y ->
                let v = dec shadow (l_at y args) in
                T_bool.ifte (Formula.geq v (T_real.rzero ())) v (T_real.rzero ())
            | Term.Var (y, _, _) when Set.mem pvars y ->
                let v = dec shadow (l_at y []) in
                T_bool.ifte (Formula.geq v (T_real.rzero ())) v (T_real.rzero ())
            | Term.FunApp (sym, ts, info) ->
                Term.mk_fsym_app ~info sym (List.map ts ~f:(dec shadow))
            | Term.LetTerm (x, s, def, body, _) ->
                Term.mk_let_term x s (dec shadow def)
                  (dec (Set.add shadow x) body)
            | t -> t)
      in
      dec Set.Poly.empty
    in
    (* the conditions of step 1 on [pred], each under the antecedents [ants]
       (conjunctions over [pred.args]); a function split into cells is asked
       them cell by cell, under the cell's formula, with the conditions the
       cell decides decided ([plus_in_cell]): the cells cover every state, so
       the conditions are the same *)
    let postfp_constrs ants (pred : QFL.Pred.t) =
      let l = l_at pred.name (args_of pred) in
      let cases =
        match cells_of pred.name with
        | [] -> [ ([], l, plus pred.body) ]
        | cells ->
            List.map cells ~f:(fun cell ->
                let dec = plus_in_cell cell in
                ([ cell_formula cell ], dec l, dec pred.body))
      in
      List.concat_map ants ~f:(fun ant ->
          List.concat_map cases ~f:(fun (cf, l, body) ->
              let ant =
                Formula.and_of (ant @ cf @ [ Formula.geq l (T_real.rzero ()) ])
              in
              [
                Formula.mk_imply ant (Formula.leq l (T_real.rone ()));
                Formula.mk_imply ant (Formula.leq l body);
              ]))
    in
    let constrs =
      List.concat_map qfl.preds ~f:(postfp_constrs [ [] ]) @ [ goal ]
    in
    let templ_params =
      Map.force_merge_list templ_paramss
    in
    (* [solve]: [solve_constrs], or, when every [l] is supplied (no unknown),
       a validity check of each condition *)
    let solve templ_params constrs =
      if not (Map.Poly.is_empty templ_params) then
        solve_constrs templ_params constrs
      else if
        List.for_all (integrate_all constrs) ~f:(fun phi ->
            let holds =
              try
                Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
                  (LogicOld.get_fenv ()) phi
              with exn_ when not (Timer.is_async exn_) -> false
            in
            if not holds then
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "[omega] the certificate fails the condition %s (not \
                       proved valid)"
                      (Formula.str_of phi));
            holds)
      then Ok (Some Map.Poly.empty)
      else Ok None
    in
    let two_step () =
      Debug.print ~id:None
      @@ lazy
           (sprintf "[omega] step 1, the post-fixed point l:\n%s"
              (String.concat_map_list ~sep:"\n" constrs ~f:Formula.str_of));
      match solve templ_params constrs with
      | Ok (Some model) -> (
          let tsub =
            Logic.ExtTerm.to_old_subst Map.Poly.empty Map.Poly.empty model
          in
          let l_of pred =
            Evaluator.simplify_term @@ Term.subst tsub
            @@ l_at pred.QFL.Pred.name (args_of pred)
          in
          let restricted =
            List.map qfl.preds ~f:(fun pred ->
                match QFL.UnitInterval.diff_body pvars pred.body with
                | Error r -> Common.Refusal.refuse "%s" r
                | Ok d ->
                    {
                      pred with
                      body =
                        T_bool.ifte
                          (Formula.geq (l_of pred) (T_real.rzero ()))
                          d (T_real.rzero ());
                    })
          in
          let restricted = QFL.Problem.make restricted qfl.query in
          Debug.print ~id:None
          @@ lazy
               (sprintf "[omega] step 2, progress measures on:\n%s"
                  (QFL.Problem.str_of restricted));
          match
            synthesize_omega_regular_supermartingale ?init_guard:query.left
              restricted
              (Some (query.name, query.args), fst exists_, snd exists_)
          with
          | Some _ -> true
          | None -> false)
      | Ok None -> false
      | Error e ->
          Debug.print ~id:None
          @@ lazy ("[omega] step 1 failed: " ^ Error.to_string_hum e);
          false
    in
    let joint () =
      (* an application outside an integral read as 0 off its region *)
      let rec guard t =
        match QFL.Moments.let_sample t with
        | Some _ -> t
        | None -> (
            match t with
            | Term.FunApp (FVar (Ident.Tvar "unif", _, _), _, _) -> t
            | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y ->
                T_bool.ifte
                  (Formula.geq (l_at y args) (T_real.rzero ()))
                  t (T_real.rzero ())
            | Term.Var (y, _, _) when Set.mem pvars y ->
                T_bool.ifte
                  (Formula.geq (l_at y []) (T_real.rzero ()))
                  t (T_real.rzero ())
            | Term.FunApp (sym, args, info) ->
                Term.mk_fsym_app ~info sym (List.map args ~f:guard)
            | t -> t)
      in
      let restricted =
        List.map qfl.preds ~f:(fun pred ->
            match QFL.UnitInterval.diff_body pvars pred.body with
            | Error r -> Common.Refusal.refuse "%s" r
            | Ok d ->
                {
                  pred with
                  body = guard d;
                  arg_constrs =
                    pred.arg_constrs
                    @ [
                        Formula.geq
                          (l_at pred.name (args_of pred))
                          (T_real.rzero ());
                      ];
                })
      in
      (* step 1's conditions, asked on each function's declared domain only:
         the equation is read there, and the synthesis keeps every run from
         the queried point inside the domains *)
      let constrs =
        List.concat_map qfl.preds ~f:(fun pred ->
            postfp_constrs
              (List.map (domain_disjuncts pred) ~f:(fun d -> [ d ]))
              pred)
        @ [ goal ]
      in
      let restricted = QFL.Problem.make restricted qfl.query in
      Debug.print ~id:None
      @@ lazy
           (sprintf
              "[omega] the joint search, post-fixed point conditions:\n%s\n\
               progress measures on:\n%s"
              (String.concat_map_list ~sep:"\n" constrs ~f:Formula.str_of)
              (QFL.Problem.str_of restricted));
      match
        synthesize_omega_regular_supermartingale ~shared:(templ_params, constrs)
          ?init_guard:query.left restricted
          (Some (query.name, query.args), fst exists_, snd exists_)
      with
      | Some _ -> true
      | None -> false
    in
    match search with
    | `Two_step -> two_step ()
    | `Joint ->
        Debug.print ~id:None @@ lazy "[omega] the joint search";
        joint ()

  (* [prove_ub_by_adm_clauses qfl query]: [Ok true] when the solver of
     [adm_solver] finds a solution of the clauses of [QFL.AdmClauses] for the
     bound query [query] (Park clauses for an upper bound, [translate_lower]'s
     for a lower bound), which proves it; [Ok false] when it finds none (which
     proves nothing); [Error] with the reason when the problem is outside the
     reduction or the solver's configuration cannot be read.

     The domains [requires] declares are read only when shown closed under
     the calls and holding at the query ([bound_domains_check]), as in the
     template route; otherwise the answer is [Error] with the reason, since
     a call then reads a value the system leaves undetermined.  [translate]
     and [translate_lower] put a domain into each clause's premise, so the
     clauses of a domain a call leaves never constrain the predicate there:
     a solution then bounds nothing at that call, and a wrong [valid]
     followed (an upper bound 1/2 accepted where the body's call leaves
     [x >= 0] and the value is 1). *)
  let prove_ub_by_adm_clauses (qfl : QFL.Problem.t) (query : QFL.Problem.check)
      =
    match bound_domains_check qfl query with
    | Error reason -> Error reason
    | Ok () -> (
    match
      match query.kind with
      | QFL.Problem.UB -> QFL.AdmClauses.translate qfl query
      | LB -> QFL.AdmClauses.translate_lower qfl query
    with
    | exception QFL.AdmClauses.Unsupported why -> Error why
    | tr -> (
        let pcsp = QFL.AdmClauses.to_pcsp tr in
        Debug.print ~id:None
        @@ lazy
             (sprintf "[adm clauses] %d clauses:\n%s" (List.length tr.clauses)
                (String.concat_map_list ~sep:"\n" tr.clauses ~f:Formula.str_of));
        let open Or_error.Monad_infix in
        match
          PCSPSolver.Config.load_ext_file
            (Common.Util.ExtFile.Filename config.qfl.adm_solver)
          >>= Common.Util.ExtFile.unwrap
          >>= fun cfg ->
          let module S = PCSPSolver.Solver.Make (struct
            let config = cfg
          end) in
          S.solve pcsp
        with
        | Ok (PCSP.Problem.Sat _, _) -> Ok true
        | Ok _ -> Ok false
        | Error e -> Error (Error.to_string_hum e)))

  (* [value_one_cannot_imply q b]: whether the bound [b] of [q] lies where
     the value 1 of the system (a lower bound) or of its dual (an upper
     bound) does not imply it; the almost-sure route below is asked only
     outside, where it does: a non-strict lower bound [b <= 1], a strict one
     [b < 1], a non-strict upper bound [b >= 0], a strict one [b > 0].  On a
     [0,1]-valued system those outside bounds are refuted by the range
     alone, which [check_bounds_by_almost_sure] decides before asking. *)
  (* [value_one_lower_bound q]: [q] is the non-strict lower bound [F t >= 1]
     with the bound a constant, read off the query alone.  On a
     [0,1]-valued system it holds exactly when the value of [F] at every
     instance of [t] is 1, which is almost sure termination when [F] is a
     termination probability, and it is the bound that the almost-sure
     procedure's progress measures prove without a stochastic invariant. *)
  let value_one_lower_bound (q : QFL.Problem.check) =
    Stdlib.(q.kind = QFL.Problem.LB)
    && (not q.strict)
    &&
    match QFL.UnitInterval.const_of q.bound with
    | Some b -> Q.equal b Q.one
    | None -> false

  let value_one_cannot_imply (q : QFL.Problem.check) b =
    match q.kind with
    | QFL.Problem.LB -> if q.strict then Q.(geq b one) else Q.(gt b one)
    | UB -> if q.strict then Q.(leq b zero) else Q.(lt b zero)

  (* [prove_by_almost_sure qfl q]: a certificate for the bound query [q] on
     the [0,1]-valued system [qfl], by the value 1 of the system (a lower
     bound) or of its dual (an upper bound), and failing that by a
     post-fixed point on a stochastic invariant.  [false] when the bound is
     not a constant, when [value_one_cannot_imply] it, and on a refusal,
     whose reason the first refusal leaves in [refused] when given.  The
     query's existential parameters ([q.eparams], constrained by [q.econstr])
     are unknowns of the synthesis, chosen once for every instance of the
     universal ones; a certificate then proves the existential query.
     ASSUMES [QFL.UnitInterval.check qfl] holds. *)
  let prove_by_almost_sure (qfl : QFL.Problem.t) ?(joint = false) ?refused
      (q : QFL.Problem.check) =
    match QFL.UnitInterval.const_of q.bound with
    | None -> false
    | Some b when value_one_cannot_imply q b -> false
    | Some b -> (
      let lower = Stdlib.(q.kind = QFL.Problem.LB) in
      let target =
        if lower then Ok qfl
        else
          Result.map (QFL.UnitInterval.dual_problem qfl) ~f:(fun d ->
              { d with query = qfl.query })
      in
      match Result.bind target ~f:QFL.UnitInterval.to_mass_one with
      | Error why ->
          Debug.print ~id:None @@ lazy ("[omega] " ^ why);
          false
      | Ok target -> (
          (* the queried application, its free variables (the query's
             parameters) universally quantified in every obligation
             that mentions them *)
          let init = Some (q.name, q.args) in
          Debug.print ~id:None
          @@ lazy
               (sprintf "[omega] %s bound %s %s: value 1 of the %s:\n%s"
                  (if lower then "lower" else "upper")
                  (if q.strict then "strict" else "non-strict")
                  (Q.to_string b)
                  (if lower then "system" else "dual system")
                  (QFL.Problem.str_of target));
          let quantitative () =
            let target_query, target_b =
              if lower then (q, b)
              else ({ q with kind = QFL.Problem.LB }, Q.sub Q.one b)
            in
            match
              if lower then Ok qfl else QFL.UnitInterval.dual_problem qfl
            with
            | Error _ -> false
            | Ok source ->
                prove_lower_by_stochastic_invariant
                  ~search:(if joint then `Joint else `Two_step)
                  source target_query target_b
          in
          (* only the value-1 synthesis's refusal is recorded: it is the
             procedure that decides the bound when the value is 1, and its
             refusal (an integral it cannot take) is the answer when nothing
             else settles the query.  The stochastic-invariant step is an
             extra attempt whose refusal (an integrand guarded by its own
             template) says only that it does not apply, so it reads as a
             failure, as before. *)
          let note_refusal why =
            Debug.print ~id:None @@ lazy ("[omega] refused: " ^ why);
            Option.iter refused ~f:(fun r ->
                if Option.is_none !r then r := Some why)
          in
          let quantitative () =
            config.qfl.templates.omega_regular.stochastic_invariant_step
            &&
            try quantitative ()
            with Common.Refusal.Refused why ->
              Debug.print ~id:None
              @@ lazy ("[omega] the stochastic invariant refused: " ^ why);
              false
          in
          (* [every_state]: the query asks every state of its function
             ([forall xs. pre => F xs >= b] with [xs] distinct variables,
             [pre] absent or inside [F]'s declared domain).  A certificate of the value 1 at every state of
             every equation then proves it, and needs no invariant (no
             initial call, as the hierarchy paper's Theorem 5.10 asks "for
             any initial state"), so that linear problem is tried before the
             one with invariant templates, which is bilinear; it fails where
             some equation the function does not reach has a state of value
             below 1, and the attempt with the invariant follows. *)
          let every_state =
            (not (List.is_empty q.params))
            && List.length q.args = List.length q.params
            && List.for_all2_exn q.args q.params ~f:(fun t (x, _) ->
                   match t with
                   | Term.Var (y, _, _) -> Ident.tvar_equal x y
                   | _ -> false)
            &&
            (* the every-state certificate speaks of the states of the
               function's declared domain ([requires]), so the query's
               states must lie inside it: no domain and no precondition, or
               a precondition that implies the domain *)
            match
              List.find qfl.preds ~f:(fun (p : QFL.Pred.t) ->
                  Ident.tvar_equal p.name q.name)
            with
            | None -> false
            | Some pred -> (
                let domain =
                  Formula.and_of
                  @@ List.map pred.arg_constrs
                       ~f:
                         (Formula.subst
                            (Map.Poly.of_alist_exn
                            @@ List.map2_exn pred.args q.args ~f:(fun (x, _) t ->
                                   (x, t))))
                in
                match q.left with
                | None -> List.is_empty pred.arg_constrs
                | Some pre -> (
                    try
                      Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
                        (LogicOld.get_fenv ())
                        (Formula.mk_imply pre domain)
                    with exn_ when not (Timer.is_async exn_) -> false))
          in
          let everywhere () =
            every_state
            && (Debug.print ~id:None
                @@ lazy "[omega] every state of every equation first";
                Option.is_some
                @@ synthesize_omega_regular_supermartingale target
                     (None, fst (exists_of q), snd (exists_of q)))
          in
          (* A query that asks every state of its function with no
             precondition and a bound [b >= 0] of the system it reads (the
             system for a lower bound, the dual with [1 - b] for an upper
             one).  Its goal [l >= b] at every state puts every state of the
             QUERIED function in the region [{l >= 0}], but not the states of
             the functions it reaches: a rejecting loop reached after a draw
             (a least fixpoint of value 0, or after the substitution of
             functions of known solution a constant 0) stays outside the
             region, and leaving the region reads as 0.  So the step can
             prove bounds strictly between 0 and 1 there, which no value-1
             certificate can.  It is tried only when the queried function's
             solution depends on none of its arguments ([irrelevant_args] of
             the system the step reads), so that the query asks one value,
             at the queried point: a race won with probability 0.4 by a
             program that assigns its variables before reading them.  On a
             function of its state (a walk) the step's post-fixed point
             problem is bilinear, and solves there did not return within a
             minute (a walk with three guarded branches; an integer walk
             whose query is refuted nowhere, decided [unknown] in seconds
             without the step), so it is not tried there, nor anywhere with
             [si_every_state] off. *)
          let at_queried_point () =
            let source =
              if lower then Ok qfl else QFL.UnitInterval.dual_problem qfl
            in
            match source with
            | Error _ -> false
            | Ok source -> (
                let source =
                  if config.qfl.templates.omega_regular.si_constant_functions
                  then fst (eliminate_known source)
                  else source
                in
                match
                  List.find source.preds ~f:(fun (p : QFL.Pred.t) ->
                      Ident.tvar_equal p.name q.name)
                with
                | None -> false
                | Some pred -> (
                    match
                      Map.Poly.find (irrelevant_args source.preds) q.name
                    with
                    | None -> List.is_empty pred.args
                    | Some xs -> List.length xs = List.length pred.args))
          in
          let quantitative () =
            let target_b = if lower then b else Q.sub Q.one b in
            let every_state_no_pre =
              every_state && Option.is_none q.left && Q.(geq target_b zero)
            in
            if every_state_no_pre then ActCensus.note "qfl.si_every_state";
            if
              every_state_no_pre
              && not
                   (config.qfl.templates.omega_regular.si_every_state
                   && at_queried_point ())
            then (
              Debug.print ~id:None
              @@ lazy
                   "[omega] the stochastic invariant is not tried: the query \
                    asks every state with no precondition, of a function \
                    whose solution depends on its arguments (or \
                    si_every_state is off)";
              false)
            else (
              if every_state_no_pre then
                ActCensus.note "qfl.si_every_state.at_point";
              let proved = quantitative () in
              if proved && every_state_no_pre then
                ActCensus.note "qfl.si_every_state.proved";
              proved)
          in
          if joint then quantitative ()
          else
            match
              if everywhere () then Some ()
              else
                Option.map ~f:(Fn.const ())
                @@ synthesize_omega_regular_supermartingale ?init_guard:q.left
                     target
                     (init, fst (exists_of q), snd (exists_of q))
            with
            | Some _ -> true
            | None -> quantitative ()
            | exception Common.Refusal.Refused why ->
                note_refusal why;
                false))

  (* [negation_of_query query]: the bound query whose relation is the
     complement of [query]'s, over the same parameters and precondition:
     [X t >= b] becomes [X t < b] and [X t > b] becomes [X t <= b], and
     dually for upper bounds.  Existential parameters become universal ones,
     their constraint a conjunct of the precondition: the negation of
     [exists p. psi /\ forall x. pre => X t R b] is
     [forall p. psi => exists x. pre /\ not (X t R b)], which
     [forall p x. psi /\ pre => not (X t R b)] implies whenever every [p]
     satisfying [psi] has an [x] satisfying [pre]; [refute_by_negation] asks
     that condition before reporting a refutation. *)
  let negation_of_query (query : QFL.Problem.check) =
    {
      query with
      kind = (match query.kind with QFL.Problem.LB -> QFL.Problem.UB | UB -> LB);
      strict = not query.strict;
      eparams = [];
      econstr = Formula.mk_true ();
      params = query.eparams @ query.params;
      left =
        (if Formula.is_true query.econstr then query.left
         else
           Some
             (match query.left with
             | None -> query.econstr
             | Some left -> Formula.mk_and query.econstr left));
    }

  (* [precondition_has_instance query]: Z3 finds a model of the query's
     precondition (over the parameters' sorts as written, so [query] must be
     the query as read, before any relaxation from the integers to the
     reals); [false] on [unknown], which only withholds a refutation *)
  let precondition_has_instance (query : QFL.Problem.check) =
    match query.left with
    | None -> true
    | Some left -> (
        try
          Z3Smt.Z3interface.is_sat ~id:None ~timeout:(Some 5000)
            (LogicOld.get_fenv ()) left
        with exn_ when not (Timer.is_async exn_) -> false)

  (* [precondition_instances query n]: up to [n] distinct instances of the
     query's parameters satisfying its precondition, each checked by
     evaluation (a parameter the model leaves free is read as 0); [[]]
     without a precondition or without parameters.  [query] is the query as
     read, as for [precondition_has_instance]. *)
  let precondition_instances (query : QFL.Problem.check) n =
    match query.left with
    | None -> []
    | Some _ when List.is_empty query.params -> []
    | Some left ->
        let rec go acc blocked k =
          if k = 0 then List.rev acc
          else
            match
              try
                Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000)
                  (LogicOld.get_fenv ()) (left :: blocked)
              with exn_ when not (Timer.is_async exn_) ->
                `Unknown (Exn.to_string exn_)
            with
            | `Sat model ->
                let point =
                  List.map query.params ~f:(fun (x, srt) ->
                      ( x,
                        match LogicOld.model_find model (x, srt) with
                        | Some (Some t) -> t
                        | _ ->
                            if Term.is_int_sort srt then T_int.zero ()
                            else T_real.rzero () ))
                in
                let sub = Map.Poly.of_alist_exn point in
                let holds =
                  try Evaluator.eval (Formula.subst sub left)
                  with exn_ when not (Timer.is_async exn_) -> false
                in
                let block =
                  Formula.mk_neg @@ Formula.and_of
                  @@ List.map point ~f:(fun (x, t) ->
                         Formula.eq (Term.mk_var x (Term.sort_of t)) t)
                in
                go
                  (if holds then point :: acc else acc)
                  (block :: blocked) (k - 1)
            | _ -> List.rev acc
        in
        go [] [] n

  (* [small_instances query n]: up to [n] instances of the query's
     parameters whose coordinates are the integers -2..2, satisfying its
     precondition by evaluation, in an order fixed by the query alone: by the
     largest absolute coordinate, then lexicographically in the parameters'
     order with each coordinate's values ordered 0, 1, -1, 2, -2.  [[]] without
     a precondition or parameters, with a parameter that is neither integer
     nor real, or with more than five parameters (at most 5^5 points are
     evaluated).  [query] is the query as read, as for
     [precondition_instances].

     Why: the instances [precondition_instances] gives are whatever models Z3
     returns, and which of the equally valid models comes back depends on the
     solver context's history and on the fresh names drawn before the call,
     not on the query.  A bound false only at some instances is refuted only
     when an instance tried lies where it fails, so with Z3's models alone the
     verdict depended on the build: on a loop that diverges from the states
     with [x >= n + 1] under the precondition [x > n], one build's second
     model was [x = 0, n = -1] (refuted) and another's [x = 0, n = -1/2]
     (not).  These points are tried first and depend on nothing but the
     query; Z3's models still follow, so no instance tried before is
     dropped. *)
  let small_instances (query : QFL.Problem.check) n =
    match query.left with
    | None -> []
    | Some _ when List.is_empty query.params -> []
    | Some _
      when List.length query.params > 5
           || List.exists query.params ~f:(fun (_, s) ->
                  not (Term.is_int_sort s || Term.is_real_sort s)) ->
        []
    | Some left ->
        let values = [ 0; 1; -1; 2; -2 ] in
        let points =
          List.fold_right query.params ~init:[ [] ] ~f:(fun _ rest ->
              List.concat_map values ~f:(fun v ->
                  List.map rest ~f:(fun vs -> v :: vs)))
          |> List.stable_sort ~compare:(fun a b ->
                 let m vs =
                   List.fold vs ~init:0 ~f:(fun acc v -> max acc (abs v))
                 in
                 Int.compare (m a) (m b))
        in
        let holds point =
          let sub = Map.Poly.of_alist_exn point in
          try Evaluator.eval (Formula.subst sub left)
          with exn_ when not (Timer.is_async exn_) -> false
        in
        let rec take acc k = function
          | [] -> List.rev acc
          | _ when k = 0 -> List.rev acc
          | vs :: rest ->
              let point =
                List.map2_exn query.params vs ~f:(fun (x, srt) v ->
                    ( x,
                      if Term.is_int_sort srt then T_int.mk_int (Z.of_int v)
                      else T_real.mk_real (Q.of_int v) ))
              in
              if holds point then take (point :: acc) (k - 1) rest
              else take acc k rest
        in
        take [] n points

  (* [refute_by_negation ~prove ~as_read query]: [Some why] when the bound
     query [query] is refuted by proving its negation with [prove], [None]
     otherwise.  [as_read] is the same query before any relaxation from the
     integers to the reals (the instances of its precondition are sought
     over the sorts as written); [query] is what [prove]'s procedure reads.

     Why it refutes.  [query] states [forall params. left => X t R b].  A
     proof of the negation under the same precondition, [forall params.
     left => not (X t R b)], refutes it when [left] has an instance (over an
     empty one both hold vacuously).  A bound false at only some instances
     is refuted by the negation proved at one of them (no parameters, no
     precondition left); the instances tried are the precondition's points
     with small integer coordinates in a fixed order ([small_instances]),
     then the first models Z3 gives of it, so this finds a refutation only
     when the bound fails at such a point.  An instance's value is cast to the sort the
     relaxed query gives its parameter.

     With existential parameters [p] ([negation_of_query]: they become
     universal, their constraint [psi] joins the precondition), the proof of
     the negation refutes the query when every [p] satisfying [psi] has an
     instance of the precondition [pre]; this is asked only of a [pre] that
     does not mention [p], where it is [pre]'s satisfiability (no [p] at all
     satisfying [psi] makes the existential query false outright).  A [pre]
     that mentions [p] withholds the refutation.  The negation at an instance
     [x0] of [pre] keeps [p] universal under [psi]. *)
  let refute_by_negation ~prove ~(as_read : QFL.Problem.check)
      (query : QFL.Problem.check) =
    let negation = negation_of_query query in
    let pre_mentions_eparams =
      match as_read.left with
      | None -> false
      | Some left ->
          Set.exists (Formula.tvs_of left) ~f:(fun x ->
              List.Assoc.mem ~equal:Ident.tvar_equal as_read.eparams x)
    in
    if pre_mentions_eparams then None
    else if
      precondition_has_instance as_read
      && (let p = prove negation in
          PCSatCommon.ForkedQuery.race_log
            (sprintf "refute whole-precondition proved=%b" p);
          p)
    then Some "the negation of the bound was proved"
    else
      let small = small_instances as_read 2 in
      let key point =
        String.concat_map_list ~sep:"," point ~f:(fun (x, t) ->
            Ident.name_of_tvar x ^ "=" ^ Term.str_of t)
      in
      let seen = Set.Poly.of_list (List.map small ~f:key) in
      let from_z3 =
        List.filter (precondition_instances as_read 2) ~f:(fun point ->
            not (Set.mem seen (key point)))
      in
      List.find_map (small @ from_z3) ~f:(fun point ->
          let sub =
            Map.Poly.of_alist_exn
            @@ List.map point ~f:(fun (x, t) ->
                   match
                     List.Assoc.find query.params ~equal:Ident.tvar_equal x
                   with
                   | Some s
                     when Term.is_real_sort s
                          && Term.is_int_sort (Term.sort_of t) ->
                       (x, T_irb.mk_int_to_real t)
                   | _ -> (x, t))
          in
          let at =
            {
              negation with
              params = query.eparams;
              left =
                (if Formula.is_true query.econstr then None
                 else Some query.econstr);
              args = List.map negation.args ~f:(Term.subst sub);
              bound = Term.subst sub negation.bound;
            }
          in
          let proved = prove at in
          PCSatCommon.ForkedQuery.race_log
            (sprintf "refute instance %s proved=%b"
               (String.concat_map_list ~sep:", " point ~f:(fun (x, t) ->
                    Ident.name_of_tvar x ^ " = " ^ Term.str_of t))
               proved);
          if proved then
            Some
              ("the negation of the bound was proved at an instance of the \
                precondition: "
              ^ String.concat_map_list ~sep:", " point ~f:(fun (x, t) ->
                    Ident.name_of_tvar x ^ " = " ^ Term.str_of t))
          else None)

  (* [negation_raced ()]: [config.qfl.negation_schedule] races a bound's
     attempt against its negation's, and a copy can be forked now (OCaml
     refuses to fork while another domain runs: a race whose copies cannot
     start would answer nothing where the sequence answers, so the sequence
     is run instead) *)
  let negation_raced () =
    (match config.qfl.negation_schedule with
    | Bound_then_negation -> false
    | Bound_and_negation_raced -> true)
    && not (Common.Util.Task.other_domains_live ())

  (* [race_bound_and_negation ~decisive ~bound ~negation]: [bound ()] and
     [negation ()] at once, each in a forked copy of this process
     ([PCSatCommon.ForkedQuery.race_all], position 0 the bound, 1 the
     negation): [`First (k, v)] for the first value [v] with [decisive v],
     the other copy then killed with its descendants (an external solver it
     runs included); [`None_decisive got] when neither decides, [got.(k)] the
     value the [k]-th copy sent back, [None] for one that died or raised.

     Why the race decides nothing the sequence does not.  Each copy computes
     exactly what the sequence computes for its side, from the state the
     sequence would start that side from (the process as it stood before the
     bound's attempt; the negation's attempt never reads what the bound's
     left behind, only its verdict, which decides only whether it runs), so a
     decisive value is a certificate the sequence could have found; which of
     two certificates is found first decides only the time.  The bound's
     [valid] and the negation's proof cannot both exist (soundness of either
     procedure), so the order of arrival never changes a verdict.

     Contract.  [bound] and [negation] return plain data ([Marshal]: no value
     of an extensible variant, no exception), print no verdict line (stdout
     is shared with the copies), and are called in a copy whose changes to
     this process's state are lost.  No wall-clock budget of its own: the
     run's limit ends this process, and the copies die with it. *)
  (* [?bound_fixed]: a second attempt at the bound, raced as a third copy
     after the negation's (position 2); the same procedure as [bound] with
     another choice of checked models ([fixed_multipliers_race]), so a
     decisive value of it is a certificate the sequence could have found
     too, and the argument above carries over. *)
  (* With [?bound_fixed], the bound's copy and the third are a leader and
     its shadow ([PolyQEnt.Solver.race_shadow]): the third takes each
     native PQE call's answer from the bound's copy, through a scratch
     directory, until its own fixed-multiplier stage answers a call, so it
     spends no solver time where no call has a multiplier to fix.  The
     shadow follows only when the bound's copy was forked (its process id,
     recorded in this process before the third copy is forked, is
     inherited by it); a third copy asked after the race reads the records
     the finished bound's copy left. *)
  (* the copies' names, by position, on every line they write to standard
     error ([PCSatCommon.ForkedQuery.race_all]'s [names]): the copies share
     this process's standard error, and a line of the negation's attempt
     read as the bound's says the opposite of what happened *)
  let race_copy_names = [ "bound"; "negation" ]

  (* [?on_only]: passed to [PCSatCommon.ForkedQuery.race_all] as it is *)
  let race_bound_and_negation ?bound_fixed ?on_only ~decisive ~bound ~negation
      () =
    Common.PhaseTime.with_phase "qfl-negation-race" (fun () ->
        match bound_fixed with
        | None ->
            PCSatCommon.ForkedQuery.race_all ~tree:true ~ms:(86_400 * 1000)
              ?on_only ~names:race_copy_names ~decisive [ bound; negation ]
        | Some bound_fixed ->
            let dir =
              Core_unix.mkdtemp
                (Filename.concat (Filename.temp_dir_name)
                   (sprintf "coar_qfl_shadow_p%d_"
                      (Pid.to_int (Core_unix.getpid ()))))
            in
            let leader_pid = ref None in
            let in_role role f () =
              PolyQEnt.Solver.race_shadow :=
                Option.map role ~f:(fun role ->
                    PolyQEnt.Solver.
                      {
                        dir;
                        role;
                        next = 0;
                        following =
                          (match role with Leader -> false | Shadow _ -> true);
                      });
              Exn.protect ~f ~finally:(fun () ->
                  Option.iter !PolyQEnt.Solver.race_shadow ~f:(fun s ->
                      match s.role with
                      | PolyQEnt.Solver.Leader -> PolyQEnt.Solver.shadow_end s
                      | Shadow _ -> ());
                  PolyQEnt.Solver.race_shadow := None)
            in
            Exn.protect
              ~finally:(fun () ->
                (try
                   Array.iter (Stdlib.Sys.readdir dir) ~f:(fun e ->
                       Core_unix.unlink (Filename.concat dir e));
                   Core_unix.rmdir dir
                 with exn_ when not (Timer.is_async exn_) -> ()))
              ~f:(fun () ->
                PCSatCommon.ForkedQuery.race_all ~tree:true ?on_only
                  ~on_start:(fun k pid -> if k = 0 then leader_pid := Some pid)
                  ~names:(race_copy_names @ [ "bound-fixed" ])
                  ~ms:(86_400 * 1000) ~decisive
                  [
                    in_role (Some PolyQEnt.Solver.Leader) bound;
                    negation;
                    (fun () ->
                      in_role
                        (Option.map !leader_pid ~f:(fun leader_pid ->
                             PolyQEnt.Solver.Shadow { leader_pid }))
                        bound_fixed ());
                  ]))

  (* [check_ub_by_adm_clauses ~print_sol ~as_read ?fallback (sols,
     pareto_cache) qfl query]: the bound query [query] by the admissible
     clauses of [QFL.AdmClauses] ([prove_ub_by_adm_clauses]): [valid] when
     they have a solution.  With [config.qfl.adm_refute_by_negation], an upper
     bound left unsettled is refuted by the same clause route on its negation
     ([refute_by_negation]): [X t <= b] becomes [X t > b] and [X t < b]
     becomes [X t >= b], lower bounds, which [QFL.AdmClauses.translate_lower]
     states as a liberal admissible post-fixed point with a ranking on a
     stochastic invariant.  The two attempts follow
     [config.qfl.negation_schedule] (in sequence, or raced in two forked
     copies when [negation_raced]); one verdict line is printed.  Otherwise,
     an unsettled answer goes to [fallback] when there is one, or is printed
     as [unknown].

     Soundness of [invalid].  [translate_lower] answers a solution only for a
     [0,1]-valued system with fixpoints of one kind, and a solution proves
     [forall params. left => X t > b] (resp. [>= b]): the solution's
     lower-bound sets are admissible over [[0, 1]] with the opposite order,
     so each contains its infimum [L], which is a post-fixed point below the
     least solution (the ranking makes the least and greatest
     [[0,1]]-valued solutions of the restricted system coincide), and the
     strict goal read at the infimum gives [L(t) > b].  That refutes the
     query once [left] has an instance, which [refute_by_negation] checks
     first.  A failed or refused attempt on the negation only withholds the
     refutation. *)
  let check_ub_by_adm_clauses ~print_sol ~as_read ?fallback
      (sols, pareto_cache) qfl (query : QFL.Problem.check) =
    Timer.start ();
    let bound () =
      match prove_ub_by_adm_clauses qfl query with
      | Ok true -> (Verdict.Valid, "")
      | Ok false -> (Verdict.Unknown, "no solution found for the clauses")
      | Error why -> (Verdict.Unknown, why)
    in
    let refuting =
      config.qfl.adm_refute_by_negation
      && match query.kind with QFL.Problem.UB -> true | LB -> false
    in
    let prove (q : QFL.Problem.check) =
      Debug.print ~id:None
      @@ lazy
           (sprintf "[adm clauses] the negation: %s"
              (QFL.Problem.str_of { qfl with query = Check q }));
      try
        match prove_ub_by_adm_clauses qfl q with
        | Ok true -> true
        | Ok false -> false
        | Error why ->
            Debug.print ~id:None
            @@ lazy ("[adm clauses] the negation is not stated: " ^ why);
            false
      with exn_ when not (Timer.is_async exn_) ->
        Debug.print ~id:None
        @@ lazy ("[adm clauses] the negation's attempt failed: " ^ Exn.to_string exn_);
        false
    in
    let refuted why = (Verdict.Invalid, why) in
    let sol, why =
      if not refuting then bound ()
      else if negation_raced () then
        match
          race_bound_and_negation
            ~decisive:(function
              | `Bound (Verdict.Valid, _) -> true
              | `Bound _ -> false
              | `Negation why -> Option.is_some why)
            ~bound:(fun () ->
              let v, why = bound () in
              `Bound (v, why))
            ~negation:(fun () ->
              `Negation (refute_by_negation ~prove ~as_read query))
            ()
        with
        | `First (_, `Bound (v, why)) -> (v, why)
        | `First (_, `Negation why) ->
            refuted (Option.value why ~default:"the negation was proved")
        | `None_decisive got -> (
            match got.(0) with
            | Some (`Bound (v, why)) -> (v, why)
            | Some (`Negation _) | None ->
                (Verdict.Unknown, "the bound's attempt sent no answer"))
      else
        match bound () with
        | (Verdict.Valid, _) as r -> r
        | (_, why0) as r -> (
            match refute_by_negation ~prove ~as_read query with
            | Some why -> refuted why
            | None ->
                if String.is_empty why0 then r
                else (fst r, why0 ^ "; the negation was not proved either"))
    in
    match (sol, fallback) with
    | Verdict.Unknown, Some fallback ->
        Debug.print ~id:None
        @@ lazy ("[adm clauses] no answer (" ^ why ^ "); the template route follows");
        fallback ()
    | _ ->
    let time = Timer.stop () in
    Debug.print ~id:None
    @@ lazy
         (sprintf "[8. Solver result]\nresult: %s (admissible clauses)%s"
            (Verdict.str_of sol)
            (if String.is_empty why then "" else "\nreason: " ^ why));
    print_query_verdict ~print_sol ~top_level:true
      ~weakened:(weakened_by_earlier sols) sol (sprintf "%fs" time);
    Or_error.return (sols @ [ sol ], pareto_cache @ [ None ])

  (* [check_bounds_by_almost_sure]: a bound query on a [0,1]-valued system
     that defines a greatest fixpoint (an omega-regular property's system has
     them; the bound checker handles least fixpoints only).

     What it proves.  A lower bound [b <= 1] holds where the value is 1, and an
     upper bound [b >= 0] where the dual's value is 1 (the dual reads each
     function as one minus itself, [QFL.UnitInterval]); the value 1 is proved
     by the almost-sure procedure's progress-measure supermartingales, after
     the system is rewritten to total mass one.  Without that rewrite a
     ranking argument on a body that leaks mass to a constant proves only that
     the run leaves, not that the value is 1.  Bounds outside [0, 1] are
     decided from the range alone.  Every other case is [unknown] here: a
     strictly quantitative bound needs the stochastic-invariant extension.

     The queried point.  The procedure is asked about the query's application,
     at every instance of its parameters satisfying the query's precondition,
     with the reachable states over-approximated by a synthesised invariant;
     asking about every state of every function instead is hopeless here,
     since the rejecting sink added by the rewrite has value 0.

     [as_read]: the query before its relaxation from the integers to the
     reals (default [query]); a refutation seeks the precondition's instances
     over its sorts, since a precondition with only real solutions has no
     instance on the integers.

     Refusals.  The procedure's templates and its normaliser are over the
     reals: a problem still mentioning an integer sort (its relaxation to the
     reals was not sound) is refused.  A refusal met while proving the bound
     itself (an integral the procedure cannot take, say) is re-raised when
     nothing settles the query, as the bound checker's own refusal is, so
     that it reads as a refusal and not as an [unknown]. *)
  (* [closed_form_verdict qfl q b]: the verdict of the bound query [q] (with
     the constant bound [b]) when, once the functions of known solution are
     substituted ([QFL.UnitInterval.eliminate_constant_functions], exact),
     the queried function's body applies no function: that body is then the
     function's solution, so the query is a formula of real arithmetic with
     its integrals in closed form ([integrate_all], exact), [Valid] when Z3
     proves it for every instance satisfying the precondition and [Invalid]
     when Z3 gives an instance satisfying the precondition where the bound
     fails.  A declared domain on the queried function is taken only with
     [si_closed_domains] and [bound_domains_check] proving the domains closed
     and the query's call inside its function's domain under the
     precondition: the body is then the solution on the domain, every
     instance the precondition admits is in it, and a refuting instance is
     one of them.  [None] otherwise (an application left, existential
     parameters, a domain not so proved, an integral the closed form
     refuses, or Z3 undecided), and the procedures below are asked as
     before.  Why: on a query whose value lies strictly between 0 and 1 the
     value-1 attempts of the bound and of its negation run first and must
     fail, and a failing progress-measure solve can take the whole budget,
     while a draw that only chooses between an accepting and a rejecting
     loop leaves the value as an integral of constants. *)
  let closed_form_verdict (qfl : QFL.Problem.t) (q : QFL.Problem.check) b =
    if
      (not config.qfl.templates.omega_regular.si_constant_functions)
      || not (List.is_empty q.eparams)
    then None
    else
      let qfl', elim = eliminate_known qfl in
      match
        List.find qfl'.preds ~f:(fun (p : QFL.Pred.t) ->
            Ident.tvar_equal p.name q.name)
      with
      | None -> None
      | Some pred
        when (not (List.is_empty pred.arg_constrs))
             && not
                  (config.qfl.templates.omega_regular.si_closed_domains
                  && Result.is_ok (bound_domains_check qfl q)) ->
          None
      | Some pred -> (
          let pvars = QFL.UnitInterval.pvars_of qfl' in
          match QFL.UnitInterval.of_term pvars pred.body with
          | exception QFL.UnitInterval.Not_unit _ -> None
          | u when QFL.UnitInterval.has_app u -> None
          | _ -> (
              let value =
                Term.subst
                  (Map.Poly.of_alist_exn
                  @@ List.map2_exn pred.args q.args ~f:(fun (x, _) t -> (x, t)))
                  pred.body
              in
              let bt = T_real.mk_real b in
              let goal =
                match (q.kind, q.strict) with
                | QFL.Problem.LB, false -> Formula.geq value bt
                | LB, true -> Formula.gt value bt
                | UB, false -> Formula.leq value bt
                | UB, true -> Formula.lt value bt
              in
              let ant = Option.value q.left ~default:(Formula.mk_true ()) in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "[omega] closed form of %s after substituting %s: %s"
                      (Ident.name_of_tvar q.name)
                      (String.concat_map_list ~sep:", " elim ~f:(fun (y, v) ->
                           Ident.name_of_tvar y ^ " = " ^ v))
                      (Term.str_of value));
              match
                integrate_all
                  [ Formula.mk_imply ant goal;
                    Formula.and_of [ ant; Formula.mk_neg goal ] ]
              with
              | exception Common.Refusal.Refused why ->
                  Debug.print ~id:None
                  @@ lazy ("[omega] the closed form is not integrated: " ^ why);
                  None
              | [ valid_phi; refute_phi ] ->
                  let fenv = LogicOld.get_fenv () in
                  if
                    try
                      Z3Smt.Z3interface.is_valid ~id:None ~timeout:(Some 5000)
                        fenv valid_phi
                    with exn_ when not (Timer.is_async exn_) -> false
                  then Some (Verdict.Valid, "the closed form of the value")
                  else (
                    match
                      try
                        Z3Smt.Z3interface.check_sat ~id:None
                          ~timeout:(Some 5000) fenv [ refute_phi ]
                      with exn_ when not (Timer.is_async exn_) ->
                        `Unknown (Exn.to_string exn_)
                    with
                    | `Sat _ ->
                        Some
                          ( Verdict.Invalid,
                            "the closed form of the value fails the bound at \
                             an instance of the precondition" )
                    | _ -> None)
              | _ -> None))

  let check_bounds_by_almost_sure ~print_sol ?as_read (sols, pareto_cache)
      (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    let as_read = Option.value as_read ~default:query in
    if mentions_int qfl then
      Common.Refusal.refuse
        "the almost-sure procedure reads real-sorted states only, and the \
         problem cannot be relaxed to the reals soundly: %s"
        (match
           QFL.RelaxReals.relax_to_reals ~through_binders:true qfl query
         with
        | Error reason -> reason
        | Ok _ -> "an integer sort remains");
    Timer.start ();
    set_pqe_tally (0, 0., 0, 0.);
    let finish ?(why = "") sol =
      let time = Timer.stop () in
      Debug.print ~id:None
      @@ lazy
           (sprintf "[8. Solver result]\nresult: %s%s\n%s" (Verdict.str_of sol)
              (if String.is_empty why then "" else "\nreason: " ^ why)
              (str_of_pqe_tally ()));
      print_query_verdict ~print_sol ~top_level:true
        ~weakened:(weakened_by_earlier sols) sol (sprintf "%fs" time);
      Or_error.return (sols @ [ sol ], pareto_cache @ [ None ])
    in
    match QFL.UnitInterval.const_of query.bound with
    | None -> finish ~why:"the bound is not a constant" Verdict.Unknown
    | Some b -> (
        let lower = Stdlib.(query.kind = QFL.Problem.LB) in
        let strict = query.strict in
        let valid_by_range =
          if lower then if strict then Q.(lt b zero) else Q.(leq b zero)
          else if strict then Q.(gt b one)
          else Q.(geq b one)
        in
        let invalid_by_range =
          if lower then if strict then Q.(geq b one) else Q.(gt b one)
          else if strict then Q.(leq b zero)
          else Q.(lt b zero)
        in
        if valid_by_range then finish ~why:"the values lie in [0, 1]" Verdict.Valid
        else if invalid_by_range then
          finish ~why:"the values lie in [0, 1]" Verdict.Invalid
        else
          match closed_form_verdict qfl query b with
          | Some (verdict, why) -> finish ~why verdict
          | None ->
          (* The logic is closed under complement over [0, 1]: the negation
             of [X t >= b] is [X t < b], an upper bound proved through the
             dual like any other.  So a query that cannot be proved is
             refuted by proving its negation ([refute_by_negation]). *)
          let prove = prove_by_almost_sure qfl in
          (* the bound's own attempts record their first refusal *)
          let refused = ref None in
          let prove_bound = prove_by_almost_sure ~refused qfl in
          (* the joint search of a stochastic invariant, the slowest attempt,
             only after every other one failed: first for the bound, then for
             its negation (in a race, each side's last attempt) *)
          let joint =
            match config.qfl.templates.omega_regular.stochastic_invariant with
            | Two_step -> false
            | Two_step_then_joint -> true
          in
          let unknown () =
            match !refused with
            | Some why -> Common.Refusal.refuse "%s" why
            | None ->
            finish
              ~why:
                "no certificate for the bound or its negation (value 1 by \
                 progress measures, or a post-fixed point on a stochastic \
                 invariant)"
              Verdict.Unknown
          in
          (* the refutation, under [refute_by_negation] as on the bound
             checker's path; off, a bound not proved is [unknown] *)
          let refute ~prove =
            if config.qfl.refute_by_negation then
              refute_by_negation ~prove ~as_read query
            else None
          in
          PCSatCommon.ForkedQuery.race_log (sprintf "as-attempt raced=%b" (negation_raced ()));
          if negation_raced () && config.qfl.refute_by_negation then
            (* the bound's attempts in one copy, its negation's in another
               ([race_bound_and_negation]); a copy sends back its verdict
               and its PQE tally, plain data *)
            match
              race_bound_and_negation
                ~decisive:(function
                  | `Bound (proved, _, _) -> proved
                  | `Negation (why, _) -> Option.is_some why)
                ~bound:(fun () ->
                  let proved =
                    prove_bound query || (joint && prove_bound ~joint query)
                  in
                  PCSatCommon.ForkedQuery.race_log (sprintf "as-attempt bound copy proved=%b" proved);
                  `Bound (proved, get_pqe_tally (), !refused))
                ?bound_fixed:
                  (if config.qfl.fixed_multipliers_race
                      && (primal_runs_native_pqe ()
                         || (ActCensus.note "qfl.fixmult_race.skipped_backend";
                             false))
                   then (
                     ActCensus.note "qfl.fixmult_race.forked";
                     Some
                       (fun () ->
                         let saved = !PolyQEnt.Solver.fixed_multipliers_override in
                         PolyQEnt.Solver.fixed_multipliers_override :=
                           Some PolyQEnt.Config.Before_first;
                         Exn.protect
                           ~finally:(fun () ->
                             PolyQEnt.Solver.fixed_multipliers_override := saved)
                           ~f:(fun () ->
                             let proved =
                               prove_bound query
                               || (joint && prove_bound ~joint query)
                             in
                             PCSatCommon.ForkedQuery.race_log (sprintf "as-attempt bound_fixed copy proved=%b" proved);
                             `Bound (proved, get_pqe_tally (), !refused))))
                   else None)
                ~negation:(fun () ->
                  let why =
                    match refute ~prove with
                    | Some why -> Some why
                    | None when joint ->
                        refute ~prove:(fun q -> prove ~joint q)
                    | None -> None
                  in
                  PCSatCommon.ForkedQuery.race_log (sprintf "as-attempt negation copy refuted=%b" (Option.is_some why));
                  `Negation (why, get_pqe_tally ()))
                ()
            with
            | `First (_, `Bound (_, tally, _)) ->
                set_pqe_tally tally;
                finish Verdict.Valid
            | `First (_, `Negation (why, tally)) ->
                set_pqe_tally tally;
                finish ?why Verdict.Invalid
            | `None_decisive got ->
                (* both tallies, summed, as the sequence would have counted *)
                Array.iter got ~f:(function
                  | Some (`Bound (_, _, Some why)) ->
                      if Option.is_none !refused then refused := Some why
                  | _ -> ());
                Array.iter got ~f:(function
                  | Some (`Bound (_, t, _) | `Negation (_, t)) ->
                      add_pqe_tally t
                  | None -> ());
                unknown ()
          else if prove_bound query then finish Verdict.Valid
          else
            match refute ~prove with
            | Some why -> finish ~why Verdict.Invalid
            | None -> (
                if not joint then unknown ()
                else if prove_bound ~joint query then finish Verdict.Valid
                else
                  match
                    refute ~prove:(fun q -> prove ~joint q)
                  with
                  | Some why -> finish ~why Verdict.Invalid
                  | None -> unknown ()))

  (* [attempt_deferred ~sols ~pareto_cache f]: runs one procedure [f] on a
     query with its verdict line held back ([deferred_verdict]), and returns
     its result, its verdict and the line.  A refusal is caught: the result
     is then [unknown] and the refusal is returned as [Error] beside it, so
     that a caller may re-raise it.  The caller decides which attempt's line
     to print and resets [verdicts_printed] accordingly.  An enclosing
     caller's hold-back is restored on return. *)
  let attempt_deferred ~sols ~pareto_cache f =
    let line = ref None in
    let outer = !(deferred_verdict_ref ()) in
    (deferred_verdict_ref ()) := Some line;
    let res, refused =
      Exn.protect
        ~finally:(fun () -> (deferred_verdict_ref ()) := outer)
        ~f:(fun () ->
          try (f (), None)
          with Common.Refusal.Refused why as exn ->
            Debug.print ~id:None @@ lazy ("[attempt] refused: " ^ why);
            line := Some (Verdict.str_of Verdict.Unknown);
            ( Or_error.return (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ]),
              Some exn ))
    in
    let v =
      match res with Ok (sols', _) -> List.last sols' | Error _ -> None
    in
    (res, v, !line, refused)

  (* [emit_deferred line]: prints a held-back verdict line, or holds it for
     an enclosing caller that holds lines back itself *)
  let emit_deferred line =
    Option.iter line ~f:(fun line ->
        match !(deferred_verdict_ref ()) with
        | Some r -> r := Some line
        | None -> print_endline line)

  (* [negation_prover ~print_sol ~int_states ~almost_sure (i, sols,
     pareto_cache) qfl]: the prover [refute_by_negation] is given by the
     lower-bound procedure's refutation: a negated query [q] is proved by
     [check_bounds] on it, and, when [almost_sure] and [qfl] is
     [0,1]-valued, by the almost-sure procedure ([prove_by_almost_sure]).
     [true] only with a certificate; a failure or refusal of either is
     [false] (it only withholds the refutation).  Its verdict lines are
     held back and dropped. *)
  let negation_prover ~print_sol ~int_states ~almost_sure
      (i, sols, pareto_cache) (qfl : QFL.Problem.t) (q : QFL.Problem.check) =
    let unit_valued = Result.is_ok (QFL.UnitInterval.check qfl) in
    let by_bounds () =
      Debug.print ~id:None
      @@ lazy
           (sprintf "[refutation] the bound checker on the negation: %s"
              (QFL.Problem.str_of { qfl with query = Check q }));
      let on_negation = on_negation_ref () in
      let outer = !on_negation in
      on_negation := true;
      let _, v, _, _ =
        Common.Timer.protect
          ~finally:(fun () -> on_negation := outer)
          (fun () ->
            attempt_deferred ~sols ~pareto_cache (fun () ->
                check_bounds ~print_sol ~int_states (i, sols, pareto_cache)
                  { qfl with query = Check q }
                  q))
      in
      match v with Some Verdict.Valid -> true | _ -> false
    in
    let by_almost_sure () =
      almost_sure && unit_valued
      && (Debug.print ~id:None
          @@ lazy "[refutation] the almost-sure procedure on the negation";
          prove_by_almost_sure qfl q)
    in
    let guarded f =
      try f ()
      with exn_ when not (Timer.is_async exn_) ->
        Debug.print ~id:None
        @@ lazy ("[refutation] the attempt failed: " ^ Exn.to_string exn_);
        false
    in
    guarded by_bounds || guarded by_almost_sure

  (* [check_bounds_refuting ~print_sol ~int_states ~as_read ~almost_sure
     (i, sols, pareto_cache) qfl query]: [check_bounds], and, when
     [config.qfl.refute_by_negation] is on and it does not settle the query
     ([valid]), a refutation by proving the negation ([refute_by_negation]):
     by [check_bounds] itself on the negated query (an upper bound by a
     pre-fixpoint, a lower bound by a post-fixpoint with a ranking
     supermartingale), and, when [almost_sure] and the system is
     [0,1]-valued, by the almost-sure procedure ([prove_by_almost_sure]).
     The two attempts run in sequence, or at once in two forked copies when
     [config.qfl.negation_schedule] races them ([negation_raced], and no
     pareto cache), the first decided answer kept; either way one verdict
     line is printed and counted, the refutation's ([invalid], with the CPU
     time of both attempts) or else the bound's own, whose refusal is
     re-raised as before.  Raced, a bound's copy that dies or raises leaves
     the query [unknown] (in sequence the exception ended the run).

     Contract.  [qfl] is a least-fixpoint system and [query] its bound query
     as [check_bounds] reads them; [as_read] is that query before the
     relaxation from the integers to the reals.  Soundness: [check_bounds]
     answers [valid] only with a certificate, so a [valid] negation is a
     proof of [forall params. left => not (X t R b)], which refutes the
     query once [left] has an instance; any failure of the negation's
     attempt (a refusal, an internal error) only withholds the refutation.

     [bound_by_almost_sure] (default [false]): when the query is the lower
     bound [F t >= 1] ([value_one_lower_bound]) on a real-sorted [0,1]-valued
     system (whatever [almost_sure] says: that flag is the almost-sure
     procedure in the refutation of the negation, which [Lower_bound_first]
     leaves to its third step), the almost-sure attempt on the bound
     ([check_bounds_by_almost_sure], its [valid] only) is raced as a third
     copy beside the bound's and the negation's.  Its [valid] is that
     procedure's certificate.  In sequence (no race: [Bound_then_negation],
     a pareto cache, or other domains live) nothing is added: run between
     the bound's attempt and the refutation, the almost-sure attempt, whose
     own refutation can run to the limit, held back refutations the
     lower-bound procedure finds at once (four [invalid] reproducers answered
     in 0 s reached a 120 s limit under a configuration with a pareto
     cache), and after the refutation it is the second attempt itself.  It is meant for a caller that runs the almost-sure
     procedure next whenever this one leaves the query unsettled
     ([Lower_bound_first]): the verdict is then the one the sequence would
     reach (a proof of the bound and a proof of its negation cannot both
     exist, so no arrival order changes a verdict), and only its time
     changes.  Why: a true bound that the bound checker gives up on leaves
     the refutation searching for a proof of a false negation, at instance
     after instance, and that search need not end within the run's limit,
     so the almost-sure procedure that would prove the bound in seconds was
     never reached (seven LazyLexRSM termination programs written as pGCL,
     whose rendering-identical [nu]-sink systems the almost-sure procedure
     proves in 1-38 s, reached a 60 s limit in three runs of three).

     [wide] (default none): the same query relaxed from the integers with
     the wide reading of the integer comparisons, given by the caller when
     [qfl] is its narrow relaxation and the wide one is asked next if this
     attempt settles nothing ([qfl.int_guards_wide_retry]).  Raced, and
     under [qfl.int_guards_wide_raced], [check_bounds] on [wide] runs as one
     more copy, its [valid] or [invalid] kept with its own verdict line.
     Its verdict is a verdict of the integer problem (either reading agrees
     with the input at every integer state), so it can contradict neither
     the bound's nor the negation's, and the copy changes only when the
     wide reading's answer arrives: a true bound that the narrow reading
     cannot certify (its value jumps between the integers where the wide
     one's does not) leaves the refutation searching for a proof of a false
     negation, and that search need not end within the run's limit (a
     random walk on [(0, 6)] printed as [0 <= 5 - x /\ 0 <= x - 1] and
     proved at once under the wide reading reached a 120 s limit in three
     runs of three).  In sequence nothing is added, as for
     [bound_by_almost_sure].

     [int_reading] (default none): [integer_states_reading] of the problem
     as read, given by the caller.  Raced, under
     [qfl.integer_states_raced], with [int_states] none (the attempt is not
     already at the integer states) and [int_reading] some, two more copies
     run the bound's attempt and the refutation, both with the obligations
     stated at the integer states only; either one's [valid] or [invalid]
     or refutation is kept.  Why its verdict is the
     input's: the positions of [int_reading] hold an integer at the
     query's state, and every application in a body made at such a state
     lands at such a state, real-sorted positions included (they are kept
     only where every term reaching them is integral), so the least
     fixpoint on those states is that of the equations restricted to them
     and a certificate whose obligations hold there bounds it; a
     refutation's instance gives the integer parameters integer values and
     no real parameter occurs at those positions, so the negation's state
     is such a state too.  So it can contradict neither the bound's nor
     the negation's copy, and changes only when an answer arrives: a bound
     whose guard is an open real comparison over integer-valued states
     ([0 < x < 20]) can have an affine certificate valid at the integers
     and none valid at every real state, and the refutation's search for a
     proof of the false negation then need not end within the run's limit
     (six such pGCL programs written by hand reached a 120 s limit, and
     answered in under a second with the obligations at the integers).

     Release.  Raced, once every copy that tries to prove the bound (the
     bound's, the almost-sure attempt's, the wide reading's, the
     integer-state reading's) has ended without settling the query and only
     refutation copies still run, a portfolio's stage running this
     procedure lets the next stage start beside it
     ([Common.SequentialPortfolio.release_next]).  Contract: this changes
     only when the next stage starts, never what this procedure returns or
     prints; every answer the portfolio prints is still one a stage printed
     for the question (no effect outside a portfolio, in its last stage, or
     once released).  Why: a refutation of a true bound searches for a proof
     of a false negation, and that search need not end within the run's
     limit (an almost-sure procedure on the negation held a solver call to
     the 120 s limit while the bound copies had ended in under a second),
     which kept a next stage that answers in a second from ever starting.
     In sequence nothing is released.  A bound copy that begins
     [lb_ladder_retry]'s second attempt releases the next stage itself (see
     there), since the copies proving the bound then do not end. *)
  let check_bounds_refuting ?(bound_by_almost_sure = false) ?wide ?int_reading
      ~print_sol ~int_states ~as_read ~almost_sure (i, sols, pareto_cache)
      (qfl : QFL.Problem.t) (query : QFL.Problem.check) =
    if not config.qfl.refute_by_negation then
      check_bounds ~print_sol ~int_states (i, sols, pareto_cache) qfl query
    else
      let elapsed = Timer.make () in
      let saved = !(verdicts_printed_ref ()) in
      let unit_valued = Result.is_ok (QFL.UnitInterval.check qfl) in
      let as_bound =
        bound_by_almost_sure && unit_valued
        && value_one_lower_bound query
        && not (mentions_int qfl)
      in
      (* the almost-sure attempt itself ([check_bounds_by_almost_sure], the
         procedure the second attempt of [Lower_bound_first] runs), its
         verdict line held back; [true] when it proves the bound.  Its own
         refutation is left to the second attempt, and a refusal or an
         internal error only withholds the proof.  The whole attempt, not
         [prove_by_almost_sure] alone: called on its own in a copy, that
         proof did not win within 60 s in any of five runs on each of two
         programs where the attempt alone proves the bound in 4 and 16 s
         (the cause was not isolated further). *)
      let prove_bound_by_almost_sure () =
        Debug.print ~id:None
        @@ lazy "[bound] the almost-sure procedure on the bound itself";
        try
          let _, v, _, _ =
            attempt_deferred ~sols ~pareto_cache (fun () ->
                check_bounds_by_almost_sure ~print_sol ~as_read
                  (sols, pareto_cache) qfl query)
          in
          match v with Some Verdict.Valid -> true | _ -> false
        with exn_ when not (Timer.is_async exn_) ->
          Debug.print ~id:None
          @@ lazy ("[bound] the attempt failed: " ^ Exn.to_string exn_);
          false
      in
      let prove =
        negation_prover ~print_sol ~int_states ~almost_sure
          (i, sols, pareto_cache) qfl
      in
      let attempt_bound () =
        attempt_deferred ~sols ~pareto_cache (fun () ->
            check_bounds ~print_sol ~int_states (i, sols, pareto_cache) qfl
              query)
      in
      (* the bound's own attempt kept: its line printed and its verdict
         counted, or its refusal re-raised *)
      let keep_first (res1, v1, line1, refused1) =
        match refused1 with
        | Some exn ->
            (verdicts_printed_ref ()) := saved;
            raise exn
        | None ->
            (verdicts_printed_ref ()) := saved @ if i >= 0 then Option.to_list v1 else [];
            emit_deferred line1;
            res1
      in
      let refuted why =
        (verdicts_printed_ref ()) := saved;
        Debug.print ~id:None
        @@ lazy (sprintf "[8. Solver result]\nresult: invalid\nreason: %s" why);
        print_query_verdict ~print_sol ~top_level:(i >= 0)
          ~weakened:(weakened_by_earlier sols) Verdict.Invalid
          (sprintf "%fs" (elapsed ()));
        Or_error.return (sols @ [ Verdict.Invalid ], pareto_cache @ [ None ])
      in
      let proved_by_almost_sure () =
        Common.PhaseTime.event "qfl-value-one-as-bound-proved";
        (verdicts_printed_ref ()) := saved;
        Debug.print ~id:None
        @@ lazy
             "[8. Solver result]\n\
              result: valid\n\
              reason: the almost-sure procedure proved the bound";
        print_query_verdict ~print_sol ~top_level:(i >= 0)
          ~weakened:(weakened_by_earlier sols) Verdict.Valid
          (sprintf "%fs" (elapsed ()));
        Or_error.return (sols @ [ Verdict.Valid ], pareto_cache @ [ None ])
      in
      let pareto_off =
        match config.qfl.pareto_cache with No_cache -> true | _ -> false
      in
      (* called by the race once every copy proving the bound has ended
         undecided and only refutation copies run (see [Release] above) *)
      let release_to_next_stage () =
        Common.PhaseTime.event "qfl-negation-race-release";
        if Common.SequentialPortfolio.release_pending () then (
          ActCensus.note "qfl.negation_race_release";
          PCSatCommon.ForkedQuery.race_log
            "lb-attempt bound side undecided: next stage released";
          Common.SequentialPortfolio.release_next ())
        else ActCensus.note "qfl.negation_race_release.nothing_to_release"
      in
      PCSatCommon.ForkedQuery.race_log
        (sprintf "lb-attempt raced=%b as_bound=%b" (negation_raced ()) as_bound);
      if negation_raced () && pareto_off then
        (* the bound's attempt and the negation's in two copies
           ([race_bound_and_negation]).  The bound's copy sends back its
           verdict, its held-back line, its refusal's reason and an error's
           text, and the result is rebuilt here: without a pareto cache the
           cache entry of a query is [None] whatever its verdict (only
           [Cache_after] reads the entries), so nothing else is lost *)
        let rebuild (v1, line1, refused1, error1) =
          let res1 =
            match error1 with
            | Some e -> Error (Error.of_string e)
            | None ->
                Or_error.return
                  ( sols @ [ Option.value v1 ~default:Verdict.Unknown ],
                    pareto_cache @ [ None ] )
          in
          ( res1,
            v1,
            line1,
            Option.map refused1 ~f:(fun why -> Common.Refusal.Refused why) )
        in
        let decisive = function
          | `Bound (Some (Verdict.Valid | Verdict.Invalid), _, _, _)
          | `Wide (Some (Verdict.Valid | Verdict.Invalid), _, _, _)
          | `Int_bound (Some (Verdict.Valid | Verdict.Invalid), _, _, _) ->
              true
          | `Bound _ | `Wide _ | `Int_bound _ -> false
          | `Negation why | `Int_negation why -> Option.is_some why
          | `Almost_sure proved -> proved
        in
        (* the bound's attempt as a copy sends back: its verdict, its held
           back line, its refusal's reason and an error's text *)
        let bound_data (res, v, line, refused) =
          ( v,
            line,
            Option.map refused ~f:(function
              | Common.Refusal.Refused why -> why
              | exn -> Exn.to_string exn),
            match res with
            | Ok _ -> None
            | Error e -> Some (Error.to_string_hum e) )
        in
        (* the wide reading's bound attempt ([wide]), when it is raced *)
        let wide_copy =
          match wide with
          | Some (wide : QFL.Problem.t) when config.qfl.int_guards_wide_raced
            -> (
              match wide.query with
              | Check wide_query ->
                  Some
                    (fun () ->
                      let ((_, v, _, _) as a) =
                        attempt_deferred ~sols ~pareto_cache (fun () ->
                            check_bounds ~print_sol ~int_states
                              (i, sols, pareto_cache) wide wide_query)
                      in
                      PCSatCommon.ForkedQuery.race_log
                        (sprintf "lb-attempt wide copy v=%s"
                           (match v with
                           | Some v -> Verdict.str_of v
                           | None -> "none"));
                      `Wide (bound_data a))
              | DistCheck _ | Finite _ -> None)
          | Some _ | None -> None
        in
        (* the reading at the integer states ([int_reading]), when it is
           raced: two more copies, its bound attempt and its refutation,
           whose negations are proved by the bound checker under the same
           reading only (the almost-sure procedure on a negation reads no
           integer state, so it would repeat the negation's copy).  Two
           copies, not the refutation after the attempt: on a false lower
           bound the attempt at the integer states need not end within the
           run's limit while the refutation there ends at once (three
           hand-written walks whose bound is false: the attempt sent nothing
           in 60 s, and with the reading switched on, where the two race,
           the refutation answered in 0.5 s) *)
        let int_states_copies =
          match int_reading with
          | Some reading
            when config.qfl.integer_states_raced && Option.is_none int_states
            ->
              let int_states = Some reading in
              [
                (fun () ->
                  let ((_, v, _, _) as a) =
                    attempt_deferred ~sols ~pareto_cache (fun () ->
                        check_bounds ~print_sol ~int_states
                          (i, sols, pareto_cache) qfl query)
                  in
                  PCSatCommon.ForkedQuery.race_log
                    (sprintf "lb-attempt integer-states bound copy v=%s"
                       (match v with
                       | Some v -> Verdict.str_of v
                       | None -> "none"));
                  `Int_bound (bound_data a));
                (fun () ->
                  let prove =
                    negation_prover ~print_sol ~int_states ~almost_sure:false
                      (i, sols, pareto_cache) qfl
                  in
                  let w = refute_by_negation ~prove ~as_read query in
                  PCSatCommon.ForkedQuery.race_log
                    (sprintf "lb-attempt integer-states negation copy refuted=%b"
                       (Option.is_some w));
                  `Int_negation w);
              ]
          | Some _ | None -> []
        in
        let race ~bound ~negation =
          let as_bound_copy =
            if as_bound then
              Some
                (fun () ->
                  let p = prove_bound_by_almost_sure () in
                  PCSatCommon.ForkedQuery.race_log (sprintf "lb-attempt as-bound copy proved=%b" p);
                  `Almost_sure p)
            else None
          in
          if
            as_bound || Option.is_some wide_copy
            || not (List.is_empty int_states_copies)
          then (
            if as_bound then
              Common.PhaseTime.event "qfl-value-one-as-bound-raced";
            if Option.is_some wide_copy then (
              Common.PhaseTime.event "qfl-int-guards-wide-raced";
              ActCensus.note "qfl.int_guards_wide_raced");
            if not (List.is_empty int_states_copies) then (
              Common.PhaseTime.event "qfl-integer-states-raced";
              ActCensus.note "qfl.integer_states_raced");
            (* more copies beside [race_bound_and_negation]'s two, with the
               same contract (plain data back, no verdict line); the bound's
               copy stays at position 0 *)
            (* the integer-state reading's copies are auxiliary: the race
               ends when the others have all ended, as it did without them,
               so a copy of that reading that does not end (an attempt at a
               bound that has no certificate there) cannot hold back what
               follows an undecided race -- the retry, a later portfolio
               stage -- which answered queries where it did hold it back *)
            let others =
              [ bound; negation ]
              @ Option.to_list as_bound_copy
              @ Option.to_list wide_copy
            in
            let auxiliary =
              List.mapi int_states_copies ~f:(fun j _ -> List.length others + j)
            in
            (* the refutation copies: the negation's (position 1) and the
               integer-state reading's (its second copy) *)
            let refuting =
              1
              :: (if List.is_empty int_states_copies then []
                  else [ List.length others + 1 ])
            in
            (* chained ([integer_states_chained]): the reading's bound
               attempt waits for the bound's attempt (position 0) to end
               undecided, its refutation for the refutation (position 1) *)
            let chained =
              if
                config.qfl.integer_states_chained
                && not (List.is_empty int_states_copies)
              then
                List.mapi int_states_copies ~f:(fun j _ ->
                    (List.length others + j, if j = 0 then 0 else 1))
              else []
            in
            if not (List.is_empty chained) then
              ActCensus.note "qfl.integer_states_chained";
            Common.PhaseTime.with_phase "qfl-negation-race" (fun () ->
                PCSatCommon.ForkedQuery.race_all ~tree:true ~auxiliary ~chained
                  ~on_only:(refuting, release_to_next_stage)
                  ~ms:(86_400 * 1000) ~decisive
                  ~names:
                    (race_copy_names
                    @ Option.to_list
                        (Option.map as_bound_copy ~f:(fun _ -> "as-bound"))
                    @ Option.to_list
                        (Option.map wide_copy ~f:(fun _ -> "int-guards-wide"))
                    @ List.mapi int_states_copies ~f:(fun j _ ->
                          if j = 0 then "int-states-bound"
                          else "int-states-negation"))
                  (others @ int_states_copies)))
          else
            race_bound_and_negation
              ~on_only:([ 1 ], release_to_next_stage)
              ~decisive ~bound ~negation ()
        in
        match
          race
            ~bound:(fun () ->
              let ((_, v, _, _) as a) = attempt_bound () in
              PCSatCommon.ForkedQuery.race_log
                (sprintf "lb-attempt bound copy v=%s"
                   (match v with Some v -> Verdict.str_of v | None -> "none"));
              `Bound (bound_data a))
            ~negation:(fun () ->
              let w = refute_by_negation ~prove ~as_read query in
              PCSatCommon.ForkedQuery.race_log (sprintf "lb-attempt negation copy refuted=%b" (Option.is_some w));
              `Negation w)
        with
        | `First (_, `Bound b) -> keep_first (rebuild b)
        | `First (_, `Wide b) ->
            Common.PhaseTime.event "qfl-int-guards-wide-raced-settled";
            keep_first (rebuild b)
        | `First (_, `Int_bound b) ->
            Common.PhaseTime.event "qfl-integer-states-raced-settled";
            keep_first (rebuild b)
        | `First (_, `Int_negation why) ->
            Common.PhaseTime.event "qfl-integer-states-raced-settled";
            refuted
              ("at the integer states: "
              ^ Option.value why ~default:"the negation was proved")
        | `First (_, `Negation why) ->
            refuted (Option.value why ~default:"the negation was proved")
        | `First (_, `Almost_sure _) -> proved_by_almost_sure ()
        | `None_decisive got -> (
            match got.(0) with
            | Some (`Bound b) -> keep_first (rebuild b)
            | Some
                ( `Negation _ | `Almost_sure _ | `Wide _ | `Int_bound _
                | `Int_negation _ )
            | None ->
                (* the bound's copy sent nothing: it died (a memory cap, a
                   signal) or raised; the sequence would have ended the run
                   there, the race reports the query unsettled *)
                (verdicts_printed_ref ()) := saved;
                Debug.print ~id:None
                @@ lazy
                     "[8. Solver result]\nresult: unknown\nreason: the bound's \
                      attempt sent no answer";
                print_query_verdict ~print_sol ~top_level:(i >= 0)
                  ~weakened:(weakened_by_earlier sols) Verdict.Unknown
                  (sprintf "%fs" (elapsed ()));
                Or_error.return
                  (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ]))
      else
        let ((_, v1, _, _) as first) = attempt_bound () in
        match v1 with
        | Some (Verdict.Valid | Verdict.Invalid) -> keep_first first
        | _ -> (
            match refute_by_negation ~prove ~as_read query with
            | None -> keep_first first
            | Some why -> refuted why)

  (* [open_sups qfl]: for an upper bound of the least fixpoint of an
     all-[mu] system, every supremum [sup w. G] replaced so that the
     template bound check reads it as a universally quantified variable.

     Why it is exact for that check (Knaster-Tarski): an occurrence whose path
     from its body's root passes only through [if] branches, [+], the first
     argument of [-], a product with a non-negative constant, [min]/[max]
     arguments, other suprema and integrals whose sample [G] does not mention
     is "opened": [G] with [w] renamed to a fresh variable of its own.  Along
     such a path the body is monotone and continuous in the occurrence's
     value, which does not depend on any sample above it, so the body's value
     is the supremum over the fresh variables of the opened body, and
     [T(x) >= Phi(T)(x)] holds iff [T(x) >= Phi_w(T)(x)] for every [w]: the
     pre-fixpoint constraint with [w] free, which the template check states
     for all values of its free variables.  An occurrence under an integral
     whose sample it mentions (the adversary sees the sample) is lifted into a
     new equation [S(ys) =mu sup w. G] over its free variables [ys], and
     opened there; a new [mu] equation defining a subterm keeps the least
     solution on the other functions (Bekic).  A supremum in any other
     position (an argument of a function, a guard, a negated or non-constant
     factor) is refused: the operator need not be monotone in it.

     The opened problem means something else to every other procedure: a
     template that may depend on [w], a lower bound or a refutation would
     read a bound per stationary choice of [w], which is not a bound on the
     supremum.  The caller therefore sends it to the template upper-bound
     check only, and the templates are built over the functions' arguments
     only. *)
  let open_sups (qfl : QFL.Problem.t) =
    (opened_sup_vars_ref ()) := Set.Poly.empty;
    let unknowns = Set.Poly.of_list (QFL.Pred.pvars_of_list qfl.preds) in
    let lifted = ref [] in
    let taken =
      ref
        (Set.Poly.union_list
           (List.map qfl.preds ~f:(fun p ->
                Set.add (Term.tvs_of p.body) p.name)))
    in
    let fresh prefix =
      let v =
        Ident.mk_fresh_tvar_avoiding ~prefix ~taken:(Set.mem !taken) ()
      in
      taken := Set.add !taken v;
      v
    in
    let mentions_sup t = QFL.StochBinders.term_mentions t in
    (* [nonneg ranges t]: [t] is a factor known non-negative: a constant, or
       a term over the enclosing samples only that is non-negative on their
       ranges (a density after the change of variables into [unif]), proved
       valid by Z3 within 10 s; anything undecided is not *)
    let nonneg ranges t =
      match QFL.StochBinders.const_q t with
      | Some q -> Q.geq q Q.zero
      | None ->
          Set.is_subset (Term.fvs_of t) ~of_:(Map.key_set ranges)
          &&
          let phi =
            Formula.mk_imply
              (Formula.and_of (List.concat (Map.Poly.data ranges)))
              (Formula.geq t (T_real.rzero ()))
          in
          (not (Z3Smt.Z3interface.may_not_return phi))
          &&
          match
            Z3Smt.Z3interface.check_valid ~fresh_solver:true
              ~timeout:(Some 10_000) ~id:None (LogicOld.get_fenv ()) phi
          with
          | `Valid -> true
          | _ -> false
    in
    let rec go ~sorts ~samples ~pos t =
      if not (mentions_sup t) then t
      else
        match QFL.StochBinders.let_sup t with
        | Some (w, g) ->
            if not pos then
              Common.Refusal.refuse
                "[sup %s. ...] occurs where the body need not be monotone in                  it (an argument of a function, a guard, a negated or                  non-constant factor); only a supremum in a monotone position                  is read, for an upper bound"
                (Ident.name_of_tvar w);
            if
              Set.is_empty (Set.inter (Term.fvs_of g) (Map.key_set samples))
            then
              let w' = fresh ("sup_" ^ Ident.name_of_tvar w ^ "_") in
              (opened_sup_vars_ref ()) := Set.add !(opened_sup_vars_ref ()) w';
              go
                ~sorts:(Map.Poly.set sorts ~key:w' ~data:T_real.SReal)
                ~samples ~pos:true
                (Term.subst
                   (Map.Poly.singleton w (Term.mk_var w' T_real.SReal))
                   g)
            else
              (* the variables free in [t], its own binder's and those of
                 the binders inside it excluded ([Term.fvs_of] does not
                 subtract an array lambda's bound variable) *)
              let rec free = function
                | Term.Var (x, _, _) -> Set.Poly.singleton x
                | FunApp (T_array.ALambda ((x, _), _), ts, _) ->
                    Set.remove (Set.Poly.union_list (List.map ts ~f:free)) x
                | FunApp (T_bool.Formula phi, [], _) ->
                    Set.Poly.union_list
                      (List.map (Formula.terms_of phi |> Set.to_list) ~f:free)
                | FunApp (_, ts, _) -> Set.Poly.union_list (List.map ts ~f:free)
                | LetTerm (x, _, d, b, _) ->
                    Set.union (free d) (Set.remove (free b) x)
              in
              let ys =
                Set.to_list (free t)
                |> List.filter ~f:(Fn.non (Set.mem unknowns))
                |> List.map ~f:(fun y ->
                       ( y,
                         Option.value (Map.Poly.find sorts y)
                           ~default:T_real.SReal ))
              in
              let name = fresh "Sup" in
              let body =
                go
                  ~sorts:(Map.Poly.of_alist_reduce ys ~f:(fun a _ -> a))
                  ~samples:Map.Poly.empty ~pos:true t
              in
              lifted :=
                QFL.Pred.make Predicate.Mu name ys body :: !lifted;
              Term.mk_fvar_app name (List.map ys ~f:snd) T_real.SReal
                (List.map ys ~f:(fun (y, s) -> Term.mk_var y s))
        | None -> (
            match QFL.Moments.let_sample t with
            | Some (r, range, body) ->
                QFL.Moments.map_sample_body t ~f:(fun _ ->
                    go
                      ~sorts:(Map.Poly.set sorts ~key:r ~data:T_real.SReal)
                      ~samples:(Map.Poly.set samples ~key:r ~data:range)
                      ~pos body)
            | None -> (
                match t with
                | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) ->
                    Term.mk_fsym_app ~info T_bool.IfThenElse
                      [
                        go ~sorts ~samples ~pos:false c;
                        go ~sorts ~samples ~pos a;
                        go ~sorts ~samples ~pos b;
                      ]
                | FunApp (((T_real.RAdd | T_num.NAdd _) as sym), ts, info) ->
                    Term.mk_fsym_app ~info sym
                      (List.map ts ~f:(go ~sorts ~samples ~pos))
                | FunApp (((T_real.RSub | T_num.NSub _) as sym), [ a; b ], info)
                  ->
                    Term.mk_fsym_app ~info sym
                      [
                        go ~sorts ~samples ~pos a;
                        go ~sorts ~samples ~pos:false b;
                      ]
                | FunApp (((T_real.RMul | T_num.NMul _) as sym), [ a; b ], info)
                  ->
                    Term.mk_fsym_app ~info sym
                      [
                        go ~sorts ~samples
                          ~pos:(pos && mentions_sup a && nonneg samples b)
                          a;
                        go ~sorts ~samples
                          ~pos:(pos && mentions_sup b && nonneg samples a)
                          b;
                      ]
                | FunApp
                    ((FVar (Ident.Tvar ("min" | "max"), _, _) as sym), ts, info)
                  ->
                    Term.mk_fsym_app ~info sym
                      (List.map ts ~f:(go ~sorts ~samples ~pos))
                | FunApp (sym, ts, info) ->
                    Term.mk_fsym_app ~info sym
                      (List.map ts ~f:(go ~sorts ~samples ~pos:false))
                | LetTerm (x, s, d, b, info) ->
                    Term.mk_let_term ~info x s
                      (go ~sorts ~samples ~pos:false d)
                      (go ~sorts ~samples ~pos b)
                | Var _ -> t))
    in
    let preds =
      List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          {
            p with
            body =
              go
                ~sorts:(Map.Poly.of_alist_reduce p.args ~f:(fun a _ -> a))
                ~samples:Map.Poly.empty ~pos:true p.body;
          })
    in
    { qfl with preds = preds @ List.rev !lifted }

  (* [open_infs qfl]: for a lower bound of the least fixpoint of an all-[mu]
     system with no integral, no draw and no supremum left, every infimum
     [inf z in [a, b]. F] of a body replaced by
     [if a <= b then (if v < a then F[z := a] else if v > b then F[z := b]
     else F[z := v]) else 0] over a fresh real variable [v] of its own, which
     the template bound check reads universally: every obligation of the
     ranking rule (post-fixpoint, pre-fixpoint, ranking, ordering) is stated
     for every value of [v], and the templates take the functions' arguments
     only, so none depends on [v].

     Why it is sound.  Fix a value of every opened variable at every state (a
     selection); the operator [T_v] with the choices so fixed is affine in
     the unknowns once the bodies pass the monotonicity test of
     [refuse_unsound_query_shape], and the system's own operator is the
     pointwise infimum of the [T_v] (the replacement equals [F] at the clamp
     of [v] into [[a, b]], every value of [[a, b]] is such a clamp, and the
     empty interval is worth 0 on both sides; each occurrence sits where its
     body is nondecreasing and continuous in the occurrence's value, below).
     A post-fixpoint [eta], a pre-fixpoint [u] above it and a ranking
     function [rho] of the state alone that satisfy the obligations for
     every selection prove [eta <= lfp] at the query's state: along the
     time-varying selections that approach the infimum at each step the
     ranking condition telescopes, so the deficit of [eta] tends to 0.  This
     needs neither continuity of the operator nor a stationary choice; a
     certificate per stationary choice is unsound for a real choice (the
     one-equation system [X =mu inf z in [0, 1]. if z > 0 then z + (1 - z) *
     X else 1] has least fixpoint 0, and every stationary choice has 1).

     The class is decided from the shape (the caller checks it before
     calling): least fixpoints only; no integral, draw or supremum anywhere
     (under an integral one variable for every sample asks for one choice
     for all samples: [forall v. 1/12 <= unif r. (v - r)^2] holds while
     [unif r. inf v in [0, 1]. (v - r)^2 = 0]); no infimum in the query or in
     a hint.  An occurrence is opened only where its body is nondecreasing in
     its value: a summand, the left argument of [-], a product with a
     non-negative constant, a quotient by a positive constant, an argument of
     [min] or [max], a branch of a conditional, the body of another infimum;
     anywhere else it is refused.  A nested infimum is opened inside its
     enclosing one's body first, so its variable is one per enclosing
     occurrence, read universally with it.

     The opened problem means something else to every other procedure (the
     almost-sure procedure, a refutation, the geometric acceleration, the
     exponential templates and the closed forms read a bound per value of
     [v]); the caller sends it to the template lower-bound check only. *)
  let open_infs (qfl : QFL.Problem.t) =
    (opened_inf_vars_ref ()) := Set.Poly.empty;
    let taken =
      ref
        (Set.Poly.union_list
           (List.map qfl.preds ~f:(fun p ->
                Set.add (Term.tvs_of p.body) p.name)))
    in
    let fresh prefix =
      let v =
        Ident.mk_fresh_tvar_avoiding ~prefix ~taken:(Set.mem !taken) ()
      in
      taken := Set.add !taken v;
      v
    in
    let nonneg_const t =
      match QFL.StochBinders.const_q t with
      | Some q -> Q.geq q Q.zero
      | None -> false
    in
    let rec go ~pos t =
      if not (QFL.StochBinders.term_mentions t) then t
      else
        match QFL.StochBinders.let_inf t with
        | Some (z, lo, hi, body) ->
            if not pos then
              Common.Refusal.refuse
                "the infimum over %s occurs where the body need not be \
                 monotone in it (an argument of a function, a guard, a \
                 subtrahend or a non-constant factor); against a lower bound \
                 it is read only in a monotone position"
                (Ident.name_of_tvar z);
            let body = go ~pos:true body in
            let v = fresh ("inf_" ^ Ident.name_of_tvar z ^ "_") in
            (opened_inf_vars_ref ()) := Set.add !(opened_inf_vars_ref ()) v;
            let vt = Term.mk_var v T_real.SReal in
            let at e = Term.subst (Map.Poly.singleton z e) body in
            T_bool.mk_if_then_else
              (T_bool.of_formula (Formula.leq lo hi))
              (T_bool.mk_if_then_else
                 (T_bool.of_formula (Formula.lt vt lo))
                 (at lo)
                 (T_bool.mk_if_then_else
                    (T_bool.of_formula (Formula.gt vt hi))
                    (at hi) (at vt)))
              (T_real.rzero ())
        | None -> (
            match t with
            | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) ->
                Term.mk_fsym_app ~info T_bool.IfThenElse
                  [ go ~pos:false c; go ~pos a; go ~pos b ]
            | FunApp (((T_real.RAdd | T_num.NAdd _) as sym), ts, info) ->
                Term.mk_fsym_app ~info sym (List.map ts ~f:(go ~pos))
            | FunApp (((T_real.RSub | T_num.NSub _) as sym), [ a; b ], info) ->
                Term.mk_fsym_app ~info sym [ go ~pos a; go ~pos:false b ]
            | FunApp (((T_real.RMul | T_num.NMul _) as sym), [ a; b ], info) ->
                Term.mk_fsym_app ~info sym
                  [
                    go ~pos:(pos && nonneg_const b) a;
                    go ~pos:(pos && nonneg_const a) b;
                  ]
            | FunApp (((T_real.RDiv | T_num.NDiv _) as sym), [ a; b ], info) ->
                let positive =
                  match QFL.StochBinders.const_q b with
                  | Some q -> Q.gt q Q.zero
                  | None -> false
                in
                Term.mk_fsym_app ~info sym
                  [ go ~pos:(pos && positive) a; go ~pos:false b ]
            | FunApp ((FVar (Ident.Tvar ("min" | "max"), _, _) as sym), ts, info)
              ->
                Term.mk_fsym_app ~info sym (List.map ts ~f:(go ~pos))
            | FunApp (sym, ts, info) ->
                Term.mk_fsym_app ~info sym (List.map ts ~f:(go ~pos:false))
            | LetTerm (x, s, d, b, info) ->
                Term.mk_let_term ~info x s (go ~pos:false d) (go ~pos b)
            | Var _ -> t)
    in
    let preds =
      List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          { p with body = go ~pos:true p.body })
    in
    { qfl with preds }

  (* [inf_lower_bound_outside qfl ~left_why]: [None] when the lower-bound
     query [qfl] (its draws over constant intervals already discretised,
     [left_why] the reasons [QFL.StochBinders.discretise_term] gave for the
     binders it left, an infimum's among them) is in the class [open_infs]
     reads, else [Some why] naming the first condition it fails *)
  let inf_lower_bound_outside ~left_why (qfl : QFL.Problem.t) =
    let in_query =
      match qfl.query with
      | Check q ->
          List.exists (q.bound :: q.args) ~f:QFL.StochBinders.term_mentions
          || Option.exists q.left ~f:QFL.StochBinders.formula_mentions
          || QFL.StochBinders.formula_mentions q.econstr
      | DistCheck _ | Finite _ -> true
    in
    let has_eparams =
      match qfl.query with
      | Check q -> QFL.Problem.has_eparams q
      | DistCheck _ | Finite _ -> false
    in
    let has_sup_or_rnd =
      let rec term_has t =
        Option.is_some (QFL.StochBinders.let_sup t)
        || Option.is_some (QFL.StochBinders.let_rnd t)
        ||
        match t with
        | Term.Var _ -> false
        | FunApp (T_bool.Formula phi, [], _) -> formula_has phi
        | FunApp (_, ts, _) -> List.exists ts ~f:term_has
        | LetTerm (_, _, a, b, _) -> term_has a || term_has b
      and formula_has phi = Set.exists (Formula.terms_of phi) ~f:term_has in
      problem_mentions ~term_mentions:term_has ~formula_mentions:formula_has
        qfl
    in
    if not (QFL.Problem.has_only_mu qfl) then
      Some "the system has a greatest fixpoint"
    else if has_eparams then Some "the query has existential parameters"
    else if in_query then Some "the query itself mentions a binder"
    else if
      List.exists qfl.preds ~f:(fun p ->
          List.exists (p.annots @ p.arg_constrs)
            ~f:QFL.StochBinders.formula_mentions)
    then Some "a hint or an argument constraint mentions a binder"
    else if
      List.exists left_why ~f:(fun w -> not (String.is_prefix w ~prefix:"[inf "))
      || has_sup_or_rnd
    then
      Some "a supremum or a draw over a non-constant interval occurs"
    else if mentions_unif qfl then
      Some "an integral occurs (a draw over a constant interval becomes one)"
    else None

  (* [read_by_witness ~upper ~at qfl]: the binders that a bound query reads by
     a witness, each replaced by its body at that witness: against an upper
     bound ([upper]) every [inf z in [a, b]. F] becomes
     [if a <= b then F[z := w] else 0], and against a lower bound every
     [sup z. if a <= z /\ z <= b then F else 0] becomes the body at [z := w],
     where [w] is [a] ([at] is [`Lo]) or [b] ([`Hi]); [None] when the
     problem has no such binder in a body.

     Why this is sound.  At every state [inf z in [a, b]. F <= if a <= b then
     F[z := w] else 0] for [w] in [[a, b]] (the empty interval is worth 0 on
     both sides), and [sup z. G >= G[z := w]] for every [w].  Every
     replacement is made where the body is nondecreasing in the binder's value
     (below), so the rewritten operator [Phi_w] satisfies
     [Phi_inf <= Phi_w] against an upper bound and [Phi_w <= Phi_sup] against
     a lower one, pointwise on every interpretation of the functions; the
     least fixpoint is monotone in the operator, so a proof of
     [lfp(Phi_w)(s) <= u] proves [lfp(Phi_inf)(s) <= u], and a proof of
     [l <= lfp(Phi_w)(s)] proves [l <= lfp(Phi_sup)(s)].  Only [valid]
     carries over: a refutation of the rewritten query refutes one choice of
     witness, not the query.  As a program claim this is the angel's
     stationary strategy [z := w(s)]: against every adversary its expectation
     is at most [lfp(Phi_w)] (an upper bound) or at least it (a lower bound).

     The nondecreasing positions are those of [open_sups]: a summand, the
     left argument of [-], a product with a non-negative constant, a quotient
     by a positive constant, an argument of [min] or [max], a branch of a
     conditional, the body of an integral, a draw or a supremum.  A binder
     anywhere else (an argument of a function, a guard, a subtrahend, a
     non-constant factor) is refused: the body need not be monotone in it.
     A supremum whose body is not guarded by an interval
     [a <= z /\ z <= b] is refused too, having no end to take a witness at. *)
  let read_by_witness ~upper ~at (qfl : QFL.Problem.t) =
    let found = ref false in
    let pick lo hi = match at with `Lo -> lo | `Hi -> hi in
    let is_z z = function
      | Term.Var (x, _, _) -> Ident.tvar_equal x z
      | _ -> false
    in
    (* the ends [a], [b] of a guard [a <= z /\ z <= b] (in any order of the
       conjuncts, [>=] read mirrored), neither mentioning [z] *)
    let interval_of z guard =
      let ends =
        List.filter_map (Formula.conjuncts_list_of guard) ~f:(function
          | Formula.Atom (Atom.App (Predicate.Psym psym, [ l; r ], _), _) -> (
              let leq =
                match psym with
                | T_real.RLeq | T_num.NLeq _ -> Some true
                | T_real.RGeq | T_num.NGeq _ -> Some false
                | _ -> None
              in
              match leq with
              | None -> None
              | Some leq ->
                  let lo, hi = if leq then (l, r) else (r, l) in
                  if is_z z hi && not (Set.mem (Term.tvs_of lo) z) then
                    Some (`Lo lo)
                  else if is_z z lo && not (Set.mem (Term.tvs_of hi) z) then
                    Some (`Hi hi)
                  else None)
          | _ -> None)
      in
      match
        ( List.find_map ends ~f:(function `Lo t -> Some t | `Hi _ -> None),
          List.find_map ends ~f:(function `Hi t -> Some t | `Lo _ -> None) )
      with
      | Some lo, Some hi -> Some (lo, hi)
      | _ -> None
    in
    let witness t =
      if upper then
        Option.map (QFL.StochBinders.let_inf t) ~f:(fun (z, lo, hi, body) ->
            ( z,
              T_bool.mk_if_then_else
                (T_bool.of_formula (Formula.leq lo hi))
                (Term.subst (Map.Poly.singleton z (pick lo hi)) body)
                (T_real.rzero ()) ))
      else
        Option.map (QFL.StochBinders.let_sup t) ~f:(fun (z, body) ->
            let guard =
              match body with
              | Term.FunApp (T_bool.IfThenElse, [ c; _; _ ], _) -> (
                  match c with
                  | FunApp (T_bool.Formula phi, [], _) -> interval_of z phi
                  | _ -> None)
              | _ -> None
            in
            match guard with
            | Some (lo, hi) ->
                (z, Term.subst (Map.Poly.singleton z (pick lo hi)) body)
            | None ->
                Common.Refusal.refuse
                  "[sup %s. ...] against a lower bound is read by a witness \
                   at an end of its interval, and its body is not guarded by \
                   one ([if a <= %s /\\ %s <= b then F else 0])"
                  (Ident.name_of_tvar z) (Ident.name_of_tvar z)
                  (Ident.name_of_tvar z))
    in
    let nonneg_const t =
      match QFL.StochBinders.const_q t with
      | Some q -> Q.geq q Q.zero
      | None -> false
    in
    let rec go ~pos t =
      if not (QFL.StochBinders.term_mentions t) then t
      else
        match witness t with
        | Some (z, t') ->
            if not pos then
              Common.Refusal.refuse
                "the %s over %s occurs where the body need not be monotone in \
                 it (an argument of a function, a guard, a subtrahend or a \
                 non-constant factor); it is read by a witness only in a \
                 monotone position"
                (if upper then "infimum" else "supremum")
                (Ident.name_of_tvar z);
            found := true;
            go ~pos t'
        | None -> (
            match QFL.StochBinders.let_sup t with
            | Some (z, body) -> QFL.StochBinders.mk_sup z (go ~pos body)
            | None -> (
                match QFL.StochBinders.let_rnd t with
                | Some (z, lo, hi, density, body) ->
                    QFL.StochBinders.mk_rnd ~density z lo hi (go ~pos body)
                | None -> (
                    match QFL.Moments.let_sample t with
                    | Some _ -> QFL.Moments.map_sample_body t ~f:(go ~pos)
                    | None -> (
                        match t with
                        | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) ->
                            Term.mk_fsym_app ~info T_bool.IfThenElse
                              [ go ~pos:false c; go ~pos a; go ~pos b ]
                        | FunApp (((T_real.RAdd | T_num.NAdd _) as sym), ts, info)
                          ->
                            Term.mk_fsym_app ~info sym (List.map ts ~f:(go ~pos))
                        | FunApp
                            (((T_real.RSub | T_num.NSub _) as sym), [ a; b ], info)
                          ->
                            Term.mk_fsym_app ~info sym
                              [ go ~pos a; go ~pos:false b ]
                        | FunApp
                            (((T_real.RMul | T_num.NMul _) as sym), [ a; b ], info)
                          ->
                            Term.mk_fsym_app ~info sym
                              [
                                go ~pos:(pos && nonneg_const b) a;
                                go ~pos:(pos && nonneg_const a) b;
                              ]
                        | FunApp
                            (((T_real.RDiv | T_num.NDiv _) as sym), [ a; b ], info)
                          ->
                            let positive =
                              match QFL.StochBinders.const_q b with
                              | Some q -> Q.gt q Q.zero
                              | None -> false
                            in
                            Term.mk_fsym_app ~info sym
                              [ go ~pos:(pos && positive) a; go ~pos:false b ]
                        | FunApp
                            ( (FVar (Ident.Tvar ("min" | "max"), _, _) as sym),
                              ts,
                              info ) ->
                            Term.mk_fsym_app ~info sym (List.map ts ~f:(go ~pos))
                        | FunApp (sym, ts, info) ->
                            Term.mk_fsym_app ~info sym
                              (List.map ts ~f:(go ~pos:false))
                        | LetTerm (x, s, d, b, info) ->
                            Term.mk_let_term ~info x s (go ~pos:false d)
                              (go ~pos b)
                        | Var _ -> t))))
    in
    let preds =
      List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          { p with body = go ~pos:true p.body })
    in
    if !found then Some { qfl with preds } else None

  (* [mentions_inf qfl]: an infimum binder occurs anywhere in [qfl] *)
  let mentions_inf (qfl : QFL.Problem.t) =
    let rec term_has t =
      Option.is_some (QFL.StochBinders.let_inf t)
      ||
      match t with
      | Term.Var _ -> false
      | FunApp (T_bool.Formula phi, [], _) -> formula_has phi
      | FunApp (_, ts, _) -> List.exists ts ~f:term_has
      | LetTerm (_, _, a, b, _) -> term_has a || term_has b
    and formula_has phi = Set.exists (Formula.terms_of phi) ~f:term_has in
    problem_mentions ~term_mentions:term_has ~formula_mentions:formula_has qfl

  let solve_qfl_in_state ?(print_sol = false) (qfls : QFL.Problem.t list) =
    Debug.print @@ lazy "======== MuVal ========";
    (verdicts_printed_ref ()) := [];
    let rec solve_one i res qfl =
          Debug.print
          @@ lazy
               (sprintf "\n---- Problem %d/%d ----" (i + 1) (List.length qfls));
          let open Or_error in
          res >>= fun (sols, pareto_cache) ->
          Debug.print ~id:None
          @@ lazy (sprintf "input: %s\n" @@ QFL.Problem.str_of qfl);
          (* an infimum against an upper bound and a supremum against a lower
             bound are read by a witness ([read_by_witness]): the query is
             asked of the problem with each such binder at the lower end of
             its interval, then at the upper end, and [valid] of either is
             the answer; any other outcome is [unknown] (a refutation refutes
             one witness only), or the first refusal when both refuse.  An
             infimum against a lower bound is read by the ranking rule with
             the choice opened universally ([open_infs], below), for the class
             it is proved for, and refused outside it: a lower-bound procedure
             that reads a bound per stationary choice (a certificate per value
             of the choice) is unsound for a real choice, whatever the
             continuity of the operator, and the other lower-bound procedures
             (the almost-sure procedure, the stochastic invariant, the
             geometric acceleration) are not shown to read the choice as
             universally quantified. *)
          let upper =
            match qfl.query with
            | Check { kind = QFL.Problem.UB; _ } | Finite _ -> Some true
            | Check { kind = QFL.Problem.LB; _ } -> Some false
            | DistCheck _ -> None
          in
          let lower_inf = Stdlib.(upper = Some false) && mentions_inf qfl in
          let witnessed =
            match upper with
            | Some upper when QFL.Problem.has_only_mu qfl -> (
                match read_by_witness ~upper ~at:`Lo qfl with
                | None -> None
                | Some lo ->
                    Some
                      [
                        ("lower end", lo);
                        ( "upper end",
                          Option.value_exn (read_by_witness ~upper ~at:`Hi qfl) );
                      ])
            | _ -> None
          in
          match witnessed with
          | Some problems -> by_witness i (sols, pareto_cache) problems
          | None ->
          (* a finiteness query [F args < oo] is asked as the upper-bound
             check [QFL.Problem.check_of_finite] with its own obligation
             dropped ([~finite] below): everything up to the choice of the
             procedure reads it as that check *)
          let finite, qfl =
            match qfl.query with
            | Finite f ->
                (true, { qfl with query = Check (QFL.Problem.check_of_finite f) })
            | Check _ | DistCheck _ -> (false, qfl)
          in
          (* a draw [rnd u in [a, b] ~ p. F] over a constant interval is
             replaced by what it denotes, exactly
             ([QFL.StochBinders.discretise_term]): the finite weighted sum
             when [u] is compared only with constants, else the integral
             [unif r. F'] over the unit interval by the change of variables
             [u = a + (b - a) r], which the bound checker integrates in closed
             form after the templates are substituted (or refuses).  The
             equations keep the same operator, so the same fixpoints. *)
          let qfl, left_why =
            let why = ref [] in
            let rd t =
              let t', w = QFL.StochBinders.discretise_term t in
              why := !why @ w;
              t'
            in
            let preds =
              List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
                  { p with body = rd p.body })
            in
            let query =
              match qfl.query with
              | Check q ->
                  QFL.Problem.Check
                    { q with bound = rd q.bound; args = List.map q.args ~f:rd }
              | q -> q
            in
            ({ QFL.Problem.preds; query }, !why)
          in
          (* an infimum against a lower bound, in the class [open_infs] reads
             (decided here, after the draws over constant intervals are
             discretised), is opened as a universally quantified variable per
             occurrence, and the query goes to the template lower-bound check
             only; outside the class it is refused *)
          let inf_opened, qfl =
            if not lower_inf then ((opened_inf_vars_ref ()) := Set.Poly.empty; (false, qfl))
            else (
              (match inf_lower_bound_outside ~left_why qfl with
              | Some why ->
                  Common.Refusal.refuse
                    "the infimum [inf z in [a, b]. ...] against a lower bound \
                     is read only by the ranking rule with the choice opened \
                     universally, on a least-fixpoint system with no integral, \
                     draw or supremum and no binder in the query: %s"
                    why
              | None -> ());
              let qfl' = open_infs qfl in
              Debug.print ~id:None
              @@ lazy
                   (sprintf
                      "infima read as universally quantified variables \
                       (template lower-bound check only): %s\n"
                      (QFL.Problem.str_of qfl'));
              (true, qfl'))
          in
          (* any other supremum over a real ([sup z. F]) or expectation under
             a density ([rnd z in [a, b] ~ p. F]) has no meaning in this
             solver: nothing below knows the symbols, and an unknown function
             symbol would be read as an uninterpreted function *)
          (* a supremum, for an upper bound of a least fixpoint, is read by
             the template bound check as a universally quantified variable
             ([open_sups]); nothing else reads it *)
          let sup_opened, qfl =
            if
              not
                (problem_mentions
                   ~term_mentions:QFL.StochBinders.term_mentions
                   ~formula_mentions:QFL.StochBinders.formula_mentions qfl)
            then (false, qfl)
            else
              match qfl.query with
              | Check { kind = QFL.Problem.UB; _ }
                when QFL.Problem.has_only_mu qfl
                     && List.for_all left_why ~f:(fun w ->
                            String.is_prefix w ~prefix:"[sup ")
                     && not
                          (List.exists qfl.preds ~f:(fun p ->
                               List.exists (p.annots @ p.arg_constrs)
                                 ~f:QFL.StochBinders.formula_mentions)) ->
                  let qfl' = open_sups qfl in
                  Debug.print ~id:None
                  @@ lazy
                       (sprintf
                          "suprema read as universally quantified variables \
                           (template upper-bound check only): %s\n"
                          (QFL.Problem.str_of qfl'));
                  (true, qfl')
              | _ -> (false, qfl)
          in
          if not sup_opened then (opened_sup_vars_ref ()) := Set.Poly.empty;
          (* off by default: a template-feasibility diagnostic on stderr
             that changes no answer *)
          QflAffineDiag.run_if_enabled qfl;
          if
            problem_mentions ~term_mentions:QFL.StochBinders.term_mentions
              ~formula_mentions:QFL.StochBinders.formula_mentions qfl
          then
            Common.Refusal.refuse
              "the problem uses [sup] or [rnd] in a form this solver does not \
               handle%s"
              (match List.dedup_and_sort left_why ~compare:String.compare with
              | [] -> ""
              | ws -> ": " ^ String.concat ~sep:"; " ws);
          (match qfl.query with
          | Check query -> refuse_ill_formed qfl query
          | Finite _ -> assert false (* turned into its [Check] above *)
          | DistCheck _ ->
              if mentions_unif qfl then
                Common.Refusal.refuse
                  "integrals (unif) are read by the bound checker and the \
                   almost-sure checker only; the distribution check does not \
                   take them");
          (* the exponential-template stage ([QflExpTempl]): on a bound
             query of a least-fixpoint system, a pre-fixpoint [u * prod t^x]
             per cut equation (an upper bound: [valid] of an upper-bound
             query, [invalid] of a lower-bound one), or a post-fixpoint
             beyond the threshold with a ranking supermartingale (a lower
             bound, the verdicts the other way round),
             checked in exact rational arithmetic; its answer is final, and
             anything else leaves the problem to the procedures below
             exactly as it was (the stage changes no state) *)
          let exp_proved =
            match qfl.query with
            | Check query
              when config.qfl.exp_templates.enabled && (not finite)
                   && (not sup_opened) && (not inf_opened)
                   && QFL.Problem.has_only_mu qfl
                   && not (QFL.Problem.has_eparams query) -> (
                let elapsed = Timer.make () in
                (* the finite-table route first ([QflFiniteTable]): an exact
                   value on a finite reachable set decides either kind of
                   query, a threshold equal to the value included; when it
                   declines the templates below run exactly as before *)
                match
                  if config.qfl.exp_templates.finite_table then
                    QflFiniteTable.prove
                      ~certificate:config.qfl.exp_templates.certificate
                      ~log:(fun s -> Debug.print ~id:None s)
                      qfl query
                  else Error "off"
                with
                | Ok (verdict, witness) ->
                    Common.PhaseTime.event
                      (match verdict with
                      | `Valid -> "qfl-finite-table-valid"
                      | `Invalid -> "qfl-finite-table-invalid");
                    Some (verdict, witness, elapsed ())
                | Error why ->
                if config.qfl.exp_templates.finite_table then
                  Debug.print ~id:None
                  @@ lazy (sprintf "[finite-table] not this route: %s\n" why);
                match
                  QflExpTempl.prove
                    ~poly_degree:config.qfl.exp_templates.poly_degree
                    ~poly_lower:config.qfl.exp_templates.poly_lower
                    ~certificate:config.qfl.exp_templates.certificate
                    ~level_saturation_skip:config.qfl.exp_templates.level_saturation_skip
                    ~log:(fun s -> Debug.print ~id:None s)
                    ~lower:config.qfl.exp_templates.lower
                    ~shapes:
                      (List.map config.qfl.exp_templates.shapes ~f:(function
                        | QflConfig.Per_equation -> false
                        | QflConfig.Per_region -> true))
                    ~complement:config.qfl.exp_templates.complement qfl query
                with
                | Ok (verdict, witness) ->
                    Common.PhaseTime.event
                      (match verdict with
                      | `Valid -> "qfl-exp-templates-valid"
                      | `Invalid -> "qfl-exp-templates-invalid");
                    Some (verdict, witness, elapsed ())
                | Error why ->
                    Debug.print ~id:None
                    @@ lazy (sprintf "[exp-templates] not proved: %s" why);
                    None)
            | _ -> None
          in
          match exp_proved with
          | Some (verdict, witness, secs) ->
              let v = match verdict with `Valid -> Verdict.Valid | `Invalid -> Verdict.Invalid in
              Debug.print ~id:None
              @@ lazy
                   (sprintf "[8. Solver result]\nresult: %s\nreason: %s"
                      (match verdict with `Valid -> "valid" | `Invalid -> "invalid")
                      witness);
              print_query_verdict ~print_sol ~top_level:(i >= 0)
                ~weakened:(weakened_by_earlier sols) ~witness:(Some witness)
                v (sprintf "%fs" secs);
              Or_error.return (sols @ [ v ], pareto_cache @ [ None ])
          | None ->
          (* a bound query over integer states is relaxed to the reals before
             anything else reads it, the acceleration's detection included
             (see [relax_to_reals]); one that cannot be relaxed is kept as it
             is, is not given to the detection, and [check_bounds] answers it
             [unknown] *)
          let int_states =
            match qfl.query with
            | Check query -> integer_states qfl query
            | DistCheck _ -> None
            | Finite _ -> assert false (* turned into its [Check] above *)
          in
          (* the same reading whatever [qfl.integer_states] says, for the
             bound checker's raced copy ([check_bounds_refuting]'s
             [int_reading]); computed only where that copy can start *)
          let int_reading =
            match qfl.query with
            | Check query
              when config.qfl.integer_states_raced && Option.is_none int_states
              ->
                integer_states_reading qfl query
            | Check _ | DistCheck _ -> None
            | Finite _ -> assert false (* turned into its [Check] above *)
          in
          (* the bound query as read, before the relaxation below; a
             refutation seeks its precondition's instances over the sorts
             written ([refute_by_negation]) *)
          let as_read_of query =
            match qfl.query with
            | Check q -> q
            | DistCheck _ -> query
            | Finite _ -> assert false (* turned into its [Check] above *)
          in
          let relaxed ~widen_guards =
            match qfl.query with
            | Check query -> (
                match relax_to_reals ~widen_guards qfl query with
                | Ok (qfl, _) -> qfl
                | Error _ -> qfl)
            | DistCheck _ -> qfl
            | Finite _ -> assert false (* turned into its [Check] above *)
          in
          (* [dispatch ?wide qfl]: every route below, on the relaxed problem
             [qfl]; [wide], the same query relaxed with the wide reading when
             [qfl] is its narrow relaxation, is passed to the bound checker's
             race ([check_bounds_refuting]) *)
          let dispatch ?wide qfl =
          let detections =
            if config.qfl.enable_geometric_pla && not (mentions_int qfl) then
              QFL.Accel.detect_geometric qfl
            else []
          in
          if config.qfl.enable_geometric_pla && not (List.is_empty detections) then
            Debug.print ~id:None
            @@ lazy
                 (let accel_problem = QFL.Accel.accelerate_applicable qfl in
                  let accel_template_config =
                    QFL.Accel.
                      {
                        num_conds = config.qfl.templates.prefp.num_conds;
                        use_orig_ite = config.qfl.templates.prefp.use_orig_ite;
                        cond_degree = config.qfl.templates.prefp.cond_degree;
                        term_degree = config.qfl.templates.prefp.term_degree;
                      }
                  in
                  sprintf
                    "[3. PLA detection]\n\
                     %s\n\
                     %s\n\
                     [4. Accelerated operator]\n\
                     %s\n\
                     %s\n"
                    (QFL.Accel.str_of_detections detections)
                    (QFL.Accel.str_of_geo_expectations
                    @@ QFL.Accel.geo_expectations_of_detections detections)
                    (QFL.Accel.str_of_accel_problem accel_problem)
                    (QFL.Accel.str_of_accel_formula_debug accel_template_config
                       accel_problem));
          let qfl =
            if true (*ToDo*) then qfl
            else (* this may cause size explosion? *)
              let qfl = QFL.Problem.simplify qfl in
              Debug.print ~id:None
              @@ lazy (sprintf "simplified: %s\n" @@ QFL.Problem.str_of qfl);
              qfl
          in
          match qfl.query with
          | Finite _ -> assert false (* turned into its [Check] above *)
          (* the finiteness query: the template upper-bound route only, with
             no query obligation (a real-valued pre-fixpoint is finite
             everywhere it is asked); no refutation is tried, since the
             negation, an infinite value, is not a bound this checker proves,
             and the clause and almost-sure routes ask a bound *)
          | Check query when finite ->
              check_bounds ~finite ~print_sol ~int_states
                (i, sols, pareto_cache) qfl query
          (* existential parameters (parameter synthesis) are read by the
             almost-sure procedure only, whose synthesis takes them as
             unknowns beside the template coefficients; every other
             procedure would read them as free, that is universal, and
             answer a different question; a problem whose suprema were
             opened is the template upper-bound check's alone (below), so
             existential parameters there are refused rather than read as
             universal *)
          | Check query when QFL.Problem.has_eparams query -> (
              if sup_opened then
                Common.Refusal.refuse
                  "existential parameters are decided by the almost-sure \
                   procedure only, which does not read [sup]";
              match QFL.UnitInterval.check qfl with
              | Ok () ->
                  check_bounds_by_almost_sure ~print_sol
                    ~as_read:(as_read_of query) (sols, pareto_cache) qfl query
              | Error reason ->
                  Common.Refusal.refuse
                    "existential parameters are decided by the almost-sure \
                     procedure only, which reads [0,1]-valued systems: %s"
                    reason)
          (* a problem whose suprema were opened: the template upper-bound
             check only (see [open_sups]: no refutation, no other route) *)
          | Check query when sup_opened ->
              check_bounds ~print_sol ~int_states (i, sols, pareto_cache) qfl
                query
          (* a lower-bound problem whose infima were opened: the template
             lower-bound check only, the ranking rule with the post-fixpoint,
             pre-fixpoint and ranking obligations stated for every value of
             the opened variables (see [open_infs]: no refutation, no
             almost-sure procedure, no other route) *)
          | Check query when inf_opened ->
              check_bounds ~print_sol ~int_states (i, sols, pareto_cache) qfl
                query
          (* the ICFP 2024 clause route for an upper bound of a
             least-fixpoint system, when configured; [Adm_first] falls back
             to the template route on anything but [valid] *)
          | Check query
            when (match query.kind with
                 | QFL.Problem.UB -> QFL.Problem.has_only_mu qfl
                 | LB ->
                     Result.is_ok (QFL.UnitInterval.check qfl)
                     && (QFL.Problem.has_only_mu qfl
                        || QFL.Problem.has_only_nu qfl))
                 && not
                      (match config.qfl.adm_clauses with
                      | Adm_off -> true
                      | Adm_only | Adm_first -> false) ->
              let fallback =
                match config.qfl.adm_clauses with
                | Adm_first ->
                    Some
                      (fun () ->
                        if QFL.Problem.has_only_mu qfl then
                          check_bounds_refuting ?wide ?int_reading ~print_sol
                            ~int_states ~as_read:(as_read_of query)
                            ~almost_sure:true
                            (i, sols, pareto_cache) qfl query
                        else
                          check_bounds_by_almost_sure ~print_sol ~as_read:(as_read_of query)
                            (sols, pareto_cache) qfl query)
                | Adm_off | Adm_only -> None
              in
              check_ub_by_adm_clauses ~print_sol ~as_read:(as_read_of query) ?fallback
                (sols, pareto_cache)
                qfl query
          | Check query
            when (not (QFL.Problem.has_only_mu qfl))
                 && Result.is_ok (QFL.UnitInterval.check qfl) ->
              check_bounds_by_almost_sure ~print_sol ~as_read:(as_read_of query)
                (sols, pareto_cache) qfl query
          (* a [0,1] system with least fixpoints only: both procedures apply,
             in the order [unit_backend] says, or [value_one_backend] for the
             query [F t >= 1] ([value_one_lower_bound], decided from the
             query's shape before any solver call); the first one's verdict
             is kept unless it is unsettled, and only the verdict kept is
             printed and counted *)
          | Check query when Result.is_ok (QFL.UnitInterval.check qfl) -> (
              let backend =
                match config.qfl.value_one_backend with
                | Some backend when value_one_lower_bound query ->
                    Common.PhaseTime.event "qfl-value-one-route";
                    backend
                | Some _ | None -> config.qfl.unit_backend
              in
              (* the lower-bound procedure's refutation tries the
                 almost-sure procedure on the negation only when that
                 procedure is not run on the query anyway; under
                 [Lower_bound_first] that refutation is the third step below
                 ([refute_after]), so that the almost-sure procedure's proof
                 attempt is reached before it: on many queries the
                 refutation by the almost-sure procedure on the negation
                 runs until the run's limit and the proof attempt would
                 never start *)
              (* under [Lower_bound_first] the first attempt also tries the
                 almost-sure proof of the bound itself
                 ([bound_by_almost_sure]), raced beside it: that proof is the
                 one the second attempt would make, made before the
                 refutation's search for a false negation can spend the
                 run's limit; it changes no verdict, only whether the proof
                 is reached in time *)
              let lower () =
                check_bounds_refuting ?wide ?int_reading
                  ~bound_by_almost_sure:
                    (match backend with
                    | Lower_bound_first -> true
                    | Lower_bound_only | Almost_sure_first | Almost_sure_only ->
                        false)
                  ~print_sol ~int_states ~as_read:(as_read_of query)
                  ~almost_sure:
                    (match backend with
                    | Lower_bound_only -> true
                    | Lower_bound_first | Almost_sure_first
                    | Almost_sure_only ->
                        false)
                  (i, sols, pareto_cache) qfl query
              in
              (* [refute_after ()]: under [Lower_bound_first], when neither
                 attempt settles the query, the refutation the
                 [Lower_bound_only] procedure makes and the first attempt
                 left out: [refute_by_negation] with [negation_prover]
                 (the bound checker, then the almost-sure procedure, on
                 the negation at the precondition's instances), run from
                 this process, whose state the two attempts (each in
                 forked copies or on held-back lines) did not change.  The
                 almost-sure attempt's own refutation picks its instances
                 differently and missed a refutation this one finds (a
                 program that diverges from some initial states only,
                 refuted by [Lower_bound_only] in every run and by the
                 almost-sure attempt in none of five). *)
              let refute_after () =
                let elapsed = Timer.make () in
                let why =
                  if config.qfl.refute_by_negation then
                    refute_by_negation
                      ~prove:
                        (negation_prover ~print_sol ~int_states
                           ~almost_sure:true (i, sols, pareto_cache) qfl)
                      ~as_read:(as_read_of query) query
                  else None
                in
                let v =
                  if Option.is_some why then Verdict.Invalid else Verdict.Unknown
                in
                PCSatCommon.ForkedQuery.race_log (sprintf "refute-after v=%s" (Verdict.str_of v));
                Debug.print ~id:None
                @@ lazy
                     (sprintf "[8. Solver result]\nresult: %s%s"
                        (Verdict.str_of v)
                        (match why with
                        | Some why -> "\nreason: " ^ why
                        | None -> ""));
                print_query_verdict ~print_sol ~top_level:(i >= 0)
                  ~weakened:(weakened_by_earlier sols) v
                  (sprintf "%fs" (elapsed ()));
                Or_error.return (sols @ [ v ], pareto_cache @ [ None ])
              in
              let almost_sure () =
                check_bounds_by_almost_sure ~print_sol ~as_read:(as_read_of query)
                  (sols, pareto_cache) qfl query
              in
              (* each attempt's verdict line is held back; the tally is reset
                 to what it was before the attempt and the kept attempt's
                 verdict re-added, so each query counts once *)
              let run ?third first second =
                let saved = !(verdicts_printed_ref ()) in
                (* a refusal counts as [unknown] here *)
                let keep (res, v, line, _) =
                  (verdicts_printed_ref ()) := saved @ Option.to_list v;
                  emit_deferred line;
                  res
                in
                let ((_, v1, _, refused1) as a1) =
                  attempt_deferred ~sols ~pareto_cache first
                in
                PCSatCommon.ForkedQuery.race_log
                  (sprintf "value-one first v=%s refused=%b"
                     (match v1 with Some v -> Verdict.str_of v | None -> "none")
                     (Option.is_some refused1));
                let settled =
                  match v1 with
                  | Some v -> is_settled v || Stdlib.(v = Verdict.Invalid)
                  | None -> false
                in
                (* the first attempt's own outcome: its verdict line, or its
                   refusal re-raised as the procedure alone would have *)
                let first_outcome () =
                  match refused1 with Some exn -> raise exn | None -> keep a1
                in
                match second with
                | Some second when not settled -> (
                    (* the second attempt's answer is kept, unless it is a
                       refusal: then the first attempt's outcome stands, so
                       that under [Lower_bound_first] a query the almost-sure
                       procedure does not settle answers exactly what the
                       lower-bound procedure alone answers (a refusal of the
                       second read as [unknown] made a sample guard the
                       bound checker cannot integrate answer [unknown]
                       instead of the refusal naming that guard, and passing
                       the second's refusal through turned the first's
                       [unknown] into that refusal) *)
                    let after_second () =
                      let a2 = attempt_deferred ~sols ~pareto_cache second in
                      (let _, v2, _, r2 = a2 in
                       PCSatCommon.ForkedQuery.race_log
                         (sprintf "value-one second v=%s refused=%b"
                            (match v2 with Some v -> Verdict.str_of v | None -> "none")
                            (Option.is_some r2)));
                      match a2 with
                      | _, _, _, Some _ -> `First
                      | (_, Some v2, _, _) as a2
                        when is_settled v2 || Stdlib.(v2 = Verdict.Invalid) ->
                          `Settled a2
                      | a2 -> `Unsettled a2
                    in
                    (* the third step's [invalid] is kept; otherwise what
                       the two attempts gave stands *)
                    let refuted () =
                      match third with
                      | None -> None
                      | Some third -> (
                          match attempt_deferred ~sols ~pareto_cache third with
                          | (_, Some Verdict.Invalid, _, None) as a3 -> Some a3
                          | _ -> None)
                    in
                    match after_second () with
                    | `Settled a2 -> keep a2
                    | `First -> (
                        match refuted () with
                        | Some a3 -> keep a3
                        | None -> first_outcome ())
                    | `Unsettled a2 -> (
                        match refuted () with Some a3 -> keep a3 | None -> keep a2))
                | _ -> first_outcome ()
              in
              (* a single procedure is called as it is, so that its
                 refusals and its own verdict line reach the user unchanged *)
              match backend with
              | Lower_bound_first ->
                  run ~third:refute_after lower (Some almost_sure)
              | Almost_sure_first -> run almost_sure (Some lower)
              | Lower_bound_only -> lower ()
              | Almost_sure_only -> almost_sure ())
          | Check query ->
              check_bounds_refuting ?wide ?int_reading ~print_sol ~int_states
                ~as_read:(as_read_of query) ~almost_sure:false
                (i, sols, pareto_cache) qfl query
          | DistCheck query -> check_dist_bounds ~print_sol qfl query
          in
          (* A second reading of the integer comparisons when the first one
             settles nothing ([qfl.int_guards_wide_retry]).

             Contract.  Assumes the query was relaxed with the narrow reading
             (an integer [a >= b] kept as [a >= b] over the reals).
             Guarantees: when that attempt answers [valid] or [invalid], or is
             refused, its outcome is returned unchanged; otherwise the whole
             procedure is run once more on the problem relaxed with the wide
             reading ([a >= b] as [a + 1 > b]: see [QFL.RelaxReals.relaxers]),
             and its verdict is kept only when it settles the query, the first
             attempt's line otherwise.  The query counts once and only the
             kept attempt's verdict line is printed.

             Why it is sound.  Each reading agrees with the input at every
             integer state, which is all the relaxation's contract asks
             ([QFL.RelaxReals]'s header), so a verdict of either attempt is
             a verdict of the integer problem.

             Why both.  Over the reals a reading is a choice of where the
             value jumps between neighbouring integers, and an affine
             certificate fits only one of the two.  The countdown [P x =mu if
             x >= 1 then Q x x else 1] (inner loop [y] survives each step with
             probability 1/2) has, read narrowly, the value 1/2 on all of
             [1, 2) and 1/8 on [2, 3), so no affine pre-fixpoint has [P 3 <=
             1/10]; read wide ([x > 0]) the value is 1/8 on (2, 3] and the
             affine [7/10 - x/5] is a pre-fixpoint.  A guard keeping a choice
             weight in [0,1] is the opposite case: read wide it admits real
             states whose weight leaves [0,1], and only the narrow reading
             proves the bound -- so the narrow reading stays first. *)
          match qfl.query with
          | Check query
            when config.qfl.int_guards_wide_retry
                 && (not (widen_guards_for query))
                 && QFL.RelaxReals.has_int_comparison qfl query -> (
              let saved = !(verdicts_printed_ref ()) in
              let keep (res, v, line, _) =
                (verdicts_printed_ref ())
                := saved @ if i >= 0 then Option.to_list v else [];
                emit_deferred line;
                res
              in
              let settles = function
                | Some v -> is_settled v || Stdlib.(v = Verdict.Invalid)
                | None -> false
              in
              (* the wide relaxation, also raced beside the narrow attempt
                 (see [check_bounds_refuting]'s [wide]); none when the query
                 is not relaxable, where the narrow attempt reads the input
                 as it is *)
              let wide =
                match relax_to_reals ~widen_guards:true qfl query with
                | Ok (wide, _) -> Some wide
                | Error _ -> None
              in
              let ((_, v1, _, refused1) as a1) =
                attempt_deferred ~sols ~pareto_cache (fun () ->
                    dispatch ?wide (relaxed ~widen_guards:false))
              in
              match refused1 with
              | Some exn ->
                  (verdicts_printed_ref ()) := saved;
                  raise exn
              | None when settles v1 -> keep a1
              | None ->
                  Common.PhaseTime.event "qfl-int-guards-wide-retry";
                  ActCensus.note "qfl.int_guards_wide_retry";
                  (* in a portfolio's stage, the next stage starts now, beside
                     the wide attempt, rather than after it: the wide attempt
                     settles few of the queries it is tried on, and an input
                     the next stage answers was otherwise kept waiting for the
                     whole attempt (no effect outside a portfolio or in its
                     last stage; the answer is whichever copy settles first,
                     each one sound) *)
                  Common.SequentialPortfolio.release_next ();
                  Debug.print ~id:None
                  @@ lazy
                       "[retry] the narrow reading of the integer comparisons \
                        did not settle the query; the wide reading";
                  let ((_, v2, _, refused2) as a2) =
                    attempt_deferred ~sols ~pareto_cache (fun () ->
                        dispatch (relaxed ~widen_guards:true))
                  in
                  if Option.is_none refused2 && settles v2 then keep a2
                  else keep a1)
          | Check query -> dispatch (relaxed ~widen_guards:(widen_guards_for query))
          | DistCheck _ -> dispatch qfl
          | Finite _ -> assert false (* turned into its [Check] above *)
    (* [by_witness i (sols, pareto_cache) problems]: the query asked of each
       witness problem in turn (see [solve_one]), each verdict line held back;
       the first [valid] is printed and counted, with no pareto-cache entry
       (its certificate is one of the rewritten system) *)
    and by_witness i (sols, pareto_cache) problems =
      let saved = !(verdicts_printed_ref ()) in
      let elapsed = Timer.make () in
      (* [first]: the first attempt's refusal, passed on only when every
         attempt refused ([all_refused]) *)
      let rec attempt ~first ~all_refused = function
        | [] -> (
            (verdicts_printed_ref ()) := saved;
            match first with
            | Some exn when all_refused -> raise exn
            | _ ->
                Debug.print ~id:None
                @@ lazy
                     "[8. Solver result]\nresult: unknown\nreason: no witness \
                      problem was proved";
                print_query_verdict ~print_sol ~top_level:(i >= 0)
                  ~weakened:(weakened_by_earlier sols) Verdict.Unknown
                  (sprintf "%fs" (elapsed ()));
                Or_error.return (sols @ [ Verdict.Unknown ], pareto_cache @ [ None ]))
        | (label, qfl) :: rest -> (
            Debug.print ~id:None
            @@ lazy
                 (sprintf "[witness] the binders at the %s of their intervals: %s\n"
                    label (QFL.Problem.str_of qfl));
            let res, v, line, refused =
              attempt_deferred ~sols ~pareto_cache (fun () ->
                  solve_one i (Or_error.return (sols, pareto_cache)) qfl)
            in
            match (v, refused) with
            | Some Verdict.Valid, None ->
                (verdicts_printed_ref ()) :=
                  (saved @ if i >= 0 then [ Verdict.Valid ] else []);
                emit_deferred line;
                Or_error.map res ~f:(fun (sols', pcs) ->
                    (sols', List.drop_last_exn pcs @ [ None ]))
            | _ ->
                (verdicts_printed_ref ()) := saved;
                attempt
                  ~first:(if Option.is_some first then first else refused)
                  ~all_refused:(all_refused && Option.is_some refused)
                  rest)
      in
      attempt ~first:None ~all_refused:true problems
    in
    let res =
      List.foldi qfls ~init:(Or_error.return ([], [])) ~f:solve_one
    in
    print_run_summary ~print_sol;
    res

  let with_fresh_run_state f =
    let outer = Domain.DLS.get run_state in
    Timer.protect
      ~finally:(fun () -> Domain.DLS.set run_state outer)
      (fun () ->
        Domain.DLS.set run_state (fresh_run_state ());
        f ())

  let solve_qfl ?(print_sol = false) qfls =
    with_fresh_run_state (fun () -> solve_qfl_in_state ~print_sol qfls)
end
