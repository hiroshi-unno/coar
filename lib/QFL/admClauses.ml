(* Upper bounds of least-fixpoint QFL systems as admissible/integrable Horn
   clauses (Kura and Unno, "Automated Verification of Higher-Order
   Probabilistic Programs via a Dependent Refinement Type System", ICFP 2024),
   to be solved by a predicate constraint solver that chooses and grows its
   own templates.

   The reduction (Park induction).  Each function [X] gets an admissible
   predicate [Adm_X(x, v)], read as "v <= U_X(x)" for an unknown function
   [U_X]; a solution is a down-set in [v].  A body becomes one clause per path
   through its conditionals:
       guards /\ Adm_Y1(t1, v1) /\ ... /\ Adm_Yn(tn, vn)
         ==> Adm_X(x, w1 v1 + ... + wn vn + c)
   which says [body_X(U) <= U_X] at [x]: every application [Y t] is replaced
   by a value [v] the premise bounds by [U_Y(t)], and the body is monotone in
   them (constant non-negative weights).  An integral [unif r. F] gets an
   integrable predicate [I(z, y, v)] ([z] the free state variables of [F]),
   defined by the clauses of [F] with head [I(z, r, ...)] under
   [0 <= r <= 1], and read back as [I(z, 1/2, w)]: an integrable predicate's
   template is affine in [y], so its value at [1/2] is its integral over
   [0, 1], which bounds the integral of [F] from above.  The query
   [X t <= b] is the goal [Adm_X(t, v) ==> v <= b].

   What a solution proves: the down-sets' bounds [U] form a pre-fixpoint of
   the equations, which is above the least fixpoint (Park), so [X t <= U_X(t)
   <= b].  This is the ICFP 2024 paper's soundness argument specialised to
   first-order equations; admissibility is not needed here, since no fixpoint
   rule is applied to the unknowns themselves.  A solver's failure to find one
   proves nothing (the class has no refutation in the solver).

   Accepted: least fixpoints only, bodies affine in the applications (constant
   non-negative weights, any non-negative constants, conditionals with guards
   free of applications, integrals) and [max] of such bodies (demonic choice,
   one clause per argument); everything else is refused with the
   reason. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

exception Unsupported of string

let unsupported fmt = ksprintf (fun s -> raise (Unsupported s)) fmt

type path = { conds : Formula.t list; prems : Formula.t list; expr : Term.t }

let adm_pvar name = Ident.Pvar ("Adm_" ^ Ident.name_of_tvar name)

(* the clauses, the kind of each predicate and its argument sorts *)
type t = {
  clauses : Formula.t list;
  kinds : (Ident.tvar * (Kind.t * Sort.t list)) list;
}

let translate (qfl : Problem.t) (query : Problem.check) : t =
  if not (Problem.has_only_mu qfl) then
    unsupported "a greatest fixpoint: Park induction bounds least fixpoints";
  let pvars = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let arg_sorts =
    Map.Poly.of_alist_exn
    @@ List.map qfl.preds ~f:(fun (p : Pred.t) ->
        (p.name, List.map p.args ~f:snd))
  in
  let mentions t =
    Set.exists (Term.fvar_apps_of t) ~f:(function
      | Term.FunApp (FVar (f, _, _), _, _) -> Set.mem pvars f
      | _ -> false)
    || Set.exists (Term.tvs_of t) ~f:(Set.mem pvars)
  in
  let fresh_v =
    let n = ref 0 in
    fun prefix ->
      incr n;
      Ident.Tvar (sprintf "%s%d" prefix !n)
  in
  let extra = ref [] and kinds = ref [] in
  let adm_atom name args v =
    let sorts = Map.Poly.find_exn arg_sorts name @ [ T_real.SReal ] in
    Formula.mk_atom @@ Atom.mk_pvar_app (adm_pvar name) sorts (args @ [ v ])
  in
  let clause conds prems head =
    match conds @ prems with
    | [] -> head
    | ps -> Formula.mk_imply (Formula.and_of ps) head
  in
  let rec lin t : path list =
    if (not (mentions t)) && not (Unif.is_unif t) then
      [ { conds = []; prems = []; expr = t } ]
    else
      match t with
      | Term.FunApp (FVar (f, _, _), args, _) when Set.mem pvars f ->
          let v = fresh_v "v_" in
          let vt = Term.mk_var v T_real.SReal in
          [ { conds = []; prems = [ adm_atom f args vt ]; expr = vt } ]
      | Term.Var (f, _, _) when Set.mem pvars f ->
          let v = fresh_v "v_" in
          let vt = Term.mk_var v T_real.SReal in
          [ { conds = []; prems = [ adm_atom f [] vt ]; expr = vt } ]
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
          if mentions c then
            unsupported "a guard applying a function: %s" (Term.str_of c);
          let g = Formula.of_bool_term c in
          List.map (lin a) ~f:(fun p -> { p with conds = g :: p.conds })
          @ List.map (lin b) ~f:(fun p ->
              { p with conds = Formula.mk_neg g :: p.conds })
      (* [U >= max(a, b)] is [U >= a] and [U >= b], and sums, non-negative
         weights and conditionals distribute over [max], so each argument
         gives its own paths, every one of which becomes a clause; [min]
         would need a disjunction of clauses and is refused *)
      | Term.FunApp (FVar (Ident.Tvar "max", _, _), args, _)
        when not (List.is_empty args) ->
          List.concat_map args ~f:lin
      | Term.FunApp ((T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
          List.concat_map (lin a) ~f:(fun pa ->
              List.map (lin b) ~f:(fun pb ->
                  {
                    conds = pa.conds @ pb.conds;
                    prems = pa.prems @ pb.prems;
                    expr = T_real.mk_radd pa.expr pb.expr;
                  }))
      | Term.FunApp ((T_real.RMul | T_num.NMul _), [ a; b ], _) ->
          let scale k u =
            List.map (lin u) ~f:(fun p ->
                { p with expr = T_real.mk_rmul k p.expr })
          in
          if (not (mentions a)) && not (Unif.is_unif a) then scale a b
          else if (not (mentions b)) && not (Unif.is_unif b) then scale b a
          else unsupported "a product of two applications: %s" (Term.str_of t)
      | t when Unif.is_unif t ->
          let r, body = Option.value_exn (Unif.let_unif t) in
          let z =
            Set.to_list
            @@ Set.filter (Term.term_sort_env_of body) ~f:(fun (x, _) ->
                (not (Ident.tvar_equal x r)) && not (Set.mem pvars x))
          in
          let ipvar = Ident.mk_fresh_pvar ~prefix:(Some "Integ_") () in
          let sorts = List.map z ~f:snd @ [ T_real.SReal; T_real.SReal ] in
          let zt = List.map z ~f:(fun (x, s) -> Term.mk_var x s) in
          kinds := (Ident.pvar_to_tvar ipvar, (Kind.Integ, sorts)) :: !kinds;
          let rv = Term.mk_var r T_real.SReal in
          List.iter (lin body) ~f:(fun p ->
              extra :=
                clause
                  (Formula.geq rv (T_real.rzero ())
                  :: Formula.leq rv (T_real.rone ())
                  :: p.conds)
                  p.prems
                  (Formula.mk_atom
                  @@ Atom.mk_pvar_app ipvar sorts (zt @ [ rv; p.expr ]))
                :: !extra);
          let w = fresh_v "w_" in
          let wt = Term.mk_var w T_real.SReal in
          [
            {
              conds = [];
              prems =
                [
                  Formula.mk_atom
                  @@ Atom.mk_pvar_app ipvar sorts
                       (zt @ [ T_real.mk_real Q.(one / of_int 2); wt ]);
                ];
              expr = wt;
            };
          ]
      | _ ->
          unsupported "the term %s is outside the affine fragment"
            (Term.str_of t)
  in
  let body_clauses =
    List.concat_map qfl.preds ~f:(fun (p : Pred.t) ->
        kinds :=
          ( Ident.pvar_to_tvar (adm_pvar p.name),
            ( Kind.Adm Kind.Adm_expectation,
              List.map p.args ~f:snd @ [ T_real.SReal ] ) )
          :: !kinds;
        let args = List.map p.args ~f:(fun (x, s) -> Term.mk_var x s) in
        List.map (lin p.body) ~f:(fun path ->
            clause
              (p.arg_constrs @ path.conds)
              path.prems
              (adm_atom p.name args path.expr)))
  in
  let goal =
    match query.kind with
    | Problem.LB ->
        unsupported "a lower bound: Park induction proves upper bounds"
    | UB ->
        let v = Term.mk_var (fresh_v "q_") T_real.SReal in
        let concl =
          if query.strict then Formula.lt v query.bound
          else Formula.leq v query.bound
        in
        clause
          (Option.to_list query.left)
          [ adm_atom query.name query.args v ]
          concl
  in
  { clauses = (goal :: body_clauses) @ !extra; kinds = List.rev !kinds }

(* [to_pcsp tr]: the clauses as a predicate constraint problem, every free
   term variable of a clause universally quantified in it *)
let to_pcsp (tr : t) =
  let clauses =
    List.map tr.clauses ~f:(fun phi ->
        let senv = Set.to_list (Formula.term_sort_env_of phi) in
        if List.is_empty senv then phi else Formula.forall senv phi)
  in
  let exi_senv =
    Map.Poly.of_alist_exn
    @@ List.map tr.kinds ~f:(fun (x, (_, sorts)) ->
        (x, Sort.mk_fun (sorts @ [ T_bool.SBool ])))
  in
  let kind_map =
    Map.Poly.of_alist_exn @@ List.map tr.kinds ~f:(fun (x, (k, _)) -> (x, k))
  in
  PCSP.Problem.make clauses
    SMT.Problem.
      {
        decl_reading = SMT.Problem.Synthesize;
        lifted_universals = Map.Poly.empty;
        candidates = Map.Poly.empty;
        uni_sort = Set.Poly.empty;
        uni_senv = Map.Poly.empty;
        exi_senv;
        dep_map = Map.Poly.empty;
        kind_map;
        fenv = Map.Poly.empty;
        dtenv = Map.Poly.empty;
      }

(** {2 Lower bounds of [0,1] systems}

    [translate_lower qfl query]: a lower-bound query on an alternation-free
    [0,1] system (each strongly connected group of equations of one kind is not
    checked here: the caller passes least-fixpoint-only or
    greatest-fixpoint-only systems) as clauses over two families:
    - [Lo_X(x, v)], a liberal admissible predicate (an up-set, read "v >=
      L_X(x)"): one clause per path of each body, as for Park, the fact
      [Lo_X(x, 1)] (an empty up-set satisfies every clause and would read as an
      infinite [L]), and the goal [Lo_X(t, v) ==> v >= b];
    - [R_X(x, v)], an admissible predicate ("v <= rho_X(x)") with one clause per
      path of the body's difference function (constants dropped) whose head adds
      1 for a least fixpoint and 0 for a greatest one. A solution gives a
      post-fixed point [L] of the greatest-fixpoint version and a ranking that
      makes the least and greatest solutions coincide among [0,1]-valued
      functions (Kura's notes on QFL, the lower-bound certificate), so
      [X t >= L_X(t) >= b]. With [restrict] (the default) every family is stated
      for the restriction E' of the system to a region [Inv_X], an unknown
      ordinary predicate: inside it the clauses above, outside it [L_X <= 0] and
      [rho_X >= 1] (or [0] for a greatest fixpoint), the body of E' being 0
      there. E' is below the system, so a lower bound of E' is one of the
      system, and the ranking need exist only where the region is: this is the
      stochastic-invariant method (a run that leaves the region counts as 0),
      and it is what a walk with an infinite expected hitting time needs. [rho]
      must be finite: its predicates are of kind [Adm Adm_finite], whose
      template has no factor on [v] that could be 0 (an infinite bound satisfies
      every ranking clause). An integral becomes an integrable predicate in both
      families: as it is for the ranking, and on one minus the value for [Lo]
      (see [paths]). *)
let translate_lower ?(restrict = true) (qfl : Problem.t) (query : Problem.check)
    : t =
  (match UnitInterval.check qfl with
  | Ok () -> ()
  | Error why -> unsupported "not a [0,1] system: %s" why);
  if not (Problem.has_only_mu qfl || Problem.has_only_nu qfl) then
    unsupported "a system with both fixpoints (alternation not checked here)";
  let pvars = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let arg_sorts =
    Map.Poly.of_alist_exn
    @@ List.map qfl.preds ~f:(fun (p : Pred.t) ->
        (p.name, List.map p.args ~f:snd))
  in
  let fresh =
    let n = ref 0 in
    fun prefix ->
      incr n;
      Ident.Tvar (sprintf "%s%d" prefix !n)
  in
  let atom prefix name args v =
    let sorts = Map.Poly.find_exn arg_sorts name @ [ T_real.SReal ] in
    Formula.mk_atom
    @@ Atom.mk_pvar_app
         (Ident.Pvar (prefix ^ Ident.name_of_tvar name))
         sorts (args @ [ v ])
  in
  let clause ps head =
    match ps with [] -> head | ps -> Formula.mk_imply (Formula.and_of ps) head
  in
  let kinds = ref [] and extra = ref [] in
  (* [paths prefix ~lower t]: the paths of a body for the family [prefix]:
     guards, premises, and the value as a term in the values the premises
     bound.  An integral [unif r. F] becomes an integrable predicate
     [I(z, y, u)], defined by the paths of [F] under [0 <= r <= 1] and read
     back at [y = 1/2].  For an upper bound ([lower = false], the ranking) [u]
     is the integrand's value: the predicate bounds it from above by a
     function affine in [y], whose value at [1/2] is its integral.  For a
     lower bound ([lower = true], the post-fixed point [Lo]) [u] is one minus
     the integrand's value, so the same predicate bounds the integrand from
     below by [1 - N], affine in [y], and the integral is read as [1 - u]; the
     values of [Lo] lie in [0, 1], so [u >= 0] as an integrable predicate
     requires. *)
  let rec paths prefix ~lower t =
    let mentions t =
      Set.exists (Term.fvar_apps_of t) ~f:(function
        | Term.FunApp (FVar (f, _, _), _, _) -> Set.mem pvars f
        | _ -> false)
      || Set.exists (Term.tvs_of t) ~f:(Set.mem pvars)
    in
    if (not (mentions t)) && not (Unif.is_unif t) then [ ([], [], t) ]
    else
      match t with
      | Term.FunApp (FVar (f, _, _), args, _) when Set.mem pvars f ->
          let v = Term.mk_var (fresh "v_") T_real.SReal in
          [ ([], [ atom prefix f args v ], v) ]
      | Term.Var (f, _, _) when Set.mem pvars f ->
          let v = Term.mk_var (fresh "v_") T_real.SReal in
          [ ([], [ atom prefix f [] v ], v) ]
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
          let g = Formula.of_bool_term c in
          List.map (paths prefix ~lower a) ~f:(fun (cs, ps, e) ->
              (g :: cs, ps, e))
          @ List.map (paths prefix ~lower b) ~f:(fun (cs, ps, e) ->
              (Formula.mk_neg g :: cs, ps, e))
      | Term.FunApp ((T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
          List.concat_map (paths prefix ~lower a) ~f:(fun (ca, pa, ea) ->
              List.map (paths prefix ~lower b) ~f:(fun (cb, pb, eb) ->
                  (ca @ cb, pa @ pb, T_real.mk_radd ea eb)))
      | Term.FunApp ((T_real.RMul | T_num.NMul _), [ k; u ], _)
        when (not (mentions k)) && not (Unif.is_unif k) ->
          List.map (paths prefix ~lower u) ~f:(fun (c, p, e) ->
              (c, p, T_real.mk_rmul k e))
      | Term.FunApp ((T_real.RMul | T_num.NMul _), [ u; k ], _)
        when (not (mentions k)) && not (Unif.is_unif k) ->
          List.map (paths prefix ~lower u) ~f:(fun (c, p, e) ->
              (c, p, T_real.mk_rmul k e))
      | t when Unif.is_unif t ->
          let r, body = Option.value_exn (Unif.let_unif t) in
          let z =
            Set.to_list
            @@ Set.filter (Term.term_sort_env_of body) ~f:(fun (x, _) ->
                (not (Ident.tvar_equal x r)) && not (Set.mem pvars x))
          in
          let ipvar =
            Ident.mk_fresh_pvar ~prefix:(Some ("Integ" ^ prefix)) ()
          in
          let isorts = List.map z ~f:snd @ [ T_real.SReal; T_real.SReal ] in
          let zt = List.map z ~f:(fun (x, s) -> Term.mk_var x s) in
          kinds := (Ident.pvar_to_tvar ipvar, (Kind.Integ, isorts)) :: !kinds;
          let rv = Term.mk_var r T_real.SReal in
          let flip e = if lower then T_real.mk_rsub (T_real.rone ()) e else e in
          List.iter (paths prefix ~lower body) ~f:(fun (cs, ps, e) ->
              extra :=
                clause
                  (Formula.geq rv (T_real.rzero ())
                  :: Formula.leq rv (T_real.rone ())
                  :: (cs @ ps))
                  (Formula.mk_atom
                  @@ Atom.mk_pvar_app ipvar isorts (zt @ [ rv; flip e ]))
                :: !extra);
          let u = Term.mk_var (fresh "u_") T_real.SReal in
          [
            ( [],
              [
                Formula.mk_atom
                @@ Atom.mk_pvar_app ipvar isorts
                     (zt @ [ T_real.mk_real Q.(one / of_int 2); u ]);
              ],
              flip u );
          ]
      | _ ->
          unsupported "the term %s is outside the affine fragment"
            (Term.str_of t)
  in
  let clauses =
    List.concat_map qfl.preds ~f:(fun (p : Pred.t) ->
        let sorts = List.map p.args ~f:snd @ [ T_real.SReal ] in
        kinds :=
          ( Ident.Tvar ("Lo_" ^ Ident.name_of_tvar p.name),
            (Kind.Adm Kind.Adm_liberal, sorts) )
          :: ( Ident.Tvar ("R_" ^ Ident.name_of_tvar p.name),
               (Kind.Adm Kind.Adm_finite, sorts) )
          :: !kinds;
        let args = List.map p.args ~f:(fun (x, s) -> Term.mk_var x s) in
        (* the region [Inv_X] of the restriction E': inside it the body is
           the equation's own, outside it 0; an ordinary predicate, so
           [Inv_X = true] gives back the unrestricted certificate *)
        let inv_pvar = Ident.Pvar ("Inv_" ^ Ident.name_of_tvar p.name) in
        let inv_sorts = List.map p.args ~f:snd in
        if restrict then
          kinds :=
            (Ident.pvar_to_tvar inv_pvar, (Kind.Ord, inv_sorts)) :: !kinds;
        let inv = Formula.mk_atom @@ Atom.mk_pvar_app inv_pvar inv_sorts args in
        let inside = if restrict then [ inv ] else [] in
        (* outside the region: [L <= 0] and [rho >= step], written with the
           region as a head disjunct ([Inv_X(x) \/ ...]) *)
        let outside head =
          if restrict then [ clause p.arg_constrs (Formula.mk_or inv head) ]
          else []
        in
        let post =
          List.map (paths "Lo_" ~lower:true p.body) ~f:(fun (cs, ps, e) ->
              clause
                (p.arg_constrs @ inside @ cs @ ps)
                (atom "Lo_" p.name args e))
          @ outside (atom "Lo_" p.name args (T_real.rzero ()))
        in
        let fact =
          clause p.arg_constrs (atom "Lo_" p.name args (T_real.rone ()))
        in
        let diff =
          match UnitInterval.diff_body pvars p.body with
          | Ok d -> d
          | Error why -> unsupported "%s" why
        in
        let step =
          match p.kind with
          | Predicate.Mu -> T_real.rone ()
          | _ -> T_real.rzero ()
        in
        let rank =
          List.map (paths "R_" ~lower:false diff) ~f:(fun (cs, ps, e) ->
              clause
                (p.arg_constrs @ inside @ cs @ ps)
                (atom "R_" p.name args (T_real.mk_radd e step)))
          @ outside (atom "R_" p.name args step)
        in
        (fact :: post) @ rank)
  in
  let goal =
    match query.kind with
    | Problem.UB -> unsupported "an upper bound: use [translate] or the dual"
    | LB ->
        let v = Term.mk_var (fresh "q_") T_real.SReal in
        let concl =
          if query.strict then Formula.gt v query.bound
          else Formula.geq v query.bound
        in
        clause
          (Option.to_list query.left)
          (Formula.mk_imply (atom "Lo_" query.name query.args v) concl)
  in
  { clauses = (goal :: clauses) @ !extra; kinds = List.rev !kinds }
