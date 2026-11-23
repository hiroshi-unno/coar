(* A universally quantified constrained Horn clause system (UCHC: definite
   clauses whose premises may quantify universally over predicate
   occurrences, read from SMT-LIB assertions as written) as a muCLP validity
   problem, so that the fixpoint-logic solvers can be run on it.  This is the
   converse of [ToChc.uchc_of_mu].

   The construction.  Each assertion is a closed formula [forall v. phi]; in
   negation normal form [phi]'s disjunctive spine (universals on it lifted,
   which the distinct binders of [Formula.aconv_tvar] allow) has at most one
   disjunct that is an application [P(t)] of a predicate: with one it is the
   clause [B => P(t)], with none the goal [B => false], where [B] is the
   negation of the other disjuncts.  Every predicate occurrence in [B] must be
   positive (the class's restriction; [B] may quantify over them).  Then
     P(x) =mu  \/_{clauses B => P(t)}  exists v. x = t /\ B
   for every predicate (an empty disjunction, [false], for a predicate no
   clause defines), and the primal query is
     Q = \/_{goals B => false}  exists v. B .

   CLAIM: the system is satisfiable iff the primal query is invalid.  Each body
   is monotone in the predicates (every occurrence is positive), so the
   equations' operator is monotone and has a least fixpoint (Knaster-Tarski),
   which is the least interpretation satisfying the definite clauses: a
   solution of them is exactly a pre-fixed point, and the least fixpoint lies
   below every one.  The goals' premises are monotone too, so a goal violated
   at the least fixpoint is violated at every solution (no solution exists),
   and if the least fixpoint violates no goal it is itself a solution.  So the
   system is satisfiable iff [Q] is false at the least fixpoint, i.e. [Q] is
   invalid.  The argument is per model of the background theory and does not
   depend on the order of the equations (Bekic: one block of least fixpoints).

   What is printed is the dual of that problem ([Util.get_dual]: every
   fixpoint a greatest one, every body and the query negated with each
   predicate occurrence complemented), whose query is valid iff the primal's
   is invalid: VALID IFF THE SYSTEM IS SATISFIABLE, the reading [Util.of_chc]
   gives a plain CHC problem.  On a least-fixpoint muCLP query [M] printed as
   UCHC by [ToChc.uchc_of_mu] (clauses [F_i => P_i], goal [M's query =>
   false]) the primal problem here is [M] itself up to the renaming of the
   parameters, so the round trip answers [M]'s verdict flipped; a
   greatest-fixpoint query goes through [ToChc]'s dual and comes back with its
   own verdict.

   Refused, with the reason: an assertion with two predicate applications on
   its spine (not Horn), a premise with a negative predicate occurrence or one
   inside a term or a let (the least-fixpoint reading needs monotone bodies),
   and a declared function symbol that is not a predicate (muCLP has no place
   for an uninterpreted function).  Gap: a term the SMT-LIB theory leaves
   unspecified (a division by zero) is printed as written, and the solver
   reading the muCLP file gives it that solver's own interpretation; the
   system's satisfiability is over every interpretation of such terms. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let refuse fmt =
  Printf.ksprintf
    (fun msg ->
      Common.Refusal.refuse
        "no muCLP form of this universally quantified Horn system: %s" msg)
    fmt

let rec strip_forall = function
  | Formula.Bind (Forall, senv, body, _) ->
      let senv', body = strip_forall body in
      (senv @ senv', body)
  | phi -> ([], phi)

(* the universals at positive polarity on [phi]'s disjunctive spine, and the
   spine's disjuncts with those universals removed.  Pre: [phi] in negation
   normal form with every binder distinct, so that [A \/ forall v. B] is
   [forall v. A \/ B]. *)
let rec top_disjuncts = function
  | Formula.BinaryOp (Or, phi1, phi2, _) ->
      let v1, d1 = top_disjuncts phi1 and v2, d2 = top_disjuncts phi2 in
      (v1 @ v2, d1 @ d2)
  | Formula.Bind (Forall, senv, body, _) ->
      let v, d = top_disjuncts body in
      (senv @ v, d)
  | phi -> ([], [ phi ])

let mentions pvars phi = not (Set.is_empty (Set.inter pvars (Formula.pvs_of phi)))

let mentions_term pvars t =
  not (Set.is_empty (Set.inter pvars (Term.pvs_of t)))

(* [positive pvars phi]: every occurrence of a predicate of [pvars] in [phi]
   (in negation normal form) is a positive atom whose arguments mention no
   predicate.  Pre: [phi] in negation normal form. *)
let rec positive pvars = function
  | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _)
    when Set.mem pvars p ->
      not (List.exists args ~f:(mentions_term pvars))
  | Formula.Atom _ as phi -> not (mentions pvars phi)
  | Formula.UnaryOp (_, phi, _) -> not (mentions pvars phi)
  | Formula.BinaryOp ((And | Or), phi1, phi2, _) ->
      positive pvars phi1 && positive pvars phi2
  | Formula.Bind (_, _, phi, _) -> positive pvars phi
  | phi -> not (mentions pvars phi)

(* [primal phis exi_senv]: the least-fixpoint problem of the header, whose
   query is valid iff the assertions [phis] are unsatisfiable.  [exi_senv]
   declares the predicates (the reader's environment of unknowns). *)
let primal phis (exi_senv : sort_env_map) =
  let decls =
    Map.Poly.to_alist exi_senv
    |> List.map ~f:(fun (Ident.Tvar n, s) ->
        let args, ret = Sort.args_ret_of s in
        if not (Term.is_bool_sort ret) then
          refuse "%s is a function symbol of sort %s, not a predicate" n
            (Term.str_of_sort s);
        (Ident.Pvar n, args))
  in
  let pvars = Set.Poly.of_list (List.map decls ~f:fst) in
  let params =
    Map.Poly.of_alist_exn
    @@ List.map decls ~f:(fun (p, sorts) ->
        (p, List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s))))
  in
  let bodies = (* global-ok: local to one call *) Hashtbl.Poly.create () in
  let goals = ref [] in
  List.iter phis ~f:(fun phi ->
      let phi = Formula.aconv_tvar @@ Formula.elim_let phi in
      let senv, matrix = strip_forall phi in
      if
        List.exists (Set.to_list (Formula.tvs_of matrix)) ~f:(fun x ->
            Set.mem pvars (Ident.tvar_to_pvar x))
      then
        refuse "a predicate used as a Boolean term in %s" (Formula.str_of phi);
      (* a free variable that is not a predicate is a variable of the clause *)
      let free =
        List.filter
          (Set.to_list (Formula.sort_env_of matrix))
          ~f:(fun (x, _) ->
            (not (List.Assoc.mem senv ~equal:Ident.tvar_equal x))
            && not (Set.mem pvars (Ident.tvar_to_pvar x)))
      in
      let lifted, disjuncts = top_disjuncts (Formula.nnf_of matrix) in
      let vars = senv @ free @ lifted in
      let heads, rest =
        List.partition_map disjuncts ~f:(function
          | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _)
            when Set.mem pvars p ->
              First (p, args)
          | d -> Second d)
      in
      let body = Formula.nnf_of (Formula.mk_neg (Formula.or_of rest)) in
      if not (positive pvars body) then
        refuse "a premise with a negative or nested predicate occurrence: %s"
          (Formula.str_of phi);
      match heads with
      | [] -> goals := Formula.exists vars body :: !goals
      | [ (p, args) ] ->
          if List.exists args ~f:(mentions_term pvars) then
            refuse "a head whose arguments mention a predicate: %s"
              (Formula.str_of phi);
          let xs = Map.Poly.find_exn params p in
          (* an argument that is a clause variable not seen at an earlier
             argument is renamed to the parameter (the one-point rule,
             [exists v. x = v /\ phi(v)] is [phi(x)]); the others are bound by
             an equality *)
          let ren, eqs =
            List.fold2_exn xs args ~init:(Map.Poly.empty, [])
              ~f:(fun (ren, eqs) (x, s) t ->
                match t with
                | Term.Var (v, _, _)
                  when List.Assoc.mem vars ~equal:Ident.tvar_equal v
                       && not (Map.Poly.mem ren v) ->
                    (Map.Poly.set ren ~key:v ~data:(Term.mk_var x s), eqs)
                | _ -> (ren, Formula.eq (Term.mk_var x s) t :: eqs))
          in
          let vars =
            List.filter vars ~f:(fun (v, _) -> not (Map.Poly.mem ren v))
          in
          let eqs = List.rev_map eqs ~f:(Formula.subst ren) in
          Hashtbl.add_multi bodies ~key:p
            ~data:
              (Formula.exists vars
                 (Formula.subst ren (Formula.and_of (eqs @ [ body ]))))
      | _ ->
          refuse
            "an assertion with more than one positive predicate occurrence: %s"
            (Formula.str_of phi));
  let preds =
    List.map decls ~f:(fun (p, _) ->
        Pred.make Predicate.Mu p (Map.Poly.find_exn params p)
          (Formula.or_of (List.rev (Hashtbl.find_multi bodies p))))
  in
  Problem.make preds (Formula.or_of (List.rev !goals))

(* [of_assertions phis exi_senv]: the problem printed, valid iff the
   assertions are satisfiable (the header's CLAIM, through the dual) *)
let of_assertions phis exi_senv = Util.get_dual (primal phis exi_senv)

(* [of_kept_pcsp pcsp]: for a fixpoint-logic back end handed [pcsp] by
   [-p pcsp], the problem of the header when [pcsp] carries a predicate of a
   kind other than the ordinary one (the reader names each universal premise
   over a predicate by a functional predicate, which a fixpoint problem cannot
   state) and the reader kept the assertions [pcsp] was made from; [None]
   otherwise, or when the assertions are outside the class (the caller then
   refuses the kinds as before).  Valid iff [pcsp] is satisfiable: the
   assertions are the input as written, and the functional predicates are the
   reader's own naming, which preserves satisfiability. *)
let of_kept_pcsp pcsp =
  if List.is_empty (PCSP.Problem.non_ord_kinds_of pcsp) then None
  else
    match PCSP.Parser.get_last_plain_assertions () with
    | None -> None
    | Some (_, phis, (envs : SMT.Problem.envs)) -> (
        try Some (of_assertions phis envs.exi_senv)
        with Common.Refusal.Refused _ -> None)
