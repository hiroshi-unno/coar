(* Recognising a loop whose exit value is an accumulator the loop translates:
   the shape on which no ranking supermartingale affine on the loop branch can
   certify a lower bound, so that a bound checker that failed with affine
   rankings has a reason to try quadratic ones.

   The shape, on a least-fixpoint function [X] (the query's, after the
   non-recursive functions are inlined):

     X(s) = if g1(s) then (if g2(s) then ... ) else ...   (an if-then-else tree)

   whose leaves are either a loop leaf, any term applying [X] (typically
   [sum_b p_b * X(s + d_b)]), or an exit leaf, a term applying no function of
   the problem; and
   - (translations) every application of [X] in the body is [X(s + d)] for a
     constant vector [d]: each argument minus its parameter simplifies to a
     numeral;
   - (accumulator) some parameter [a] occurs in no if-then-else condition of
     the body (at the top of the tree or under a sum), no
     application decreases it (its [d_a >= 0]), and every exit leaf [e]
     increases with it by a positive constant ([e[a := a + 1] - e] simplifies to
     a positive numeral); there is at least one loop leaf and one exit leaf;
   - [X] is the only recursive function of the problem, and the problem has no
     integral or draw binder (an application under a binder is not a step of
     the loop).

   Why this shape: with [rho] affine on the loop branch, the expected decrease
   [rho(s) - sum_b p_b rho(s + d_b) = - sum_b p_b rho_lin(d_b)] is a constant,
   while the ranking condition asks it to dominate the prefixed point at [s],
   which is at least the exit value, and the exit value grows without bound in
   [a] inside the loop region because no guard mentions [a] and no step
   decreases it.  So no affine ranking exists, and a quadratic one (whose
   expected decrease is affine) may.  The shape is a sufficient syntactic
   witness of that argument's hypotheses, not a characterisation: a loop
   outside it may need a quadratic ranking too, and one inside it may still
   have no certificate of degree 2 (an exit value that grows quadratically
   needs a cubic ranking).

   Contract: [detect qfl query] reads [qfl] and [query] only and returns the
   accumulating parameter's name when the shape holds; it never changes the
   problem, so a caller that uses it to choose template shapes asks the same
   question whatever it returns.  A [None] is a refusal to recognise (any
   construct it does not read, including an [LB]/[UB] distinction it is not
   given), never evidence of the opposite. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* the value of a term that normalises to a numeral (the normaliser cancels
   [(1 + n) - n], which the simplifier alone leaves) *)
let numeral_of t =
  match Evaluator.simplify_term @@ Normalizer.normalize_term t with
  | Term.FunApp (T_real.Real q, [], _) -> Some q
  | Term.FunApp (T_int.Int n, [], _) -> Some (Q.of_bigint n)
  | _ -> None

(* [t - x] in [t]'s sort; [None] for a sort with no subtraction here *)
let minus t (x, sort) =
  let v = Term.mk_var x sort in
  if Term.is_real_sort sort then Some (T_real.mk_rsub t v)
  else if Term.is_int_sort sort then Some (T_int.mk_sub t v)
  else None

let plus_one (x, sort) =
  let v = Term.mk_var x sort in
  if Term.is_real_sort sort then Some (T_real.mk_radd v (T_real.rone ()))
  else if Term.is_int_sort sort then Some (T_int.mk_add v (T_int.one ()))
  else None

let rec leaves_and_conds t =
  match t with
  | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _) ->
      let l1, c1 = leaves_and_conds t1 and l2, c2 = leaves_and_conds t2 in
      (l1 @ l2, (cond :: c1) @ c2)
  | t -> ([ t ], [])

(* the conditions of every if-then-else anywhere in [t], under a sum or a
   product as well as at the top of the tree *)
let rec all_conds t =
  match t with
  | Term.Var _ -> []
  | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _) ->
      (cond :: all_conds t1) @ all_conds t2
  | Term.FunApp (_, ts, _) -> List.concat_map ts ~f:all_conds
  | Term.LetTerm (_, _, t1, t2, _) -> all_conds t1 @ all_conds t2

let detect (qfl : Problem.t) (query : Problem.check) =
  let rec_names = Pred.pvars_of_list qfl.preds in
  match qfl.preds with
  | [ (pred : Pred.t) ]
    when Ident.tvar_equal pred.name query.name
         && not
              (Moments.sample_term_mentions pred.body
              || StochBinders.term_mentions pred.body) -> (
      let leaves, _ = leaves_and_conds pred.body in
      let mentions_pred t =
        not @@ Set.is_empty
        @@ Set.inter (Term.fvs_of t) (Set.Poly.of_list rec_names)
      in
      let loop_leaves, exit_leaves =
        List.partition_tf leaves ~f:mentions_pred
      in
      let apps =
        List.concat_map loop_leaves ~f:(fun t ->
            Set.to_list @@ Term.fvar_apps_of t)
      in
      (* every application is of [X] and translates each parameter by a
         numeral: the vector [d] of each application *)
      let steps =
        List.map apps ~f:(fun app ->
            match app with
            | Term.FunApp (FVar (name, _, _), args, _)
              when Ident.tvar_equal name pred.name
                   && List.length args = List.length pred.args ->
                Option.all
                @@ List.map2_exn args pred.args ~f:(fun arg p ->
                    Option.bind (minus arg p) ~f:numeral_of)
            | _ -> None)
      in
      match Option.all steps with
      | None -> None
      | Some _ when List.is_empty apps || List.is_empty exit_leaves -> None
      | Some steps ->
          let cond_vars =
            Set.Poly.union_list @@ List.map (all_conds pred.body) ~f:Term.tvs_of
          in
          List.find_mapi pred.args ~f:(fun i ((a, _) as p) ->
              let unguarded = not (Set.mem cond_vars a) in
              let never_decreased =
                List.for_all steps ~f:(fun d -> Q.(List.nth_exn d i >= zero))
              in
              let accumulates =
                match plus_one p with
                | None -> false
                | Some a1 ->
                    List.for_all exit_leaves ~f:(fun e ->
                        Set.mem (Term.tvs_of e) a
                        &&
                        match
                          numeral_of
                          @@ (if Term.is_real_sort (snd p) then T_real.mk_rsub
                              else T_int.mk_sub)
                               (Term.subst (Map.Poly.singleton a a1) e)
                               e
                        with
                        | Some q -> Q.(q > zero)
                        | None -> false)
              in
              if unguarded && never_decreased && accumulates then Some a
              else None))
  | _ -> None
