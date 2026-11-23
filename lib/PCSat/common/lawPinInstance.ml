(* The instance of an unknown-free clause at the reading a law forces on a
   relation: a universally quantified relation [r] over [S] and [Int] whose
   law says [forall x. r(x, f(x)) /\ forall i. r(x, i) => i = f(x)] for a
   universally quantified function [f] is, in every model of the law,
   [lambda x i. i = f(x)]; this module instantiates [r] by that lambda.

   What a caller may read from the instance: only a countermodel.  The clause
   holds for every value of its free variables, [r] among them, so a model
   falsifying the instance, extended with [r] := the lambda, falsifies the
   clause; a proof of the instance says nothing about the clause unless the
   clause carries the law as a premise, and is not to be read.  Conversely,
   when the clause does carry the law as a premise, every countermodel of the
   clause interprets [r] as the lambda, so a refutation of the clause is a
   refutation of the instance and nothing is lost by asking the instance
   instead. *)
open Core
open Ast
open Ast.LogicOld

(* [instance phi]: [Some (phi', defs)] where [phi'] is [phi] with every
   free relation [r] that is paired with a free function [f] replaced by
   [lambda x i. i = f(x)], each full application [r(a, b)] written as
   [b = f(a)], and [defs] the lambdas, each with [r] and its sort, to be added
   to a countermodel of [phi']; [None] when no relation is paired.
   Pairing is by sort, not by name: the reader's names do not survive
   preprocessing, which renames a clause's universals.  [r] is paired with
   [f] when [r] is free in [phi] at the sort [S -> Int -> Bool] (as nested
   arrays) and [f] is the ONLY free variable of [phi] at [S -> Int]; a
   relation with two or more such functions, or none, is left alone.  Any
   pairing is sound for refutation (an instance is an instance whatever is
   substituted); the uniqueness only keeps the instance the one the law
   forces when the clause states it.  Neither name may be bound anywhere in
   [phi], so that every occurrence of [r] is the free one and [f(a)] written
   where [r(a, b)] stood means the free [f]; and [r] must occur only fully
   applied, so that writing each application out is the substitution of the
   lambda for [r].
   Guarantees: [phi'] is an instance of [phi] (a substitution of terms for
   free variables), its free variables are those of [phi] without the
   replaced relations, and it is well sorted when [phi] is. *)
let instance phi =
  let senv = Set.to_list (Formula.term_sort_env_of phi) in
  (* a name met at two sorts is left alone, as a variable of neither *)
  let one_sort x =
    List.count senv ~f:(fun (y, _) -> Ident.tvar_equal x y) = 1
  in
  let senv = List.filter senv ~f:(fun (x, _) -> one_sort x) in
  let bound =
    (Evaluator.scalar_substitution_scope_of (T_bool.of_formula phi))
      .Evaluator.bound_names
  in
  let free_unbound = List.filter senv ~f:(fun (x, _) -> not (Set.mem bound x)) in
  let usable =
    List.filter_map free_unbound ~f:(fun (r, sr) ->
        match sr with
        | T_array.SArray (s, T_array.SArray (T_int.SInt, T_bool.SBool)) -> (
            let fs =
              List.filter senv ~f:(fun (_, sf) ->
                  Stdlib.( = ) sf (T_array.SArray (s, T_int.SInt)))
            in
            match fs with
            | [ (f, sf) ] when not (Set.mem bound f) -> Some (r, sr, f, sf, s)
            | _ -> None)
        | _ -> None)
  in
  let rewrite usable =
    Formula.map_term phi ~f:(function
      | Term.FunApp
          ( T_array.ASelect _,
            [
              Term.FunApp (T_array.ASelect _, [ Term.Var (x, _, _); a ], _); b;
            ],
            _ ) as t -> (
          match
            List.find usable ~f:(fun (r, _, _, _, _) -> Ident.tvar_equal r x)
          with
          | Some (_, _, f, sf, s) ->
              T_bool.of_formula
                (Formula.eq b
                   (T_array.mk_select s T_int.SInt (Term.mk_var f sf) a))
          | None -> t)
      | t -> t)
  in
  (* a relation left free by the rewrite occurs other than fully applied:
     writing out only some of its occurrences would not be an instance, so it
     is dropped and the rewrite done again from [phi] without it (dropping one
     relation leaves the other relations' occurrences as they were) *)
  let rec settle usable =
    if List.is_empty usable then None
    else
      let phi' = rewrite usable in
      let left = Formula.tvs_of phi' in
      match
        List.partition_tf usable ~f:(fun (r, _, _, _, _) ->
            not (Set.mem left r))
      with
      | done_, [] -> Some (phi', done_)
      | done_, _ -> settle done_
  in
  Option.map (settle usable) ~f:(fun (phi', done_) ->
      ( phi',
        List.map done_ ~f:(fun (r, sr, f, sf, s) ->
            let x = Ident.mk_fresh_tvar () and i = Ident.mk_fresh_tvar () in
            let body =
              T_bool.of_formula
                (Formula.eq (Term.mk_var i T_int.SInt)
                   (T_array.mk_select s T_int.SInt (Term.mk_var f sf)
                      (Term.mk_var x s)))
            in
            ( (r, sr),
              T_array.mk_lambda (x, s)
                (T_array.SArray (T_int.SInt, T_bool.SBool))
                (T_array.mk_lambda (i, T_int.SInt) T_bool.SBool body) )) ))
