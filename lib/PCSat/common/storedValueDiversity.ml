(* A teacher's preference for the values a counterexample writes into memory.

   A counterexample query whose clause writes a variable into an array
   ([store a i x], [x] a free integer variable of the query) is satisfied by
   many values of [x], and a solver returns the cheapest: when the clause
   leaves [x] open on one side (a nondeterministic value kept when it is not
   positive, reset to 0 otherwise), the model gives [x = 0], so every array
   the examples build holds 0 in that cell.  A refutation that needs a cell of
   another sign is then never sampled: in a loop that moves an index forward
   past a cell holding 0 and back past a negative one, the cycle of two
   adjacent cells (0, then -1) is a non-termination the examples cannot show,
   because no example array ever holds -1, while the same program with the
   reset written as a parity test ([x % 2 == 1]), for which the solver's model
   happens to be [x = -1], is refuted from its examples within seconds.

   [reask] asks the query a second time with every such variable the first
   model sets to 0 (a variable [phi] stores, or one named in [extra]: the
   names [stored_names_of_problem] reads off the clauses) required to differ
   from 0, and returns that model when the
   second question answers one; otherwise the first model.

   Contract: [reask] returns either [model] unchanged or a model the [ask]
   callback returned for [phi] conjoined with the disequalities, so whatever
   it returns is a model of [phi] whenever [ask] answers models of the
   formula it is given -- a counterexample all the same.  It only chooses
   WHICH counterexample is used, so it cannot change a verdict.  A query that
   stores no free integer variable, or whose model gives none of them 0, asks
   nothing.  No state is kept. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

type model = ((Ident.tvar * Sort.t) * Term.t option) list

(* the free integer variables that [phi] writes into an array as the stored
   value of a [store] (without a binder in between: a variable bound inside
   [phi] is not one the model assigns) *)
let stored_vars (phi : Formula.t) : Ident.tvar Set.Poly.t =
  let acc = ref Set.Poly.empty in
  Formula.iter_term phi ~f:(function
    | Term.FunApp (T_array.AStore _, [ _; _; Term.Var (x, T_int.SInt, _) ], _)
      ->
        acc := Set.add !acc x
    | _ -> ());
  Set.inter !acc (Formula.tvs_of phi)

(* the names of the integer variables any clause of [pcsp] stores into an
   array.  A counterexample question often no longer mentions the [store]: the
   candidate substituted for the head reads nothing of the array, so the
   stored variable is left constrained only by the guards, and the clause the
   question came from is not at hand where the question is asked.  The names
   are therefore taken from every clause of the problem: a variable of that
   name in another clause is also re-asked, which only chooses another of its
   counterexamples. *)
let stored_names_of_problem (pcsp : PCSP.Problem.t) : Ident.tvar Set.Poly.t =
  match PCSP.Problem.clauses_of_opt pcsp with
  | None -> Set.Poly.empty
  | Some cls ->
      let exi_senv = PCSP.Problem.senv_of pcsp in
      Set.fold cls ~init:Set.Poly.empty ~f:(fun acc cl ->
          match
            let uni_senv, t = Clause.to_senv_formula cl in
            Logic.ExtTerm.to_old_fml exi_senv uni_senv t
          with
          | phi -> Set.union acc (stored_vars phi)
          | exception exn when not (Common.Timer.is_async exn) -> acc)

(* the stored variables (those of [phi] itself and the names [extra]) the
   model gives the value 0 *)
let zero_stored ?(extra = Set.Poly.empty) (phi : Formula.t) (model : model) :
    Ident.tvar list =
  let stored = Set.union extra (stored_vars phi) in
  if Set.is_empty stored then []
  else
    List.filter_map model ~f:(fun ((x, s), t) ->
        match (s, t) with
        | T_int.SInt, Some t when Set.mem stored x -> (
            match Term.value_of (Evaluator.simplify_term t) with
            | Value.Int z when Z.equal z Z.zero -> Some x
            | _ -> None
            | exception exn when not (Common.Timer.is_async exn) -> None)
        | _ -> None)

let reask ?extra ~(ask : Formula.t -> model option) (phi : Formula.t)
    (model : model) : model =
  match zero_stored ?extra phi model with
  | [] -> model
  | xs -> (
      let differ =
        Formula.and_of
        @@ List.map xs ~f:(fun x ->
            Formula.neq (Term.mk_var x T_int.SInt) (T_int.zero ()))
      in
      match ask (Formula.mk_and phi differ) with
      | Some model' when not (List.is_empty model') ->
          model'
      | _ -> model)
