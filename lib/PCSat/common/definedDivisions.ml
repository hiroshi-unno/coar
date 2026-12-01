(* A teacher's preference for counterexamples at which every division of the
   question is defined.

   A counterexample question whose clause divides by a term over its free
   variables ([div y x], [mod y x], a real division) is often satisfied at a
   divisor of 0, and a solver returns the cheapest model, so it gives exactly
   that.  SMT-LIB leaves a division by zero unspecified, so the example built
   from such a model holds a term whose value every model chooses freely; the
   synthesis query must then hold for every value of it, which, where the term
   meets a template coefficient, is a question universal over an integer and
   nonlinear in the coefficients -- one the solver can leave open for tens of
   seconds a check.

   [reask] asks the question a second time with every divisor that the first
   model sets to 0, or leaves unassigned (a parameter the synthesis grounds at
   0), required to differ from 0, and returns that model when the second
   question answers one; otherwise the first model.

   Contract: [reask] returns either [model] unchanged or a model the [ask]
   callback returned for [phi] conjoined with the disequalities, so whatever it
   returns is a model of [phi] whenever [ask] answers models of the formula it
   is given -- a counterexample all the same.  It only chooses WHICH
   counterexample is used, so it cannot change a verdict; and where the clause
   is violated only at a zero divisor, the second question has no model and
   the first is kept.  A divisor is considered only when every variable it
   mentions is free in [phi] (a variable bound inside [phi] is not one the
   model assigns) and it is not a numeral.  No state is kept. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

type model = ((Ident.tvar * Sort.t) * Term.t option) list

(* the divisors of the integer and real divisions of [phi] that are not
   numerals and mention only free variables of [phi], each once *)
let divisors (phi : Formula.t) : Term.t list =
  let free = Formula.tvs_of phi in
  let acc = ref [] in
  Formula.iter_term phi ~f:(function
    | Term.FunApp ((T_int.Div _ | T_int.Rem _ | T_real.RDiv), [ _; d ], _)
      when (not (T_int.is_int d || T_real.is_real d))
           && (not (Set.is_empty (Term.tvs_of d)))
           && Set.is_subset (Term.tvs_of d) ~of_:free ->
        if not (List.mem !acc d ~equal:Stdlib.( = )) then acc := d :: !acc
    | _ -> ());
  List.rev !acc

(* is [d] zero, or undetermined, at [model]?  A variable the model leaves
   unassigned is read at its default value (an integer 0), as the synthesis
   reads a parameter, so such a divisor counts as zero *)
let zero_at (model : model) (d : Term.t) : bool =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.map model ~f:(fun ((x, s), t) ->
        (x, match t with Some t -> t | None -> Term.mk_dummy s))
  in
  let sub =
    Set.fold (Term.term_sort_env_of d) ~init:sub ~f:(fun sub (x, s) ->
        if Map.Poly.mem sub x then sub
        else Map.Poly.set sub ~key:x ~data:(Term.mk_dummy s))
  in
  match Term.value_of (Evaluator.simplify_term (Term.subst sub d)) with
  | Value.Int z -> Z.equal z Z.zero
  | Value.Real q -> Q.equal q Q.zero
  | _ -> false
  | exception exn when not (Common.Timer.is_async exn) -> false

let reask ~(ask : Formula.t -> model option) (phi : Formula.t)
    (model : model) : model =
  match List.filter (divisors phi) ~f:(zero_at model) with
  | [] -> model
  | ds -> (
      Common.PhaseTime.event "examples/defined-divisions/asked";
      let nonzero =
        Formula.and_of
        @@ List.map ds ~f:(fun d ->
            Formula.neq d
              (if Stdlib.( = ) (Term.sort_of d) T_real.SReal then T_real.rzero ()
               else T_int.zero ()))
      in
      match ask (Formula.mk_and phi nonzero) with
      | Some model' when not (List.is_empty model') ->
          Common.PhaseTime.event "examples/defined-divisions/changed";
          model'
      | _ ->
          Common.PhaseTime.event "examples/defined-divisions/kept";
          model)
