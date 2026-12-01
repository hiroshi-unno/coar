(** Finite-support instances of a counterexample question.

    A clause over a free variable [x] of sort [Array I E] whose elements [E]
    are themselves arrays, or a datatype with an array-valued field (a TLA+
    function from keys to tables, a map from nodes to sets), gives a
    counterexample question in which the solver must build a value for [x]
    that maps every index to an array.  Z3 5.1.0 often does not build one
    within any budget, even where a countermodel exists that differs from a
    constant array at two indices.  [instance] fixes each such variable to
    [store (.. (store (const d) i_1 v_1) ..) i_k v_k], with [d], [i_j],
    [v_j] fresh free variables, so the solver searches only among values
    that agree with a constant array outside [k] indices.

    Contract.  Assumes: [neg_phi] is a formula whose free term variables are
    unconstrained outside it (a model is any assignment to them).
    Guarantees: for [Some (psi, fresh, bind)] returned, every model [M] of
    [psi] gives a model of [neg_phi]: the substituted variables take the
    values [bind M] assigns them (the store chains with [M]'s values for the
    fresh variables), every other variable keeps its value in [M].  Only
    that direction holds: the instance's values are a subset of the
    variables' values, so an unsatisfiable instance says nothing of
    [neg_phi], which may still be refuted by a value of unbounded support.
    So a caller may read a [sat] answer as a refutation of the clause and
    must never read [unsat] or an undecided answer as anything.  The step is
    a substitution of terms for free variables, capture-avoiding
    ([Formula.subst]) and with variables fresh against [neg_phi]'s, so it is
    exact on models in the stated direction.  [instance] never calls a
    solver. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* whether a value of sort [s] holds an array: [s] is an array sort, or a
   datatype one of whose constructors has an array-sorted field; a datatype
   that cannot be looked up counts as holding none *)
let holds_array = function
  | T_array.SArray _ -> true
  | T_dt.SDT dt -> (
      try
        List.exists (Datatype.conses_of dt) ~f:(fun c ->
            List.exists (Datatype.sorts_of_cons dt c) ~f:(function
              | T_array.SArray _ -> true
              | _ -> false))
      with exn_ when not (Common.Timer.is_async exn_) -> false)
  | _ -> false

(* the free variables of [neg_phi] the instance restricts: those of an array
   sort whose elements hold arrays *)
let nested_array_vars neg_phi =
  Set.to_list (Formula.term_sort_env_of neg_phi)
  |> List.filter ~f:(fun (_, s) ->
         match s with T_array.SArray (_, se) -> holds_array se | _ -> false)

(* [instance ~stores neg_phi]: [None] unless [stores >= 1], [neg_phi] has a
   quantifier (a quantifier-free question is decided by the solver's own
   array procedure, which builds such values) and a free variable of a
   nested-array sort ([nested_array_vars]).  Otherwise [Some (psi, fresh,
   bind)]: [psi] is [neg_phi] with each such variable replaced by a store
   chain of [stores] writes over a constant array, [fresh] the variables the
   chains introduced, and [bind m] the bindings of the replaced variables to
   their chains evaluated under the model [m] of [psi] (a fresh variable
   that [m] leaves unassigned takes its sort's default value, which any
   value satisfies since [psi] does not constrain it). *)
let instance ~stores neg_phi =
  if stores < 1 || Formula.is_quantifier_free neg_phi then None
  else
    match nested_array_vars neg_phi with
    | [] -> None
    | vars ->
        let taken_set = Formula.tvs_of neg_phi in
        let drawn = ref [] in
        let fresh s =
          let v =
            Ident.mk_fresh_tvar_avoiding ~prefix:"fsupp"
              ~taken:(fun v ->
                Set.mem taken_set v
                || List.exists !drawn ~f:(fun (w, _) -> Ident.tvar_equal v w))
              ()
          in
          drawn := (v, s) :: !drawn;
          Term.mk_var v s
        in
        let chains =
          List.map vars ~f:(fun (x, s) ->
              match s with
              | T_array.SArray (si, se) ->
                  let base = T_array.mk_const_array si se (fresh se) in
                  let chain =
                    List.fold (List.init stores ~f:Fn.id) ~init:base
                      ~f:(fun a _ ->
                        let i = fresh si in
                        let v = fresh se in
                        T_array.mk_store si se a i v)
                  in
                  ((x, s), chain)
              | _ -> assert false (* [nested_array_vars] keeps array sorts *))
        in
        let psi =
          Formula.subst
            (Map.Poly.of_alist_exn
               (List.map chains ~f:(fun ((x, _), t) -> (x, t))))
            neg_phi
        in
        let fresh_vars = List.rev !drawn in
        let bind (m : model) =
          let values =
            List.map fresh_vars ~f:(fun (v, s) ->
                let value =
                  List.find_map m ~f:(fun ((w, _), t) ->
                      if Ident.tvar_equal v w then t else None)
                in
                (v, match value with Some t -> t | None -> Term.mk_dummy s))
          in
          let sub = Map.Poly.of_alist_exn values in
          List.map chains ~f:(fun (xs, chain) -> (xs, Some (Term.subst sub chain)))
        in
        Some (psi, fresh_vars, bind)

(* The instance questions asked in this process and how many a [sat]
   decided; the rest fell back to the question as asked without the
   instance.  After each, one line on stderr with the running totals, so
   that a run cut short still says how often the instance fired (the switch
   that asks these questions is off by default). *)
let asks = Stdlib.Atomic.make 0
let sats = Stdlib.Atomic.make 0

let count outcome =
  let n = Stdlib.Atomic.fetch_and_add asks 1 + 1 in
  let s =
    match outcome with
    | `Sat -> Stdlib.Atomic.fetch_and_add sats 1 + 1
    | `Fallback -> Stdlib.Atomic.get sats
  in
  Printf.eprintf "finite-support: asks=%d sat=%d fallbacks=%d\n%!" n s (n - s)
