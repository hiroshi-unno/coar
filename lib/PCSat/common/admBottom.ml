open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Facts that admissibility alone gives an admissible unknown: its value at the
   least element of its domain.

   An admissible set contains the least element of its domain (Kura and Unno,
   "Automated Verification of Higher-Order Probabilistic Programs via a
   Dependent Refinement Type System", ICFP 2024, the definition of admissible
   subsets).  So for an admissible unknown [P] whose last argument is its
   answer value, every solution makes [P(xs, bot)] true for every [xs] of its
   domain, where [bot] is 0 for [Adm_expectation], [Adm_probability] and
   [Adm_finite] ([0, infinity] and [0, 1] in the usual order) and 1 for
   [Adm_liberal] ([0, 1] in the opposite order).  [Adm_conditional], whose
   least element is a pair, has no fact here.

   THE DOMAIN OF [xs] IS NARROWER THAN ITS SORT.  The solver reads a [Prop]
   argument as a [Real] and refutes the problem with the admissible unknowns
   read as ordinary relations; such a refutation stands for the problem over
   the true domain because every solution there restricts to one over the
   reals that holds no tuple with a [Prop] value outside the domain.  A fact
   used in a refutation must therefore be a tuple that restriction keeps: a
   real argument -- which may be a [Prop] -- is a constant in [0, 1] (inside
   every [Prop] domain above), and an argument of any other sort but [Int] and
   [Bool] is not a constant at all but a parameter of the example, which a
   refutation may instantiate by a value in the domain (0, or the function
   constantly 0). *)

(* the test that an answer value is the least element, for the kinds that
   have one here *)
let is_bottom_of_kind = function
  | Kind.Adm (Kind.Adm_expectation | Kind.Adm_probability | Kind.Adm_finite) ->
      Some T_real.is_rzero
  | Kind.Adm Kind.Adm_liberal -> Some T_real.is_runit
  | _ -> None

(* [arg_in_domain params t]: [t] is an argument that a fact may name, see the
   header: a parameter in [params], a constant of sort [Int] or [Bool], or a
   real constant in [0, 1] *)
let arg_in_domain (params : sort_env_map) t =
  let t = Evaluator.simplify_term t in
  match t with
  | Term.Var (x, _, _) when Map.Poly.mem params x -> true
  | Term.FunApp (T_real.Real r, [], _) -> Q.(zero <= r && r <= one)
  | _ -> (
      match Term.sort_of t with
      | sort ->
          (Term.is_int_sort sort || Term.is_bool_sort sort)
          && Set.is_empty (Term.tvs_of t)
      | exception exn_ when not (Common.Timer.is_async exn_) -> false)

(* [is_fact kind_map atm]: [atm] is an unguarded application [P(ts, bot)] of
   an admissible unknown at the least element of its domain, every argument in
   [ts] one a fact may name; then every solution makes it true at some value
   of its parameters, whatever its other arguments are. *)
let is_fact kind_map (atm : ExAtom.t) =
  let fact params ((pvar, _), args) =
    match
      ( Option.bind
          (Map.Poly.find kind_map (Ident.pvar_to_tvar pvar))
          ~f:is_bottom_of_kind,
        List.rest_last_opt args )
    with
    | Some is_bot, Some (xs, v) ->
        is_bot (Evaluator.simplify_term v)
        && List.for_all xs ~f:(arg_in_domain params)
    | _ -> false
  in
  match atm with
  | ExAtom.PApp papp -> fact Map.Poly.empty papp
  | ExAtom.PPApp ((params, cond), papp) ->
      Formula.is_true (Evaluator.simplify cond) && fact params papp
  | ExAtom.FCon _ -> false
