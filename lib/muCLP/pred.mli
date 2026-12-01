open Ast
open Ast.LogicOld

type t = {
  kind : Predicate.fixpoint;
  name : Ident.pvar;
  args : sort_env_list;
  arg_original_names : Ident.tvar list;
  body : Formula.t;
  candidates : Formula.t list;
      (** atoms over the names of [args] declared as candidates for the
          predicate's solution: hints, never constraints (see pred.ml) *)
}

val make :
  Predicate.fixpoint ->
  Ident.pvar ->
  sort_env_list ->
  ?arg_original_names:Ident.tvar list ->
  ?candidates:Formula.t list ->
  Formula.t ->
  t
val map : (Formula.t -> Formula.t) -> t -> t
val map_list : (Formula.t -> Formula.t) -> t list -> t list
val pvars_of_list : t list -> Ident.pvar list
val tvars_of_list : sort_env_list -> Ident.tvar list
val pred_sort_env_of_list : t list -> pred_sort_env_set
val pred_sort_env_map_of_list : pred_sort_env_map -> t list -> pred_sort_env_map
val sort_env_of_list : t list -> Logic.sort_env_set
val subst : TermSubst.t -> t -> t

val lookup :
  t list ->
  Ident.pvar ->
  (Predicate.fixpoint * sort_env_list * Formula.t) option

val kind_of_exn : t list -> Ident.pvar -> Predicate.fixpoint
val kind_of : t list -> Ident.pvar -> Predicate.fixpoint option
val to_formula : t -> Formula.t
val str_of : t -> string
val str_of_ : t -> string
val str_of_list : t list -> string
val pr_list : Format.formatter -> t list -> unit
val replace_app_add : Formula.t -> Term.t -> Sort.t -> Formula.t
val elim_mu_with_rec : t list -> Ident.tvar -> t list
