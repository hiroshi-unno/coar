open Core
open Common.Ext
open Common.Util
open Common.Combinator
open Ident
open LogicOld

(* How a predicate-polymorphic definition (a [let]-bound function whose type
   RCaml generalises over its refinement predicates) reaches the constraints.
   - [Copying]: every use renames the abstracted predicates to fresh ones and
     copies the definition's constraints onto the copies, so the definition is
     checked once per use, at that use's instance.
   - [Universal_interface]: where the definition qualifies, it is checked once:
     the predicates of its functional parameters' results become universally
     quantified Bool-valued functions, its other own predicates take them as
     leading arguments (their dependency set), its constraints are emitted
     once, and a use is connected to the definition by one interface clause per
     predicate of the type at a positive position, whose premise
     [forall a. X(a) => K(a)] relates each universal [X] to the use's instance
     [K].  A definition that does not qualify is copied.
   - [Full_universal]: as [Universal_interface], and a predicate occurring
     only at negative positions outside the functional parameters (the
     refinement of a first-order argument) becomes a universal too, kept in
     the type so that each use renames it to its own instance, instead of
     one predicate shared by the definition and all its uses.  Sharing it
     loses safe programs: a definition asserting [f x > x], used once at
     [x = 0] with a function answering 1 there and once at [x = 5] with
     "adds one", is safe, but a refinement of [x] shared by both uses holds
     of 5 at the first function, which answers 4 there.  A first-order
     refinement without arguments, or one the definition's own constraints
     require (it occurs in a head), stays shared as under
     [Universal_interface]; the two encodings check once exactly the same
     definitions. *)
type pred_poly_encoding = Copying | Universal_interface | Full_universal
[@@deriving yojson]

(* The dependency set of a refinement unknown of a functor body (a problem
   generated for a functor verified once against its parameters'
   signatures).
   - [Whole_signature]: every member of every parameter, the set of what the
     body can see (the linear prefix: one set for all unknowns).
   - [Flow]: the members the unknown can need, computed from the body's
     clauses with the parameters' contracts set aside: the least sets [N]
     such that every member occurring in a clause whose head is [P] is in
     [N(P)], and [N(Q)] is included in [N(P)] for every unknown [Q] in that
     clause's body; then closed under the contracts, a member in [N(P)]
     bringing in every member of each top-level conjunct of a contract that
     mentions it.  Applied only when every clause is Horn (at most one
     positive unknown atom, no unknown under a binder or in an equivalence);
     otherwise the whole signature is kept and the reason printed.  For
     Horn clauses the least solution over the whole signature depends on
     the members only through these sets, and members a contract couples
     stay together, so a solution over the whole signature gives one over
     the smaller sets (the converse is immediate): the problem keeps its
     satisfiability.  Two unknowns of the two halves of a two-parameter
     functor then depend on different parameters' members, which the linear
     prefix cannot state. *)
type functor_dependency_sets = Whole_signature | Flow [@@deriving yojson]

(* What a match may assume of a constructor's fields, for every datatype.
   - [Simple_fields]: nothing beyond their simple types (trivial
     refinements); a stored function must then accept every argument of its
     simple type.
   - [Program_invariant]: one refinement template per constructor, made
     when the datatype is declared, whose fields are refined by predicates
     of the program (they may depend on the earlier fields): every
     construction establishes it and every match assumes it.  Sound only
     for values the program builds, so a program through which a value of a
     datatype with a field can come from outside (an external, an asserted
     argument) is refused.  The constructor's result never refines its type
     parameters: no construction would establish that.
   A type parameter's refinement is carried by the value's type in both
   (it is not a field of this choice); see [enable_pred_poly_for_constructors]
   for how a construction chooses it. *)
type constructor_field_refinement = Simple_fields | Program_invariant
[@@deriving yojson]

(* What a match may assume of the fields of a datatype that has a
   function-typed field and no type parameter, overriding
   [constructor_field_refinement] for such a datatype.
   - [Like_other_fields]: as [constructor_field_refinement] says.
   - [Per_definition]: under [Universal_interface] or [Full_universal],
     inside a single top-level definition through which no value of the
     datatype can enter or leave (it occurs in no type the body can receive
     or return one through, no other datatype carries it, and no
     sort-polymorphic binding but [raise] and the effect primitives is in
     scope), one template per constructor shared by every construction and
     every match of that body, made of predicates of the definition: so a
     closure stored in a constructor keeps its refinement until it is taken
     out again in the same body.  Elsewhere as [Like_other_fields].  Off:
     it changes the problems of the programs it reaches and was built for
     one benchmark.
   - [Field_parameters]: the datatype is read as if it had one type
     parameter per constructor field (the refined type parameters of Unno and
     Kobayashi, FLOPS 2008 and PPDP 2009, applied to the fields that no type
     parameter stands for).  A value's type [D<T_1, ..., T_n>] carries a
     refined type of each field (constructors in declaration order, fields
     in order), stored in [RGeneral]'s parameter list, which is otherwise
     empty for a datatype without type parameters; a construction chooses
     them through the type expected of it and must establish the field it
     builds, a match binds each field at the scrutinee's parameter.  Inside
     a parameter, an occurrence of the datatype with no parameters is a
     back-reference to the enclosing instance, unfolded once at a match or a
     construction; outside any parameter it is the datatype with every field
     at its simple type, as before.  The constructor templates themselves
     then have simple fields.  Sound in the effect-free fragment with every
     parameter compared covariantly, except one whose field mentions the
     datatype at a negative position (or in a reference), which is compared
     both ways.  Off: it changes the problems of the programs it reaches. *)
type function_field_refinement =
  | Like_other_fields
  | Per_definition
  | Field_parameters
[@@deriving yojson]

(* How two calls of an external function relate (an OCaml [external], whose
   body the verifier does not see; the per-declaration attribute [[@@pure]]
   selects [Pure] for one external whatever this field says).
   - [Oracle]: each call returns some value of the external's type,
     independently of every other call, so a program is checked for every
     implementation, effectful and nondeterministic ones included (the
     [external nondet_int : unit -> int] idiom of a nondeterministic
     choice).  Sound for every implementation, and incomplete for a
     specification that needs two calls with equal arguments to agree.
   - [Pure]: the external is a total function of its arguments, the same
     one throughout the execution: it is a universally quantified function
     ([declare-forall-fun] in SMT-LIB terms) of which every call denotes the
     application, so [f x = f x] holds.  Exact for a pure total external
     whose arguments and result are first-order values of base sort; wrong
     (it proves too much) for an external that is not a function of its
     arguments, such as [nondet_int].  Applied only to a monomorphic
     external with first-order arguments of base sort; another external is
     refused under [Pure], keyword externals ([raise], [perform], ...)
     excepted, which are not unknown functions. *)
module External_determinism = struct
  type t = Oracle | Pure [@@deriving yojson]
end

(* How a call of an external function of unknown meaning may end, read only
   by the temporal effects ([enable_temp_eff]); an external given a type by
   an [[@@@rtype]] annotation has the annotation's effect instead.
   - [May_not_return]: a call may return or run forever: its computation's
     temporal effect admits every finite and every infinite trace.  Sound
     for every implementation; a termination or temporal property then
     fails at every reachable call of such an external, witnessed by the
     library alone.
   - [Returns]: every call returns: the infinite-trace part of the effect
     of each computation along the external's curried result spine is
     false (the finite traces stay unconstrained, as under
     [May_not_return]).  Exact for an implementation that terminates on
     every argument (C's reading of a function known only by its type);
     wrong, it proves too much, for one that may diverge.  Safety and
     partial-correctness answers are the same under both values, which
     differ only in the infinite runs. *)
module External_return = struct
  type t = Returns | May_not_return [@@deriving yojson]
end

(* Which exceptions a call of an external function may raise (an OCaml
   exception, read with OCaml's semantics: a handler that can catch it
   receives it, and one that escapes every handler is a failure).
   - [No_exceptions]: no call raises; the per-declaration attribute
     [[@@raises E1, ..., En]] is not read.
   - [Declared_exceptions]: a call of an external that carries
     [[@@raises E1, ..., En]] (exception constructors of the program or
     built-in ones) may, after the external's own step, raise any [Ei] with
     any payload of its type, independently at each call; an external
     without the attribute raises nothing.  There is no "any exception"
     value: with no handler for it, every reachable call would be an
     escape, which no source of a program intends.
   Exact for an external whose implementation raises exactly the listed
   exceptions (and wider than one that raises some of them, or raises them
   only for some arguments, so sound for it); [No_exceptions] is wrong, it
   proves too much, for an external that raises.  The choice of raising is
   independent of the external's determinism reading: under [Pure] the
   result is a function of the arguments but whether the call raises is
   not, which is wider than a pure function, hence sound. *)
module External_exceptions = struct
  type t = No_exceptions | Declared_exceptions [@@deriving yojson]
end

(* What a call of an external function may write, among the mutable
   locations of the program: OCaml's references ([ref], [!], [:=]) are the
   one kind of location the generator models, each with a content
   invariant, a refinement every value stored in it satisfies at every
   point of the run (flow-insensitive).  An external reaches the program's
   locations only through its arguments.
   - [External_havoc_arguments]: the external may store any value of the
     content's type in every reference passed to it: a reference argument
     has the trivially refined content type, which, since a reference type
     is invariant in its content, makes the content invariant of every
     reference passed to the external trivial.  This is the reading before
     the field existed.
   - [External_havoc]: read as [External_havoc_arguments]; in OCaml an
     external reaches nothing the program holds except through its
     arguments.
   - [External_no_effect]: the external stores nothing: each reference
     argument [b ref] ([b] of base sort, passed directly as an argument of
     the curried spine) has a content type polymorphic in its refinement,
     [forall P. {v:b | P v} ref -> ...], instantiated at each call with the
     content invariant of the reference passed, which the call then
     preserves.  An external that has a reference anywhere else in its type
     (in its result, inside a tuple, a datatype or a function-typed
     argument, or as the content of a reference) is refused: the
     reference it returns or hands to a callback may be one passed to it,
     whose invariant the call must then preserve through a second name.
     Only [enable_pred_poly_for_ref_types] gives a reference a content
     invariant other than [true]; without it every reference's content is
     trivially refined and the two readings coincide, so the polymorphic
     type is built only under it.
   - [External_refused]: a program with an external of unknown meaning is
     refused (a strict mode).
   Each reading is exact for the implementations it names, and
   [External_havoc_arguments] is sound for every implementation. *)
module External_calls = struct
  type t =
    | External_refused
    | External_no_effect
    | External_havoc
    | External_havoc_arguments
  [@@deriving yojson]
end

type config = {
  depend_on_func_args : bool; [@default false]
  depend_on_ref_args : bool; [@default false]
  depend_on_unit_args : bool; [@default false]
  (* generate a refinement predicate for each type variable *)
  gen_ref_pred_for_type_vars : bool; [@default true]
  (* share a refinement predicate with all occurrences of the same type variable *)
  share_ref_pred_with_same_type_vars : bool; [@default false]
  (* generate a refinement predicate for each function type *)
  gen_ref_pred_for_fun_types : bool; [@default false]
  (* generate a refinement predicate for each ref type *)
  gen_ref_pred_for_ref_types : bool; [@default false]
  (* generate a refinement predicate for each tuple element *)
  gen_ref_pred_for_tup_elems : bool; [@default false]
  (* generate a refinement predicate for each datatype parameter *)
  gen_ref_pred_for_dt_params : bool; [@default true]
  (* see [constructor_field_refinement] *)
  constructor_field_refinement : constructor_field_refinement;
      [@default Simple_fields]
  (* no assertion failure *)
  never_fail : bool; [@default false]
  (* only total applications can cause assertion failures *)
  can_fail_only_at_total_apps : bool; [@default false]
  (* only total applications can cause temporal effects *)
  can_cause_temp_eff_only_at_total_apps : bool; [@default false]
  (* enable dependent temporal control effects *)
  enable_temp_eff : bool; [@default false]
  (* enable predicate polymorphism for constructors *)
  enable_pred_poly_for_constructors : bool; [@default false]
  (* enable predicate polymorphism for ref types *)
  enable_pred_poly_for_ref_types : bool; [@default false]
  (* instantiate unbound sort variables to int before constraint solving *)
  instantiate_svars_to_int : bool; [@default true]
  (* when a computation with a temporal effect is sequenced before one with a
     control effect, type the intermediate computation by a fresh refinement
     template and a subtyping constraint; false composes the effect into the
     continuation's type instead, which introduces no predicate variable but
     can fail to type a program the template types *)
  fresh_pred_for_cont_composition : bool; [@default true]
  (* type a constructor application by the generic instantiation of the
     constructor's value type at the argument and result sorts; false uses the
     constructor-specific instantiation from the argument sorts and the
     expected value type, whose precision relative to the generic one has not
     been established *)
  generic_constructor_instantiation : bool; [@default true]
  (* see [pred_poly_encoding] *)
  pred_poly_encoding : pred_poly_encoding; [@default Copying]
  (* under [Universal_interface] or [Full_universal], also check a
     sort-polymorphic definition once, per ground sort instance of its sort
     variables that the uses take; false copies it per use as [Copying]
     does.  Off: the PCSat runs on the checked-once instances time out where
     copying answers on several programs it reaches *)
  sort_polymorphic_check_once : bool; [@default false]
  (* see [function_field_refinement] *)
  function_field_refinement : function_field_refinement;
      [@default Like_other_fields]
  (* under [Universal_interface], check once, with polymorphic recursion, a
     single top-level [let rec] that monomorphic recursion refuses because a
     recursive call changes its functional argument (each recursive call a
     use of the definition at an instance depending on its universals);
     false: such a definition is copied per use.  Off: on the two
     array-initialising programs it reached besides the one it was built
     for, the checked-once instance replaced a copied one that PCSat solves
     by one it did not solve within 300 s *)
  polymorphic_recursion_check_once : bool; [@default false]
  (* see [functor_dependency_sets] *)
  functor_dependency_sets : functor_dependency_sets; [@default Whole_signature]
  (* predicate-polymorphic operation signatures (see [op_universal]): each
     operation in the fragment gets one universal for its continuation's
     answer, every [perform] instantiates it at its own continuation
     template, and each handler clause is checked once for every value of
     it.  Off: the entries stay monomorphic, so the continuations of all the
     [perform]s of one operation under one handler share one answer
     refinement *)
  per_operation_polymorphism : bool; [@default false]
  (* with [per_operation_polymorphism]: the resumed value's type [T2] of a
     polymorphic entry is made in its universal's scope too, so it may
     depend on the instance (the state a handler resumes with is the one the
     client's own context fixed), and a [perform] reads it at its instance
     under the premise [forall a. Y(a) => K(a)], as it reads [C2].  Off:
     [T2] is one type for every instance, so a handler that resumes with a
     value refined by the instance makes [T2] the union over all instances *)
  op_poly_resumed_value_in_scope : bool; [@default false]
  (* with [per_operation_polymorphism]: a use of a predicate-polymorphic
     value inside a handler clause checked once over an operation's
     universal makes copies in that universal's scope (see [op_atoms] in
     [instantiate_val]), so a helper called on a value refined by the
     instance (a state appended to in the handler) is instantiated per
     instance.  Off: the copy is one relation for every instance *)
  op_poly_instances_in_scope : bool; [@default false]
  (* every refinement template may depend on the variables bound where it
     is made: a use of a predicate-polymorphic definition kept copied makes
     its copies take the use's scope arguments (see [scoped_instance_pvars]),
     as the uses of a definition checked once already do, and a definition
     checked once over universal predicates gives each of its own predicates
     every universal of the definition as a dependency, instead of those
     its derivations read.  Sound: a copy is an instantiation of the scheme
     by a formula over what is in scope at the use, and a definition's
     universals are bound around its whole body.  Off: copies are one
     relation for every value of the use's variables, and the dependency
     sets are the read ones *)
  dependency_by_scope : bool; [@default false]
  (* with [per_operation_polymorphism]: the entry of an operation becomes
     [forall Y. F[Y /\ M / Y]], [M] a refinement template of the
     continuation's answer made where the handled computation's signature
     is formed, so a handler clause may assume that a continuation it
     resumes answers within [M] as well as within its rigid [Y], and every
     [perform] must show that its continuation's answer lies within [M]
     (at the instance [Y := K] the entry asks [K <= K /\ M]).  A
     continuation a clause stores in a cell made outside the clause can then
     be described by [M], which the cell's template may mention, where [Y]
     is out of its scope.  Off: [M] is [true], the unbounded entry *)
  op_poly_bound_by_entry : bool; [@default false]
  (* generalise the refinement predicates of a non-recursive let-binding of
     function sort whose bound expression is not a syntactic value (an
     application, a [perform], a sequence ending in a function): each use
     copies the binding's constraints, as for a value, and the binding's
     own constraints are emitted once as well, since its evaluation happens
     once, at the binding.  The predicates of the binding's effect
     components (operation signature, control and temporal effects) are not
     generalised, and no sort variable is.  Sound because the bound
     expression's typings at every instance share their effect components,
     so evaluation preserves the binding: each step inside it preserves each
     typing, a returned value carrying no mutable state has every instance's
     value type, and a continuation an enclosing handler captures through it
     is typed again from the shared signature.  Not applied while operation
     signatures are predicate-polymorphic ([per_operation_polymorphism] with
     a non-copying encoding), where a [perform]'s instantiation would be
     copied per use, nor in a program where some expression's type mentions
     a mutable type (a reference, an array, a record with a mutable field,
     ...): a closure over a cell is typed relative to the cell's content
     invariant, a predicate internal to the binding and so copied per use,
     while the cell is one, so one use's write would be invisible to another
     use's copy.
     On by default: it only adds typings (each copy may take the
     monomorphic solution), and where it fired it gained answers and lost
     none.  Off: a non-value binding keeps one monomorphic type *)
  generalize_nonvalue_bindings : bool; [@default true]
  (* see [External_determinism] *)
  external_determinism : External_determinism.t;
      [@default External_determinism.Oracle]
  (* see [External_return] *)
  external_return : External_return.t; [@default External_return.May_not_return]
  (* see [External_exceptions] *)
  external_exceptions : External_exceptions.t;
      [@default External_exceptions.No_exceptions]
  (* see [External_calls] *)
  external_calls : External_calls.t;
      [@default External_calls.External_havoc_arguments]
}
[@@deriving yojson]

(* refinement predicates x.\phi *)
type p = Ident.tvar (*x*) * Formula.t (*\phi*)

(* operation signatures \Sigma *)
type o =
  (string, t) ALMap.t * Ident.rvar option (* Some r: open / None: closed *)

(* temporal effects \Phi *)
and e = p * p

(* control effects S *)
and s =
  | Pure
  | (* (forall x.C1) => C2 *) Eff of Ident.tvar (*x*) * c (*C1*) * c (*C2*)
  | EVar of Ident.evar

(* computation types \Sigma |> T & \Phi / S *)
and c = {
  op_sig (* \Sigma *) : o;
  val_type (* T *) : t;
  temp_eff (* \Phi *) : e;
  cont_eff (* S *) : s;
}

(* value types T *)
and t =
  (* {x: (T_1, ... , T_n) T | \phi} *)
  | RGeneral of t list (*(T_1, ... , T_n)*) * Sort.t (*T*) * p (*x.\phi*)
  (* {x: T_1 * ... * T_n | \phi} *)
  | RTuple of t list (*(T_1, ... , T_n)*) * p (*x.\phi*)
  (* {x: T ref | \phi} *)
  | RRef of t (*T*) * p (*x.\phi*)
  (* {x: (y:T) -> C | \phi} *)
  | RArrow of Ident.tvar (*y*) * t (*T*) * c (*C*) * p (*x.\phi*)
  (* bounded predicate polymorphism: forall ~(X:~s) s.t. ~\phi(~X). C *)
  | RForall of
      pred_sort_env_map (*~(X:~s)*)
      * Formula.t Set.Poly.t (*~\phi(~X)*)
      * c (*C*)
  (* type polymorphism: forall ~\alpha. C *)
  | RPoly of Ident.svar_set (*~\alpha*) * c (*C*)

(* refinement type environments *)
type env = (tvar, t) Map.Poly.t * Formula.t Set.Poly.t

(** Morphisms *)

let map_pred ~f (x, phi) = (x, f phi)

let rec map_formula_cont ~f = function
  | Pure -> Pure
  | Eff (x, c1, c2) -> Eff (x, map_formula_comp ~f c1, map_formula_comp ~f c2)
  | EVar ev -> EVar ev

and map_formula_temp ~f (p1, p2) = (map_pred ~f p1, map_pred ~f p2)

and map_formula_opsig ~f (map, opt) =
  (ALMap.map map ~f:(map_formula_val ~f), opt)

and map_formula_comp ~f c =
  {
    op_sig = map_formula_opsig ~f c.op_sig;
    val_type = map_formula_val ~f c.val_type;
    temp_eff = map_formula_temp ~f c.temp_eff;
    cont_eff = map_formula_cont ~f c.cont_eff;
  }

and map_formula_val ~f = function
  | RGeneral (params, sort, pred) ->
      RGeneral (List.map params ~f:(map_formula_val ~f), sort, map_pred ~f pred)
  | RTuple (elems, pred) ->
      RTuple (List.map elems ~f:(map_formula_val ~f), map_pred ~f pred)
  | RRef (elem, pred) -> RRef (map_formula_val ~f elem, map_pred ~f pred)
  | RArrow (x, t, c, pred) ->
      RArrow (x, map_formula_val ~f t, map_formula_comp ~f c, map_pred ~f pred)
  | RForall (penv, constrs, c) ->
      RForall (penv, Set.Poly.map ~f constrs, map_formula_comp ~f c)
  | RPoly (svs, c) -> RPoly (svs, map_formula_comp ~f c)

(** Destruction *)

(*** value types *)

let let_rgeneral = function
  | RGeneral (params, s, pred) -> (params, s, pred)
  | _ -> assert false

let let_rarrow = function
  | RArrow (x, t1, t2, pred) -> (x, t1, t2, pred)
  | _ -> assert false

let let_rtuple = function RTuple (ts, pred) -> (ts, pred) | _ -> assert false
let let_rref = function RRef (t, pred) -> (t, pred) | _ -> assert false

let let_pred_poly = function
  | RForall (penv, constrs, c) -> (penv, constrs, c.val_type (*ToDo*))
  | t -> (Map.Poly.empty, Set.Poly.empty, t)

let let_type_poly = function
  | RPoly (svs, c) -> (svs, c.val_type (*ToDo*))
  | t -> (Set.Poly.empty, t)

let pred_of_val = function
  | RGeneral (_, _, p) | RTuple (_, p) | RRef (_, p) | RArrow (_, _, _, p) -> p
  | _ -> assert false

let tvar_of_val = pred_of_val >> fst

(*** computation types *)

(** Observation *)

let is_trivial_pred (_, phi) = Formula.is_true phi (*ToDo*)
let is_trivial_temp (p1, p2) = is_trivial_pred p1 && is_trivial_pred p2
let is_pure_opsig (map, opt) = ALMap.is_empty map && Option.is_none opt

let is_pure_cont = function
  | Pure -> true
  | Eff _ -> false
  | EVar _ -> false (*ToDo*)

let is_pure_temp ((x1, phi1), (_, phi2)) =
  (*ToDo*)
  Formula.is_false phi2 && Formula.is_eq phi1
  &&
  let t1, t2, _ = Formula.let_eq phi1 in
  Term.is_var t1
  &&
  let (x, sort), _ = Term.let_var t1 in
  String.(Ident.name_of_tvar x = Ident.name_of_tvar x1)
  && Stdlib.(sort = T_trace.STrace true)
  (*Stdlib.(t2 = T_trace.mk_eps ())*)
  && Term.is_app t2
  &&
  let fsym, args, _ = Term.let_app t2 in
  Stdlib.(fsym = T_trace.TrEpsilon) && List.is_empty args

let is_pure_comp ~config c =
  is_pure_opsig c.op_sig
  && ((not config.enable_temp_eff) || is_pure_temp c.temp_eff)
  && is_pure_cont c.cont_eff

let is_rgeneral = function RGeneral _ -> true | _ -> false
let is_rarrow = function RArrow _ -> true | _ -> false
let is_rtuple = function RTuple _ -> true | _ -> false
let is_rref = function RRef _ -> true | _ -> false
let is_pred_poly = function RForall _ -> true | _ -> false
let is_type_poly = function RPoly _ -> true | _ -> false

let rec is_simple_comp c =
  is_pure_opsig c.op_sig && is_simple_val c.val_type
  && is_trivial_temp c.temp_eff && is_pure_cont c.cont_eff

and is_simple_val = function
  | RArrow (_, t, c, p) ->
      is_trivial_pred p && is_simple_val t && is_simple_comp c
  | RGeneral (ts, _, p) | RTuple (ts, p) ->
      is_trivial_pred p && List.for_all ts ~f:is_simple_val
  | RRef (_, _) | RForall (_, _, _) | RPoly (_, _) -> false

let rec tvs_of_cont = function
  | Pure -> Set.Poly.empty
  | Eff (x, c1, c2) ->
      Set.union (Set.remove (tvs_of_comp c1) x) (tvs_of_comp c2)
  | EVar _ -> Set.Poly.empty

and tvs_of_pred (x, phi) = Set.remove (Formula.tvs_of phi) x
and tvs_of_temp (p1, p2) = Set.union (tvs_of_pred p1) (tvs_of_pred p2)

and tvs_of_opsig opmap =
  Set.Poly.union_list @@ List.map (ALMap.data (fst opmap)) ~f:tvs_of_val

and tvs_of_comp c =
  Set.Poly.union_list
    [
      tvs_of_opsig c.op_sig;
      tvs_of_val c.val_type;
      tvs_of_temp c.temp_eff;
      tvs_of_cont c.cont_eff;
    ]

and tvs_of_val = function
  | RGeneral (ts, _, p) | RTuple (ts, p) ->
      Set.Poly.union_list (tvs_of_pred p :: List.map ~f:tvs_of_val ts)
  | RRef (t, p) -> Set.union (tvs_of_pred p) (tvs_of_val t)
  | RArrow (x, t, c, p) ->
      Set.Poly.union_list
        [ tvs_of_val t; Set.remove (tvs_of_comp c) x; tvs_of_pred p ]
  | RForall (_penv, phis, c) ->
      Set.union (Set.concat_map ~f:Formula.tvs_of phis) (tvs_of_comp c)
  | RPoly (_svs, c) -> tvs_of_comp c

let rec pvs_of_cont = function
  | Pure -> Set.Poly.empty
  | Eff (_, c1, c2) -> Set.union (pvs_of_comp c1) (pvs_of_comp c2)
  | EVar _ -> Set.Poly.empty

and pvs_of_pred (_, phi) = Formula.pvs_of phi
and pvs_of_temp (p1, p2) = Set.union (pvs_of_pred p1) (pvs_of_pred p2)

and pvs_of_opsig opmap =
  Set.Poly.union_list @@ List.map (ALMap.data (fst opmap)) ~f:pvs_of_val

and pvs_of_comp c =
  Set.Poly.union_list
    [
      pvs_of_opsig c.op_sig;
      pvs_of_val c.val_type;
      pvs_of_temp c.temp_eff;
      pvs_of_cont c.cont_eff;
    ]

and pvs_of_val = function
  | RGeneral (ts, _, p) | RTuple (ts, p) ->
      Set.Poly.union_list (pvs_of_pred p :: List.map ~f:pvs_of_val ts)
  | RRef (t, p) -> Set.union (pvs_of_pred p) (pvs_of_val t)
  | RArrow (_, t, c, p) ->
      Set.Poly.union_list [ pvs_of_val t; pvs_of_comp c; pvs_of_pred p ]
  | RForall (penv, phis, c) ->
      Set.diff
        (Set.union (Set.concat_map ~f:Formula.pvs_of phis) (pvs_of_comp c))
        (Map.Poly.key_set penv)
  | RPoly (_svs, c) -> pvs_of_comp c

let rec pred_sort_env_of_cont ?(bpvs = Set.Poly.empty) = function
  | Pure -> Set.Poly.empty
  | Eff (_, c1, c2) ->
      Set.union
        (pred_sort_env_of_comp ~bpvs c1)
        (pred_sort_env_of_comp ~bpvs c2)
  | EVar _ -> Set.Poly.empty

and pred_sort_env_of_pred ?(bpvs = Set.Poly.empty) (_, phi) =
  Formula.pred_sort_env_of ~bpvs phi

and pred_sort_env_of_temp ?(bpvs = Set.Poly.empty) (p1, p2) =
  Set.union (pred_sort_env_of_pred ~bpvs p1) (pred_sort_env_of_pred ~bpvs p2)

and pred_sort_env_of_opsig ?(bpvs = Set.Poly.empty) opmap =
  Set.Poly.union_list
  @@ List.map (ALMap.data (fst opmap)) ~f:(pred_sort_env_of_val ~bpvs)

and pred_sort_env_of_comp ?(bpvs = Set.Poly.empty) c =
  Set.Poly.union_list
    [
      pred_sort_env_of_opsig ~bpvs c.op_sig;
      pred_sort_env_of_val ~bpvs c.val_type;
      pred_sort_env_of_temp ~bpvs c.temp_eff;
      pred_sort_env_of_cont ~bpvs c.cont_eff;
    ]

and pred_sort_env_of_val ?(bpvs = Set.Poly.empty) = function
  | RGeneral (params, _, p) | RTuple (params, p) ->
      Set.Poly.union_list
      @@ pred_sort_env_of_pred ~bpvs p
         :: List.map params ~f:(pred_sort_env_of_val ~bpvs)
  | RRef (param, p) ->
      Set.union
        (pred_sort_env_of_pred ~bpvs p)
        (pred_sort_env_of_val ~bpvs param)
  | RArrow (_, t, c, p) ->
      Set.Poly.union_list
        [
          pred_sort_env_of_val ~bpvs t;
          pred_sort_env_of_comp ~bpvs c;
          pred_sort_env_of_pred ~bpvs p;
        ]
  | RForall (penv, phis, c) ->
      let bpvs = Set.union bpvs @@ Map.Poly.key_set penv in
      Set.union
        (Set.concat_map ~f:(Formula.pred_sort_env_of ~bpvs) phis)
        (pred_sort_env_of_comp ~bpvs c)
  | RPoly (_svs, c) -> pred_sort_env_of_comp ~bpvs c

let rec args_of_comp c = args_of_val c.val_type

and args_of_val = function
  | RArrow (x, t, c, _) -> (x, t) :: args_of_comp c
  | _ -> []

let rec ret_of_comp c = ret_of_val c.val_type
and ret_of_val = function RArrow (_, _, c, _) -> ret_of_comp c | t -> t

let rec args_ret_of_comp c = args_ret_of_val c.val_type

and args_ret_of_val = function
  | RArrow (x, t, c, _) ->
      let args, ret = args_ret_of_comp c in
      ((x, t) :: args, ret)
  | t -> ([], t)

let rec mono_type_of_comp c = mono_type_of_val c.val_type

and mono_type_of_val = function
  | RForall (_, _, c) -> mono_type_of_comp c
  | RPoly (_, c) -> mono_type_of_comp c
  | t -> t

let eq_dt sort1 sort2 =
  match (sort1, sort2) with
  | T_dt.SDT dt1, T_dt.SDT dt2 ->
      String.(dt1.name = dt2.name)
      && Stdlib.(Datatype.params_of dt1 = Datatype.params_of dt2)
  | T_dt.SDT dt1, T_dt.SUS (name2, sorts2) ->
      String.(dt1.name = name2) && Stdlib.(Datatype.params_of dt1 = sorts2)
  | T_dt.SUS (name1, sorts1), T_dt.SDT dt2 ->
      String.(name1 = dt2.name) && Stdlib.(sorts1 = Datatype.params_of dt2)
  | T_dt.SUS (n1, sorts1), T_dt.SUS (n2, sorts2) ->
      String.(n1 = n2) && Stdlib.(sorts1 = sorts2)
  | _ -> false

let rec opsig_of (map, opt) = Sort.OpSig (ALMap.map map ~f:sort_of_val, opt)

and cont_of = function
  | Pure -> Sort.Pure (*ToDo*)
  | Eff (_, c1, c2) -> Sort.mk_cont_eff (triple_of_comp c1) (triple_of_comp c2)
  | EVar ev -> Sort.EVar ev

and triple_of_comp c =
  {
    op_sig = opsig_of c.op_sig;
    val_type = sort_of_val c.val_type;
    cont_eff = cont_of c.cont_eff;
  }

and sort_of_val = function
  | RGeneral (_ :: _, T_dt.SDT dt, _) when List.is_empty (Datatype.params_of dt)
    ->
      (* field parameters ([Field_parameters]) are not type parameters *)
      T_dt.SDT dt
  | RGeneral (params, T_dt.SDT dt, _) ->
      let sorts = List.map params ~f:sort_of_val in
      (*assert Stdlib.(sorts = Datatype.params_of dt);*)
      T_dt.SDT (Datatype.update_params dt sorts)
  | RGeneral (params, T_dt.SUS (name, _sorts'), _) ->
      let sorts = List.map params ~f:sort_of_val in
      (*assert Stdlib.(sorts = sorts');*)
      T_dt.SUS (name, sorts)
  | RGeneral (params, sort, _) ->
      if List.is_empty params then sort
      else failwith @@ Term.str_of_sort sort ^ " has non-empty parameters: "
  (*^ String.concat_map_list ~sep:", " params ~f:(str_of_val ~config:!cgen_config(*ToDo*))*)
  | RTuple (elems, _) -> T_tuple.STuple (List.map elems ~f:sort_of_val)
  | RRef (elem, _) -> T_ref.SRef (sort_of_val elem)
  | RArrow (_, t, c, _) -> Sort.SArrow (sort_of_val t, triple_of_comp c)
  | RForall (_, _, c) ->
      let c = triple_of_comp c in
      if Sort.is_pure_triple c then c.val_type else failwith "sort_of_val"
  | RPoly (svs, c) ->
      let c = triple_of_comp c in
      Sort.mk_poly svs
      @@ if Sort.is_pure_triple c then c.val_type else failwith "sort_of_val"

let sort_of_comp c = sort_of_val c.val_type

(** Printer *)

let str_of_pred (x, phi) =
  sprintf "%s. %s" (Ident.name_of_tvar x) (Formula.str_of phi)

let rec str_of_temp (pred1, pred2) =
  (*String.paren @@*) sprintf "%s, %s" (str_of_pred pred1) (str_of_pred pred2)

and str_of_cont ~config = function
  | Pure -> "_"
  | Eff (x, c1, c2) ->
      sprintf "(forall %s. %s) => %s" (Ident.name_of_tvar x)
        (str_of_comp ~config c1) (str_of_comp ~config c2)
  | EVar ev -> Ident.name_of_evar ev

and str_of_opsig ~config (map, _ (*ToDo*)) =
  sprintf "{%s}"
  @@ String.concat_map_list (ALMap.to_alist map) ~sep:", " ~f:(fun (op, t) ->
         sprintf "%s: %s" op (str_of_val ~config t))

and str_of_comp ~config c =
  let b = (not config.enable_temp_eff) || is_pure_temp c.temp_eff in
  sprintf
    (if is_pure_opsig c.op_sig && b && is_pure_cont c.cont_eff then "%s%s%s%s"
     else "(%s%s%s%s)")
    (if is_pure_opsig c.op_sig then ""
     else str_of_opsig ~config c.op_sig ^ " |> ")
    (str_of_val ~config c.val_type)
    (if b then "" else " & " ^ str_of_temp c.temp_eff)
    (if is_pure_cont c.cont_eff then ""
     else " / " ^ str_of_cont ~config c.cont_eff)

and with_pred (x, phi) s =
  if is_trivial_pred (x, phi) then s
  else sprintf "{%s: %s | %s}" (Ident.name_of_tvar x) s (Formula.str_of phi)

and str_of_val ~config = function
  | RGeneral (params, sort, pred) ->
      let sort_name =
        match sort with
        | T_dt.SDT dt -> Datatype.name_of dt
        | _ -> Term.str_of_sort sort
      in
      with_pred pred
      @@
      if List.is_empty params then sort_name
      else
        String.concat_map_list_append ~sep:"," params ~f:(str_of_val ~config)
          sort_name
  | RTuple (elems, pred) ->
      with_pred pred @@ String.paren
      @@ String.concat_map_list ~sep:" * " elems ~f:(str_of_val ~config)
  | RRef (elem, pred) ->
      with_pred pred @@ sprintf "%s ref" @@ String.paren
      @@ str_of_val ~config elem
  | RArrow (x, t, c, pred) ->
      with_pred pred
      @@
      if Set.mem (tvs_of_comp c) x then
        sprintf "(%s:%s) -> %s" (Ident.name_of_tvar x) (str_of_val ~config t)
          (str_of_comp ~config c)
      else
        let s = sort_of_val t in
        sprintf "%s -> %s"
          ((if Sort.is_arrow s || Sort.is_poly s then String.paren else Fn.id)
          @@ str_of_val ~config t)
          (str_of_comp ~config c)
  | RForall (penv, phis, c) ->
      if Map.Poly.is_empty penv && Set.is_empty phis then str_of_comp ~config c
      else if Set.is_empty phis then
        sprintf "forall %s. %s"
          (String.concat_map_list ~sep:"," ~f:Ident.name_of_pvar
          @@ Map.Poly.keys penv)
          (str_of_comp ~config c)
      else
        sprintf "forall (%s | %s). %s"
          (String.concat_map_list ~sep:"," ~f:Ident.name_of_pvar
          @@ Map.Poly.keys penv)
          (String.concat_map_set ~sep:"; " ~f:Formula.str_of phis)
          (str_of_comp ~config c)
  | RPoly (svs, c) ->
      if Set.is_empty svs then
        failwith "[str_of_val.RPoly]" (*str_of_comp ~config c*)
      else if Set.is_singleton svs then
        sprintf "forall %s. %s"
          (Ident.name_of_svar @@ Set.choose_exn svs)
          (str_of_comp ~config c)
      else
        sprintf "forall (%s). %s"
          (String.concat_map_set ~sep:"," ~f:Ident.name_of_svar svs)
          (str_of_comp ~config c)

(** Construction *)

let mk_fresh_tvar_with pre = Ident.mk_fresh_tvar ~prefix:(Some ("$" ^ pre)) ()
let mk_fresh_trivial_pred () = (mk_fresh_tvar_with "v", Formula.mk_true ())
let mk_rbase sort p = RGeneral ([], sort, p)
let mk_rcompound params sort p = RGeneral (params, sort, p)
let mk_rdt params dt p = RGeneral (params, T_dt.SDT dt, p)
let mk_rus params name sorts p = RGeneral (params, T_dt.SUS (name, sorts), p)
let mk_rtuple elems p = RTuple (elems, p)
let mk_rref elem p = RRef (elem, p)
let mk_rarrow x t c p = RArrow (x, t, c, p)

let mk_type_poly ~config svs1 = function
  | c when is_pure_comp ~config c -> (
      match c.val_type with
      | RPoly (svs2, c) -> RPoly (Set.union svs1 svs2, c)
      | _ -> if Set.is_empty svs1 then c.val_type else RPoly (svs1, c))
  | c ->
      assert (Fn.non Set.is_empty svs1);
      RPoly (svs1, c)

let mk_pred_poly ~config penv1 constrs1 c =
  if is_pure_comp ~config c then
    match c.val_type with
    | RForall (penv2, constrs2, c) ->
        RForall (Map.force_merge penv1 penv2, Set.union constrs1 constrs2, c)
    | _ ->
        if Map.Poly.is_empty penv1 && Set.is_empty constrs1 then c.val_type
        else RForall (penv1, constrs1, c)
  else (
    assert (Fn.non Map.Poly.is_empty penv1);
    RForall (penv1, constrs1, c))

let filter_dom ~config =
  List.filter ~f:(fun (_, sort) ->
      if Sort.is_arrow sort then config.depend_on_func_args
      else if T_ref.is_ref_sort sort then config.depend_on_ref_args
      else if Datatype.is_unit_sort sort then config.depend_on_unit_args
      else true)

(* ---- Predicate-polymorphic operation signatures ----

   POPL 2024's signatures (Kawamata, Unno, Sekiyama, Terauchi, "Answer
   Refinement Modification", POPL 2024) give each operation a type scheme
   [op : forall Y. (x:T1) -> ((y:T2) -> C1) -> C2]: a [perform] instantiates
   [Y] at predicates over its own scope, a handler clause is typed with [Y]
   rigid, and two signatures are compared entry by entry under the same
   prefix, never instantiating it.  The fragment taken here: one predicate
   variable [Y_op] per operation and ground entry sort, over the operation's
   arguments, the resumed value and the continuation's answer; [C1] is
   [{r | Y_op(x, y, r)}]; [C1] and [C2] are pure computations of a base sort
   with no signature of their own; [T1] does not mention [Y_op] (a
   [perform] would need its argument inside [T1] at the instance, a head
   occurrence no clause can state with the instance as a premise), and [T2]
   mentions it only under [op_poly_resumed_value_in_scope] (a [perform]
   assumes [T2] of the value it receives, a body occurrence, which takes the
   instance premise as [C2] does).

   [Y_op] is a universally quantified Bool-valued function (an array term
   applied by [select]), and every refinement predicate made while a scope
   is open ([op_poly_scope]: the unknowns of a clause's result and its
   internals, of a template entry's [C2]) takes the scope's universals as
   leading arguments, recorded in [op_poly_deps]: those predicates are the
   Henkin functions of [Y_op] the scheme needs.  Sound: a solution read at
   each value of [Y_op] types every clause for that value, and a [perform]'s
   instance is one value (the [perform]'s clause carries the premise
   [forall a. Y_op(a) => K(a)] with [K] its instance).  All three tables are
   per file, emptied with [reset_op_poly]. *)

(* the universal of each operation in the fragment, keyed by the operation's
   name and its entry sort *)
let op_universals : (string, Ident.tvar * Sort.t) Hashtbl.t =
  (* global-ok: per file, reset by [reset_op_poly], in the one domain where
     RCaml translates a program *)
  Hashtbl.create (module String)

(* the universals every refinement predicate made now depends on *)
let op_poly_scope : (Ident.tvar * Sort.t) list ref = ref [] (* global-ok: as [op_universals] *)

(* the dependency set of each predicate that depends on an operation's
   universal, in the order of its leading arguments; a use's copy of such a
   predicate is entered with the same set ([instance_copy]) *)
let op_poly_deps : (Ident.pvar, (Ident.tvar * Sort.t) list) Hashtbl.t =
  (* global-ok: as [op_universals] *)
  Hashtbl.Poly.create ()

let reset_op_poly () =
  Hashtbl.clear op_universals;
  op_poly_scope := [];
  Hashtbl.clear op_poly_deps

let op_poly_deps_of pv = Option.value ~default:[] (Hashtbl.find op_poly_deps pv)

(* [with_op_poly_scope unis f] runs [f] with [unis] added to the scope, so
   that every refinement predicate [f] makes depends on them as well *)
let with_op_poly_scope unis f =
  if List.is_empty unis then f ()
  else
    let saved = !op_poly_scope in
    op_poly_scope :=
      saved
      @ List.filter unis ~f:(fun (u, _) ->
            not (List.exists saved ~f:(fun (u', _) -> Ident.tvar_equal u u')));
    Exn.protect ~f ~finally:(fun () -> op_poly_scope := saved)

(* The shape of an operation's entry sort in the fragment:
   [x1 -> .. -> xn -> (y -> C1) -> C2] with first-order arguments and [C1],
   [C2] pure, with no signature and no sort variable, each of a base sort or
   a first-order function [s1 -> .. -> sm -> b] (a handler that threads a
   state answers with one); gives the argument sorts, the resumed value's
   sort, [C1]'s argument sorts and result sort, and [C2]'s sort. *)
let op_entry_shape sort =
  let ground s = Set.is_empty (Term.svs_of_sort s) in
  let base s = ground s && not (Sort.is_arrow s) in
  let rec fo_fun = function
    | Sort.SArrow (a, c) when base a && Sort.is_pure_triple c ->
        Option.map (fo_fun c.val_type) ~f:(fun (args, r) -> (a :: args, r))
    | s when base s -> Some ([], s)
    | _ -> None
  in
  let pure_fo (c : Sort.c) =
    if Sort.is_pure c.cont_eff && Sort.is_empty_closed_opsig c.op_sig then
      fo_fun c.val_type
    else None
  in
  let rec go acc = function
    | Sort.SArrow (Sort.SArrow (sy, c1), c2) when base sy -> (
        match (pure_fo c1, pure_fo c2) with
        | Some (ss, sr), Some _ -> Some (List.rev acc, sy, ss, sr, c2.val_type)
        | _ -> None)
    | Sort.SArrow (sx, c) when base sx && Sort.is_pure_triple c ->
        go (sx :: acc) c.val_type
    | _ -> None
  in
  go [] sort

(* the universal [Y_op] of operation [op] whose entry has sort [sort], made on
   first request; [None] when the option is off, the encoding copies (whose
   let-time elimination does not keep the instantiation premises apart), or
   the entry is outside the fragment *)
let op_universal ~config op sort =
  if
    (not config.per_operation_polymorphism)
    || Stdlib.(config.pred_poly_encoding = Copying)
  then None
  else
    match op_entry_shape sort with
    | None -> None
    | Some (xs, sy, ss, sr, _) ->
        let key = op ^ ":" ^ Term.str_of_sort sort in
        Some
          (Hashtbl.find_or_add op_universals key ~default:(fun () ->
               ( Ident.Tvar
                   ("!op." ^ op ^ "." ^ Int.to_string (Hashtbl.length op_universals)),
                 T_array.of_arrow
                 @@ Sort.mk_fun (xs @ (sy :: ss) @ [ sr; T_bool.SBool ]) )))

let mk_refpred ~config pv dom v sort =
  let args, sorts = List.unzip @@ filter_dom ~config dom in
  let args, sorts =
    match !op_poly_scope with
    | [] -> (args, sorts)
    | unis ->
        Hashtbl.set op_poly_deps ~key:pv ~data:unis;
        ( List.map unis ~f:(fun (u, s) -> Term.mk_var u s) @ args,
          List.map unis ~f:snd @ sorts )
  in
  (*let sort = Sort.pure_sort_of sort in
    let sorts = List.map ~f:Sort.pure_sort_of sorts in*)
  Formula.mk_atom
  @@ Atom.mk_pvar_app pv (sorts @ [ sort ]) (args @ [ Term.mk_var v sort ])

let position_of position id = sprintf "%s[:%d]" position id

let papp_of ~config either dom v sort =
  let name =
    match either with
    | First (Some (base, position, id)) -> base ^ position_of position id
    | First None -> name_of_pvar @@ mk_fresh_pvar ()
    | Second prefix -> name_of_pvar @@ mk_fresh_pvar ~prefix:(Some prefix) ()
  in
  mk_refpred ~config (Pvar name) dom v sort

let mk_temp_val () =
  let x = mk_fresh_tvar_with "fin" in
  ( ( x,
      Formula.eq (Term.mk_var x @@ T_trace.STrace true)
      @@ T_trace.mk_eps () ),
    (mk_fresh_tvar_with "inf", Formula.mk_false ()) )

let mk_temp_trivial () =
  ( (mk_fresh_tvar_with "fin", Formula.mk_true ()),
    (mk_fresh_tvar_with "inf", Formula.mk_true ()) )

let mk_temp_fresh ~config dom =
  let x = mk_fresh_tvar_with "fin" in
  ( (x, papp_of ~config (Second "fin_pred") dom x @@ T_trace.STrace true),
    let y = mk_fresh_tvar_with "inf" in
    (y, papp_of ~config (Second "inf_pred") dom y @@ T_trace.STrace false)
  )

let rec nu_of_cont x = function
  | Pure -> Formula.mk_true ()
  | Eff (_, _, c) -> nu_of_comp x c
  | EVar _ -> assert false

and nu_of_comp x c =
  let (_, _), (y, phi) = c.temp_eff in
  Formula.and_of
    [ Formula.rename (Map.Poly.singleton y x) phi; nu_of_cont x c.cont_eff ]

let conj_pred_val (z, psi) = function
  | RGeneral (params, sort, (x, phi)) ->
      let psi = Formula.rename (Map.Poly.singleton z x) psi in
      mk_rcompound params sort (x, Formula.and_of [ phi; psi ])
  | RTuple (elems, (x, phi)) ->
      let psi = Formula.rename (Map.Poly.singleton z x) psi in
      mk_rtuple elems (x, Formula.and_of [ phi; psi ])
  | RRef (elem, (x, phi)) ->
      let psi = Formula.rename (Map.Poly.singleton z x) psi in
      mk_rref elem (x, Formula.and_of [ phi; psi ])
  | RArrow (y, t, c, (x, phi)) ->
      let psi = Formula.rename (Map.Poly.singleton z x) psi in
      mk_rarrow y t c (x, Formula.and_of [ phi; psi ])
  | RForall (_penv, _phis, _c) -> failwith "not supported"
  | RPoly (_svs, _c) -> failwith "not supported"

let rec simple_val_of_sort ~config ?(svmap = Map.Poly.empty) = function
  | Sort.SPoly (svs, sort) ->
      mk_type_poly ~config svs @@ simple_pure_comp_of_sort ~config ~svmap sort
  | Sort.SArrow (s, c) ->
      mk_rarrow (mk_fresh_tvar_with "x")
        (simple_val_of_sort ~config ~svmap s)
        (simple_comp_of_sort ~config ~svmap ~temp:false ~opsig:(`Sort c.op_sig)
           ~cont:c.cont_eff c.val_type)
        (mk_fresh_trivial_pred ())
  | Sort.SVar svar when Map.Poly.mem svmap svar -> Map.Poly.find_exn svmap svar
  | T_tuple.STuple sorts ->
      let elems = List.map sorts ~f:(simple_val_of_sort ~config ~svmap) in
      mk_rtuple elems @@ mk_fresh_trivial_pred ()
  | T_dt.SDT dt ->
      let sorts = Datatype.params_of dt in
      let params = List.map sorts ~f:(simple_val_of_sort ~config ~svmap) in
      mk_rdt params dt @@ mk_fresh_trivial_pred ()
  | T_dt.SUS (name, sorts) ->
      let params = List.map sorts ~f:(simple_val_of_sort ~config ~svmap) in
      mk_rcompound params (T_dt.SUS (name, sorts)) @@ mk_fresh_trivial_pred ()
  | T_ref.SRef sort ->
      mk_rref
        (simple_val_of_sort ~config ~svmap sort)
        (mk_fresh_trivial_pred ())
  | sort -> mk_rbase sort @@ mk_fresh_trivial_pred ()

and simple_comp_of_val ~config ?(svmap = Map.Poly.empty) ?(temp = false)
    ?(opsig = `Refined (ALMap.empty, None (*ToDo*))) ?(cont = Sort.Pure)
    val_type =
  {
    op_sig =
      (match opsig with
      | `Refined ropsig -> ropsig
      | `Sort (Sort.OpSig (opmap, r)) ->
          (ALMap.map opmap ~f:(simple_val_of_sort ~config ~svmap), r)
      | _ -> failwith "[simple_comp_of_val]");
    val_type;
    temp_eff = mk_temp_trivial ();
    cont_eff = simple_cont_of ~config ~svmap ~temp cont;
  }

and simple_cont_of ~config ~svmap ~temp = function
  | Sort.Pure -> Pure
  | Sort.Eff (c1, c2) ->
      let x = mk_fresh_tvar_with "x" in
      let c1 =
        simple_comp_of_sort ~config ~svmap ~temp ~opsig:(`Sort c1.op_sig)
          ~cont:c1.cont_eff c1.val_type
      in
      let c2 =
        simple_comp_of_sort ~config ~svmap ~temp ~opsig:(`Sort c2.op_sig)
          ~cont:c2.cont_eff c2.val_type
      in
      Eff (x, c1, c2)
  | Sort.EVar ev -> EVar ev
  | cont ->
      failwith
      @@ sprintf "[simple_cont_of] %s not supported" (Term.str_of_cont cont)

and simple_pure_comp_of_val ~config ?(svmap = Map.Poly.empty) =
  simple_comp_of_val ~config ~svmap ~temp:false
    ~opsig:(`Refined (ALMap.empty, None))
    ~cont:Sort.Pure

and simple_comp_of_sort ~config ?(svmap = Map.Poly.empty) ~temp ~opsig ~cont
    sort =
  simple_comp_of_val ~config ~svmap ~temp ~opsig ~cont
  @@ simple_val_of_sort ~config ~svmap sort

and simple_pure_comp_of_sort ~config ?(svmap = Map.Poly.empty) sort =
  simple_pure_comp_of_val ~config ~svmap
  @@ simple_val_of_sort ~config ~svmap sort

(** Pure functions supplied from outside the program *)

(* the curried argument sorts and the result sort of a function sort *)
let rec args_ret_of_arrow_sort = function
  | Sort.SArrow (s, c) ->
      let args, ret = args_ret_of_arrow_sort c.val_type in
      (s :: args, ret)
  | s -> ([], s)

(* [(x1:s1) -> ... -> {r:s | r = u[x1]...[xn]}] for the universal [u] of
   array sort [usort]: the type of a function that is one function [u] for
   the whole execution, so that calls with equal arguments return equal
   results; each call is total and has no effect.  Requires: [usort] is the
   curried array sort ([T_array.of_arrow]) of the function sort [sort]. *)
let pure_function_rtype ~config sort u usort =
  let rec go xs = function
    | Sort.SArrow (s, c) ->
        let x = mk_fresh_tvar_with "x" in
        mk_rarrow x
          (simple_val_of_sort ~config s)
          (simple_comp_of_val ~config (go (xs @ [ Term.mk_var x s ]) c.val_type))
          (mk_fresh_trivial_pred ())
    | s ->
        let r = mk_fresh_tvar_with "v" in
        let app = T_array.mk_select_app (Term.mk_var u usort) xs in
        mk_rbase s (r, Formula.eq (Term.mk_var r s) app)
  in
  go [] sort

(* [t], the type of an external, with every call along its curried result
   spine read as returning: each computation [c] of
   [(x1:t1) -> c1], [c1 = ... (xn:tn) -> cn] gets the infinite-trace part
   of its temporal effect false, its finite-trace part kept.  The argument
   types are not touched: a function-typed argument is a closure of the
   program, whose calls end as the program's code says.
   Ensures: the result has the shape of [t] and differs only in those
   infinite-trace predicates. *)
let rec returning_calls = function
  | RArrow (x, t, c, pred) ->
      let fin, (y, _) = c.temp_eff in
      RArrow
        ( x,
          t,
          {
            c with
            val_type = returning_calls c.val_type;
            temp_eff = (fin, (y, Formula.mk_false ()));
          },
          pred )
  | RPoly (svs, c) -> RPoly (svs, { c with val_type = returning_calls c.val_type })
  | RForall (penv, phis, c) ->
      RForall (penv, phis, { c with val_type = returning_calls c.val_type })
  | (RGeneral _ | RTuple _ | RRef _) as t -> t

(* the type [t] of an external of unknown meaning as [external_return]
   reads its calls' endings (see [External_return]) *)
let external_rtype_by_return ~config t =
  match config.external_return with
  | External_return.Returns -> returning_calls t
  | External_return.May_not_return -> t

(* whether [x] names a universal function variable: the universal of a pure
   external, of a [pure] binder or of a functor parameter's member.  Their
   names start with [!], which no OCaml identifier and no name the
   constraint generator draws does. *)
let is_universal_function_var x =
  String.is_prefix (Ident.name_of_tvar x) ~prefix:"!"

(* The universals of the [pure] binders read so far ([pure_binder_type]), in
   the order met, each with its array sort.  Per input file: the constraint
   generator sets it before reading a file (to the universals an earlier
   reading of the same file found, which it binds before the file's first
   item), and constraint generation runs before any solver domain exists. *)
let pure_binder_universals : (Ident.tvar * Sort.t) list ref = (* global-ok: per file *)
  ref []

(* The type of a parameter [x] declared [(x : pure t) -> ...] in an
   annotation, or of an entry point's function-typed parameter read under
   [external_determinism = Pure]: [t] a function type, read as one function
   of the whole execution ([pure_function_rtype]) named by the universal
   [!name], which is registered in [pure_binder_universals].  The binder
   ranges over every total function of [t]'s sort: a constraint over it
   holds for every value of the universal, and an unknown may depend on it
   when the universal is in scope where the unknown is made.  Two binders
   of one [name] denote one universal (so they must have one sort).
   Requires: [t] is a function type whose arguments and result are of base
   sort (integer, boolean, real, unit) and with no type variable; anything
   else is refused, since a function-typed argument would need a universal
   of higher order. *)
let pure_binder_type ~config ~name t =
  let refuse why =
    Common.Refusal.refuse "the parameter %s cannot be read as pure: %s" name
      why
  in
  let sort = sort_of_val t in
  if not (Set.is_empty (Term.svs_of_sort sort)) then
    refuse "its type has a type variable";
  let args, ret = args_ret_of_arrow_sort sort in
  if List.is_empty args then refuse "it is not a function";
  let is_base s =
    Term.is_int_sort s || Term.is_bool_sort s || Term.is_real_sort s
    || Datatype.is_unit_sort s
  in
  List.iter (args @ [ ret ]) ~f:(fun s ->
      if not (is_base s) then
        refuse
          (sprintf "an argument or the result is of sort %s, not of base sort"
             (Term.str_of_sort s)));
  let usort = T_array.of_arrow @@ Sort.mk_fun (args @ [ ret ]) in
  let u = Ident.Tvar ("!" ^ name) in
  (match
     List.Assoc.find !pure_binder_universals u ~equal:Ident.tvar_equal
   with
  | Some usort' ->
      if not (Stdlib.( = ) usort usort') then
        refuse "another pure parameter of this name has another type"
  | None -> pure_binder_universals := !pure_binder_universals @ [ (u, usort) ]);
  pure_function_rtype ~config sort u usort

(** Field parameters ([Field_parameters]) *)

(* the sorts of the fields of [dt], constructors in declaration order and
   fields in order: the order of a value's field parameters *)
let field_sorts_of dt =
  (* a field's sort names [dt] itself by [SUS] where the declaration is not
     yet complete (under an arrow); the templates of the field parameters
     must name it as the enclosing [SDT], or the same variable would get two
     sorts in one constraint *)
  let name = Datatype.name_of dt in
  let rec resolve = function
    | T_dt.SUS (name', []) when String.(name' = name) -> T_dt.SDT dt
    | Sort.SArrow (s, c) ->
        Sort.SArrow (resolve s, { c with val_type = resolve c.val_type })
    | T_tuple.STuple ss -> T_tuple.STuple (List.map ss ~f:resolve)
    | T_ref.SRef s -> T_ref.SRef (resolve s)
    | T_dt.SUS (name', ss) -> T_dt.SUS (name', List.map ss ~f:resolve)
    | sort -> sort
  in
  List.map ~f:resolve
  @@ List.concat_map (Datatype.conses_of dt) ~f:(Datatype.sorts_of_cons dt)

(* the index of the first field of the constructor [cons_name] of [dt] among
   [field_sorts_of dt] *)
let field_offset_of dt cons_name =
  let rec go acc = function
    | [] -> failwith ("[field_offset_of] no constructor " ^ cons_name)
    | cons :: conses ->
        if String.(Datatype.name_of_cons cons = cons_name) then acc
        else go (acc + List.length (Datatype.sorts_of_cons dt cons)) conses
  in
  go 0 (Datatype.conses_of dt)

(* whether a template of [dt] gets field parameters: [Field_parameters] is
   chosen, [dt] has no type parameter and one of its fields is a function *)
let has_field_parameters ~config dt =
  Stdlib.(config.function_field_refinement = Field_parameters)
  && List.is_empty (Datatype.params_of dt)
  && List.exists (field_sorts_of dt) ~f:Sort.is_arrow

(* whether [params], the parameter list of a value type of [dt], is a list of
   field parameters: a datatype without type parameters has an empty list
   otherwise *)
let are_field_params params dt =
  (not (List.is_empty params)) && List.is_empty (Datatype.params_of dt)

(* every field of [dt] at its simple type: the field parameters that a value
   of [dt] with no parameters stands for *)
let simple_field_params ~config dt =
  List.map (field_sorts_of dt) ~f:(simple_val_of_sort ~config)

(* [unfold_back_refs ~refresh dt params t] replaces each back-reference in [t] (an
   occurrence of the datatype [dt] with no parameters, inside a field
   parameter of [dt], named by [SDT] or, as a field's sort names its own
   datatype under an arrow, by [SUS]) by the enclosing instance [dt], whose field parameters
   are [params], each passed through [refresh] at each occurrence (a renaming
   of its bound variables, so that a parameter unfolded inside itself does
   not bind a variable twice).  [params] are not themselves unfolded: one
   unfolding is what a match or a construction takes. *)
let rec unfold_back_refs ~refresh dt params = function
  | RGeneral ([], sort, pred)
    when match sort with
         | T_dt.SDT dt' -> String.(Datatype.name_of dt' = Datatype.name_of dt)
         | T_dt.SUS (name, []) -> String.(name = Datatype.name_of dt)
         | _ -> false ->
      RGeneral (List.map params ~f:refresh, T_dt.SDT dt, pred)
  | RGeneral (ts, sort, pred) ->
      RGeneral (List.map ts ~f:(unfold_back_refs ~refresh dt params), sort, pred)
  | RTuple (ts, pred) ->
      RTuple (List.map ts ~f:(unfold_back_refs ~refresh dt params), pred)
  | RRef (t, pred) -> RRef (unfold_back_refs ~refresh dt params t, pred)
  | RArrow (x, t, c, pred) ->
      RArrow
        ( x,
          unfold_back_refs ~refresh dt params t,
          unfold_back_refs_comp ~refresh dt params c,
          pred )
  | RForall (penv, phis, c) ->
      RForall (penv, phis, unfold_back_refs_comp ~refresh dt params c)
  | RPoly (svs, c) -> RPoly (svs, unfold_back_refs_comp ~refresh dt params c)

and unfold_back_refs_comp ~refresh dt params c =
  let cont = function
    | Pure -> Pure
    | Eff (x, c1, c2) ->
        Eff
          ( x,
            unfold_back_refs_comp ~refresh dt params c1,
            unfold_back_refs_comp ~refresh dt params c2 )
    | EVar ev -> EVar ev
  in
  {
    c with
    op_sig =
      (let map, opt = c.op_sig in
       (ALMap.map map ~f:(unfold_back_refs ~refresh dt params), opt));
    val_type = unfold_back_refs ~refresh dt params c.val_type;
    cont_eff = cont c.cont_eff;
  }

(* [field_param_polarities dt] says, for each field parameter of [dt], how
   two instances are compared: [(true, false)] covariantly, [(true, true)]
   both ways.  Covariant suffices when the field mentions [dt] only at
   positive positions: two back-references met inside then compare under the
   hypothesis that the enclosing instances do.  A field that mentions [dt]
   at a negative position (an arrow's domain), in a reference or array, an
   operation signature, an answer type or another datatype's parameter
   needs the converse instance as well, which only comparing both ways
   provides: under covariant comparison a stored function [d -> int] could
   be taken out at an instance whose back-reference promises less of its
   argument than the function was built to require. *)
let field_param_polarities dt =
  let name = Datatype.name_of dt in
  let rec neg pol = function
    | T_dt.SDT dt' when String.(Datatype.name_of dt' = name) -> not pol
    | T_dt.SUS (name', _) when String.(name' = name) -> not pol
    | Sort.SArrow (s, c) -> neg (not pol) s || neg_triple pol c
    | Sort.SPoly (_, s) -> neg pol s
    | T_tuple.STuple ss -> List.exists ss ~f:(neg pol)
    | (T_ref.SRef s | T_seq.SSeq s) as _sort -> mentions s
    | T_array.SArray (s1, s2) -> mentions s1 || mentions s2
    | T_dt.SDT dt' -> List.exists (Datatype.params_of dt') ~f:mentions
    | T_dt.SUS (_, ss) -> List.exists ss ~f:mentions
    | _ -> false
  and neg_triple pol (c : Sort.c) =
    neg pol c.val_type
    || (match c.op_sig with
       | Sort.OpSig (map, _) -> List.exists (ALMap.data map) ~f:mentions
       | _ -> false)
    ||
    match c.cont_eff with
    | Sort.Eff (c1, c2) -> mentions_triple c1 || mentions_triple c2
    | _ -> false
  and mentions s = neg true s || neg false s
  and mentions_triple c = neg_triple true c || neg_triple false c in
  List.map (field_sorts_of dt) ~f:(fun s ->
      if neg true s then (true, true) else (true, false))

let rec val_of_sort ~(*~print*) config ?(refine = true)
    ?(svmap = Map.Poly.empty) ?(name = None) dom = function
  | Sort.SVar svar as sort ->
      if Map.Poly.mem svmap svar then Map.Poly.find_exn svmap svar
      else
        mk_rbase sort
        @@
        let v = mk_fresh_tvar_with "v" in
        ( v,
          if refine && config.gen_ref_pred_for_type_vars then
            papp_of ~config (First name) dom v sort
          else Formula.mk_true () )
  | Sort.SArrow (sarg, c) as sort ->
      let x = mk_fresh_tvar_with "x" in
      let name_arg =
        if config.gen_ref_pred_for_fun_types || Sort.is_arrow sarg then
          match name with
          | Some (base, position, id) -> Some (base, position_of position id, 0)
          | None -> None
        else name
      in
      let name_ret =
        match if Sort.is_arrow sarg then name else name_arg with
        | Some (base, position, id) -> Some (base, position, id + 1)
        | None -> None
      in
      let t =
        let refine =
          Fn.non Sort.is_pure c.cont_eff
          (*ToDo:[opsig]?*)
          || not
               (config.never_fail
               || config.can_fail_only_at_total_apps && Sort.is_arrow c.val_type
               )
        in
        val_of_sort ~config ~refine ~svmap ~name:name_arg dom sarg
      in
      let c =
        let dom' = dom @ [ (Term.mk_var x sarg, sarg) ] in
        let temp =
          not
            (config.can_cause_temp_eff_only_at_total_apps
           && Sort.is_arrow c.val_type)
        in
        let opsig = `Sort c.op_sig in
        let refine = (*ToDo*) true in
        comp_of_sort ~config ~refine ~svmap ~temp ~opsig ~cont:c.cont_eff
          ~name:name_ret dom' c.val_type
      in
      mk_rarrow x t c
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine && config.gen_ref_pred_for_fun_types then
          papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | Sort.SPoly (svs, s) ->
      let refine = (*ToDo*) refine in
      mk_type_poly ~config svs
      @@ pure_comp_of_sort ~config ~refine ~svmap ~name dom s
  | T_tuple.STuple sorts as sort ->
      let elems =
        let refine = config.gen_ref_pred_for_tup_elems in
        List.mapi sorts ~f:(fun i s ->
            let name =
              match name with
              | Some (base, position, id) ->
                  Some (base, position_of position id, i)
              | None -> None
            in
            val_of_sort ~config ~refine ~svmap ~name dom s)
      in
      mk_rtuple elems
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine then papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | T_dt.SDT dt as sort when has_field_parameters ~config dt ->
      (* a fresh template of each field parameter; inside them no datatype
         gets field parameters of its own, so an occurrence of [dt] there is
         a back-reference *)
      let params =
        let config = { config with function_field_refinement = Like_other_fields } in
        List.mapi (field_sorts_of dt) ~f:(fun i s ->
            let name =
              match name with
              | Some (base, position, id) ->
                  Some (base, position_of position id, i)
              | None -> None
            in
            val_of_sort ~config ~refine:true ~svmap ~name dom s)
      in
      mk_rdt params dt
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine then papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | T_dt.SDT dt as sort ->
      let params =
        let refine = config.gen_ref_pred_for_dt_params in
        List.mapi (Datatype.params_of dt) ~f:(fun i s ->
            let name =
              match name with
              | Some (base, position, id) ->
                  Some (base, position_of position id, i)
              | None -> None
            in
            val_of_sort ~config ~refine ~svmap ~name dom s)
      in
      mk_rdt params dt
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine then papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | T_dt.SUS (_, params) as sort ->
      let params =
        let refine = config.gen_ref_pred_for_dt_params in
        List.mapi params ~f:(fun i s ->
            let name =
              match name with
              | Some (base, position, id) ->
                  Some (base, position_of position id, i)
              | None -> None
            in
            val_of_sort ~config ~refine ~svmap ~name dom s)
      in
      mk_rcompound params sort
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine then papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | T_ref.SRef s as sort ->
      let refine = (*ToDo*) true in
      let name_elem =
        match name with
        | Some (base, position, id) -> Some (base, position_of position id, 0)
        | None -> None
      in
      let elem = val_of_sort ~config ~refine ~svmap ~name:name_elem dom s in
      mk_rref elem
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine && config.gen_ref_pred_for_ref_types then
          papp_of ~config (First name) dom v sort
        else Formula.mk_true () )
  | sort ->
      mk_rbase sort
      @@
      let v = mk_fresh_tvar_with "v" in
      ( v,
        if refine then papp_of ~config (First name) dom v sort
        else Formula.mk_true () )

and comp_of_val ~config ?(svmap = Map.Poly.empty) ?(temp = false)
    ?(opsig = `Refined (ALMap.empty, None (*ToDo*))) ?(cont = Sort.Pure) dom
    val_type =
  {
    op_sig =
      (match opsig with
      | `Refined (rmap, opt) -> (rmap, opt)
      | `Sort (Sort.OpSig (opmap, r)) ->
          let refine = (*ToDo*) true in
          ( ALMap.mapi opmap ~f:(fun op sort ->
                match op_universal ~config op sort with
                | Some y -> op_entry_template ~config y dom sort
                | None -> val_of_sort ~config ~refine ~svmap dom sort),
            r )
      | _ -> failwith "[comp_of_val]");
    val_type;
    temp_eff =
      (if config.enable_temp_eff then
         if temp then mk_temp_fresh ~config dom else mk_temp_val ()
       else mk_temp_trivial ());
    cont_eff =
      to_cont ~config ~svmap dom ~temp ~sort:(Some (sort_of_val val_type)) cont;
  }

(* The template of an operation's signature entry in the polymorphic
   fragment ([op_universal]), [x1:T1 -> .. -> (k:(y:T2) -> {r | Y(x, y, r)})
   -> C2]: the continuation's answer is the operation's universal [y_op]
   itself, and [C2]'s refinement predicates are made in [y_op]'s scope, so
   they depend on it.  Two such entries compared by subtyping give the
   tautology [Y => Y] on the continuation and a clause over [Y] on [C2],
   which is the comparison of two schemes under one prefix.  With
   [op_poly_resumed_value_in_scope] the resumed value's [T2] is made in that
   scope as well, and the comparison on it is a clause over [Y] too. *)
and op_entry_template ~config (yv, ys) dom sort =
  match op_entry_shape sort with
  | None -> assert false
  | Some (xsorts, sy, ss, sr, s2) ->
      let xs = List.map xsorts ~f:(fun s -> (mk_fresh_tvar_with "x", s)) in
      let doms =
        List.folding_map xs ~init:dom ~f:(fun d (x, s) ->
            let d' = d @ [ (Term.mk_var x s, s) ] in
            (d', d))
      in
      let dom_x = dom @ List.map xs ~f:(fun (x, s) -> (Term.mk_var x s, s)) in
      let y = mk_fresh_tvar_with "y" and k = mk_fresh_tvar_with "k" in
      let t_y =
        if config.op_poly_resumed_value_in_scope then
          with_op_poly_scope [ (yv, ys) ] (fun () ->
              val_of_sort ~config dom_x sy)
        else val_of_sort ~config dom_x sy
      in
      let c1 =
        pure_comp_of_val ~config
        @@ op_answer_scheme ~config ~bound_dom:dom (yv, ys)
             (List.map xs ~f:(fun (x, s) -> Term.mk_var x s) @ [ Term.mk_var y sy ])
             ss sr
      in
      let t_k = mk_rarrow y t_y c1 (mk_fresh_trivial_pred ()) in
      let sk = Sort.mk_arrow sy (sort_of_val c1.val_type) in
      let c2 =
        with_op_poly_scope [ (yv, ys) ] (fun () ->
            pure_comp_of_sort ~config (dom_x @ [ (Term.mk_var k sk, sk) ]) s2)
      in
      List.fold_right (List.zip_exn xs doms)
        ~init:(mk_rarrow k t_k c2 (mk_fresh_trivial_pred ()))
        ~f:(fun ((x, s), d) acc ->
          mk_rarrow x (val_of_sort ~config d s) (pure_comp_of_val ~config acc)
            (mk_fresh_trivial_pred ()))

(* the continuation's answer type of a polymorphic entry,
   [(s1:{true}) -> .. -> {r | Y(lead, s1 .. sm, r)}], for [lead] the
   operation's arguments and the resumed value: the scheme's [C1].  Its
   argument refinements are [true]: an instance's answer function must accept
   every argument, which a handler threading a state through it does *)
and op_answer_scheme ~config ?bound_dom (yv, ys) lead ss sr =
  (* a value type of sort [s] refined by [pred] at the top and by [true]
     everywhere below: a datatype or a tuple carries its parameters' types,
     which [sort_of_val] reads back (a bare [mk_rbase] of [int list] has
     none, and reading its sort fails) *)
  let rec triv s = top s (mk_fresh_trivial_pred ())
  and top s pred =
    match s with
    | T_dt.SDT dt -> mk_rdt (List.map (Datatype.params_of dt) ~f:triv) dt pred
    | T_dt.SUS (_, params) -> mk_rcompound (List.map params ~f:triv) s pred
    | T_tuple.STuple sorts -> mk_rtuple (List.map sorts ~f:triv) pred
    | _ -> mk_rbase s pred
  in
  let rec go acc = function
    | [] ->
        let r = mk_fresh_tvar_with "r" in
        let args = lead @ List.rev acc in
        let y_atom =
          Formula.mk_atom @@ Atom.of_bool_term
          @@ T_array.mk_select_app (Term.mk_var yv ys)
               (args @ [ Term.mk_var r sr ])
        in
        top sr
          ( r,
            match bound_dom with
            | Some dom when config.op_poly_bound_by_entry ->
                (* the bound [M] of [op_poly_bound_by_entry]: a template over
                   [dom] (what is bound where the handled computation's
                   signature is formed), the operation's arguments, the
                   resumed value and the answer's own arguments; made
                   outside [yv]'s scope, so it never depends on [yv] *)
                Formula.mk_and y_atom
                @@ mk_refpred ~config (mk_fresh_pvar ())
                     (dom @ List.map args ~f:(fun t -> (t, Term.sort_of t)))
                     r sr
            | _ -> y_atom )
    | s :: ss' ->
        let x = mk_fresh_tvar_with "s" in
        mk_rarrow x (triv s)
          (pure_comp_of_val ~config @@ go (Term.mk_var x s :: acc) ss')
          (mk_fresh_trivial_pred ())
  in
  go [] ss

and to_cont ~config ~svmap dom ~temp ~sort = function
  | Sort.Pure -> Pure
  | Sort.Eff (c1, c2) ->
      let x = mk_fresh_tvar_with "x" in
      let c1 =
        let dom' =
          match sort with
          | None -> dom
          | Some sort -> dom @ [ (Term.mk_var x sort, sort) ]
        in
        let refine = (*ToDo*) true in
        let opsig = `Sort c1.op_sig in
        comp_of_sort ~config ~refine ~svmap ~temp ~opsig ~cont:c1.cont_eff dom'
          c1.val_type
      in
      let c2 =
        let refine = (*ToDo*) true in
        let opsig = `Sort c2.op_sig in
        comp_of_sort ~config ~refine ~svmap ~temp ~opsig ~cont:c2.cont_eff dom
          c2.val_type
      in
      Eff (x, c1, c2)
  | Sort.EVar ev -> EVar ev
  | cont ->
      failwith
      @@ sprintf "[comp_of_val] %s not supported" (Term.str_of_cont cont)

and pure_comp_of_val ~config =
  comp_of_val ~config ~svmap:Map.Poly.empty ~temp:false
    ~opsig:(`Refined (ALMap.empty, None))
    ~cont:Sort.Pure []

and comp_of_sort ~config ?(refine = true) ?(svmap = Map.Poly.empty) ~temp ~opsig
    ~cont ?(name = None) dom sort =
  comp_of_val ~config ~svmap ~temp ~opsig ~cont dom
  @@ val_of_sort ~config ~refine ~svmap ~name dom sort

and pure_comp_of_sort ~config ?(refine = true) ?(svmap = Map.Poly.empty)
    ?(name = None) dom sort =
  pure_comp_of_val ~config @@ val_of_sort ~config ~refine ~svmap ~name dom sort

(* The type [t] of an external of unknown meaning (its trivially refined
   type, [simple_val_of_sort]) read as storing nothing in the references
   passed to it: each argument of the curried spine of the shape
   [{_:b | _} ref], [b] of base sort, gets the content type [{v:b | P v}]
   for a fresh predicate variable [P], and the whole type is quantified over
   those variables, [forall P1 ... Pn. t'] (inside the type quantifier when
   [t] has one).  A use instantiates each [Pi] afresh, and since a
   reference type is invariant in its content, the instance is the content
   invariant of the reference passed, which the call therefore leaves as it
   was.  The instance reads only the content (no variable of the use's
   scope): a reference whose invariant relates its content to other
   variables still passes when the relation is implied by the content
   alone, and otherwise the problem asks for a predicate that does not
   exist, an unknown answer, never a wrong one.
   Requires: the caller has checked that no reference occurs in [t] other
   than as such a direct argument (a reference elsewhere could reach the
   same location under a second name).  Returns [t] unchanged when it has no
   such argument. *)
let no_effect_reference_arguments ~config t =
  let is_base s =
    Term.is_int_sort s || Term.is_bool_sort s || Term.is_real_sort s
    || Datatype.is_unit_sort s
  in
  let penv = ref Map.Poly.empty in
  let rec spine = function
    | RArrow (x, t, c, pred) ->
        let t =
          match t with
          | RRef (RGeneral ([], b, (v, _)), p) when is_base b ->
              let pv = mk_fresh_pvar () in
              penv := Map.Poly.set !penv ~key:pv ~data:[ b ];
              RRef (RGeneral ([], b, (v, mk_refpred ~config pv [] v b)), p)
          | t -> t
        in
        RArrow (x, t, { c with val_type = spine c.val_type }, pred)
    | t -> t
  in
  let quantify t' =
    if Map.Poly.is_empty !penv then None
    else
      Some
        (mk_pred_poly ~config !penv Set.Poly.empty
           (pure_comp_of_val ~config t'))
  in
  match t with
  | RPoly (svs, c) -> (
      let t' = spine c.val_type in
      match quantify t' with
      | None -> t
      | Some q -> RPoly (svs, { c with val_type = q }))
  | t -> ( match quantify (spine t) with None -> t | Some q -> q)

(* [t] (an answer type of the shape [op_answer_scheme] makes) with its final
   result refinement [true] and its argument refinements kept *)
let rec answer_result_true = function
  | RArrow (x, t, c, p) ->
      RArrow (x, t, { c with val_type = answer_result_true c.val_type }, p)
  | RGeneral (ps, s, (r, _)) -> RGeneral (ps, s, (r, Formula.mk_true ()))
  | t -> t

(* [t] (an answer type of the shape [op_answer_scheme] makes) with every
   conjunct of its final result refinement that mentions the universal [yv]
   dropped and the others (the bound of [op_poly_bound_by_entry]) kept, its
   argument refinements kept: at a [perform] that instantiates [yv] at its own
   continuation's answer [K], the comparison [K <= K /\ M] reduces to
   [K <= M]; without a bound the result refinement becomes [true], as
   [answer_result_true] makes it *)
let rec answer_result_without yv = function
  | RArrow (x, t, c, p) ->
      RArrow (x, t, { c with val_type = answer_result_without yv c.val_type }, p)
  | RGeneral (ps, s, (r, phi)) ->
      RGeneral
        ( ps,
          s,
          ( r,
            Formula.and_of
            @@ List.filter (Formula.conjuncts_list_of phi) ~f:(fun c ->
                   not (Set.mem (Formula.tvs_of c) yv)) ) )
  | t -> t

(* the binders of an answer type's arguments and its final result refinement *)
let rec answer_binders_result = function
  | RArrow (x, _, c, _) ->
      let xs, rp = answer_binders_result c.val_type in
      (x :: xs, rp)
  | RGeneral (_, _, rp) -> ([], rp)
  | _ -> failwith "[answer_binders_result]"

let rec of_args_ret ~config ?(temp = false)
    ?(opsig = `Refined (ALMap.empty, None)) ?(cont = None) dom xs args ret =
  match (xs, args) with
  | [], [] ->
      assert (Stdlib.(cont = None || cont = Some []));
      ([], dom, ret)
  | x :: xs', arg :: args' ->
      let dom' =
        let sort = sort_of_val arg in
        dom @ [ (Term.mk_var x sort, sort) ]
      in
      let cont'', cont' =
        match cont with
        | None -> (Sort.Pure, None)
        | Some (eff :: effs') -> (eff, Some effs')
        | _ -> failwith "of_args_ret"
      in
      let cs, dom'', ret' =
        of_args_ret ~config ~temp ~opsig ~cont:cont' dom' xs' args' ret
      in
      let c = comp_of_val ~config ~temp ~opsig ~cont:cont'' dom ret' in
      (c :: cs, dom'', mk_rarrow x arg c @@ mk_fresh_trivial_pred ())
  | _ -> assert false

let rec of_args_ret_comp ~config dom xs args ret =
  match (xs, args) with
  | [], [] -> ret
  | x :: xs', arg :: args' ->
      let dom' =
        let sort = sort_of_val arg in
        dom @ [ (Term.mk_var x sort, sort) ]
      in
      let c = of_args_ret_comp ~config dom' xs' args' ret in
      pure_comp_of_val ~config @@ mk_rarrow x arg c @@ mk_fresh_trivial_pred ()
  | _ -> assert false

let rec val_of_term ~config ?(top = true) term = function
  | RGeneral (params, sort, (v, phi)) ->
      mk_rcompound params (*ToDo*) sort
        ( v,
          Formula.and_of
            [
              Formula.eq (Term.mk_var v sort) term;
              (if top then Formula.mk_true () else phi);
            ] )
  | RTuple (elems, (v, phi)) ->
      let sorts = List.map elems ~f:sort_of_val in
      let elems =
        List.mapi elems
          ~f:(T_tuple.mk_tuple_sel sorts term >> val_of_term ~config ~top:false)
      in
      mk_rtuple elems
        ( v,
          Formula.and_of
            [
              Formula.eq (Term.mk_var v @@ T_tuple.STuple sorts) term;
              (if top then Formula.mk_true () else phi);
            ] )
  | RRef (elem, pred) -> mk_rref elem pred
  | RArrow (x, t, c, pred) -> mk_rarrow x t c pred
  | RForall (_penv, _constrs, _c) ->
      failwith "predicate polymorphism not supported"
  | RPoly (_svs, _c) -> failwith "type polymorphism not supported"

let comp_of_term ~config t ty =
  pure_comp_of_val ~config @@ val_of_term ~config t ty

let mk_val ~config ?(svmap = Map.Poly.empty) sort =
  let params =
    List.map ~f:(simple_val_of_sort ~config ~svmap)
    @@
    match sort with
    | T_dt.SDT dt -> Datatype.params_of dt
    | T_dt.SUS (_name, params) -> params
    | _ -> []
  in
  mk_rcompound params sort

(** Transformation *)

let compose_temp_eff es =
  let fin, infs =
    List.fold_left
      ~init:(T_trace.mk_eps (), [])
      es
      ~f:(fun (s, acc) ((x, _), (y, _)) ->
        ( T_trace.mk_concat ~fin:true s
          @@ Term.mk_var x @@ T_trace.STrace true,
          (T_trace.mk_concat ~fin:false s
          @@ Term.mk_var y @@ T_trace.STrace false)
          :: acc ))
  in
  let x = mk_fresh_tvar_with "fin" in
  let y = mk_fresh_tvar_with "inf" in
  let xs =
    List.map es ~f:(fun ((x, _), _) ->
        (x (*assume distinct*), T_trace.STrace true))
  in
  let ys =
    List.map es ~f:(fun (_, (y, _)) ->
        (y (*assume distinct*), T_trace.STrace false))
  in
  let fin_senvs, fin_phis =
    List.unzip
    @@ List.map es ~f:(fst >> snd >> Formula.aconv_tvar >> Formula.split_exists)
  in
  let inf_senvs, inf_phis =
    List.unzip
    @@ List.map es ~f:(snd >> snd >> Formula.aconv_tvar >> Formula.split_exists)
  in
  ( ( x,
      Formula.exists (List.concat (xs :: fin_senvs))
      @@ Formula.and_of
      @@ Formula.eq (Term.mk_var x @@ T_trace.STrace true) fin
         :: fin_phis ),
    ( y,
      (* The infinite traces of e1; ...; en are those of some ei preceded by
         finite traces of e1, ..., e(i-1): the disjunct for ei requires the
         finite effects of its predecessors only (Nanjo et al., LICS 2018,
         the concatenation of effects, whose infinite part is
         [Phi1nu(x) \/ exists y z. x = y.z /\ Phi1mu(y) /\ Phi2nu(z)]).
         Requiring every component's finite effect, as this did, made a
         computation followed by one that never terminates (finite effect
         [false]) have no infinite traces at all, so a liveness violation
         such as an infinite loop of events was proved absent. *)
      Formula.exists (List.concat @@ (xs :: ys :: fin_senvs) @ inf_senvs)
      @@ Formula.or_of
      @@ List.mapi (List.zip_exn (List.rev infs) inf_phis)
           ~f:(fun i (inf, inf_phi) ->
             Formula.and_of
             @@ Formula.eq (Term.mk_var y @@ T_trace.STrace false) inf
                :: inf_phi :: List.take fin_phis i) ) )

let rec compose_temp_cont es = function
  | Pure -> Pure
  | Eff (x, c1, c2) -> Eff (x, c1, compose_temp_comp es c2)
  | EVar _ -> assert false

and compose_temp_comp es c =
  {
    c with
    temp_eff = compose_temp_eff (es @ [ c.temp_eff ]);
    cont_eff = compose_temp_cont es c.cont_eff;
  }

let rec compose_cont_temp s es =
  match s with
  | Pure -> Pure
  | Eff (x, c1, c2) -> Eff (x, c1, compose_comp_temp c2 es)
  | EVar _ -> assert false

and compose_comp_temp c es =
  {
    c with
    temp_eff = compose_temp_eff (c.temp_eff :: es);
    cont_eff = compose_cont_temp c.cont_eff es;
  }

let rec set_sort_temp ~print subst ((x1, phi1), (x2, phi2)) =
  ( ( x1,
      let sub =
        Map.Poly.set subst ~key:x1
          ~data:(Term.mk_var x1 @@ T_trace.STrace true)
      in
      Typeinf.typeinf_formula ~print ~default:None @@ Formula.subst sub phi1 ),
    ( x2,
      let sub =
        Map.Poly.set subst ~key:x2
          ~data:(Term.mk_var x2 @@ T_trace.STrace false)
      in
      Typeinf.typeinf_formula ~print ~default:None @@ Formula.subst sub phi2 )
  )

and set_sort_cont ~print subst sort = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      Eff
        ( x,
          set_sort_comp ~print
            (Map.Poly.set subst ~key:x ~data:(Term.mk_var x sort))
            c1,
          set_sort_comp ~print subst c2 )
  | EVar ev -> EVar ev

and set_sort_opsig ~print subst (map, opt) =
  (ALMap.map map ~f:(set_sort_val ~print subst), opt)

and set_sort_comp ~print subst c =
  {
    op_sig = set_sort_opsig ~print subst c.op_sig;
    val_type = set_sort_val ~print subst c.val_type;
    temp_eff = set_sort_temp ~print subst c.temp_eff;
    cont_eff = set_sort_cont ~print subst (sort_of_val c.val_type) c.cont_eff;
  }

and set_sort_val ~print subst = function
  | RGeneral (params, sort, (x, phi)) ->
      let params = List.map params ~f:(set_sort_val ~print subst) in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None
        @@ Formula.subst
             (Map.Poly.set subst ~key:x ~data:(Term.mk_var x sort))
             phi
      in
      RGeneral (params, sort, (x, phi))
  | RTuple (elems, (x, phi)) as ty ->
      let sort = sort_of_val ty in
      let elems = List.map elems ~f:(set_sort_val ~print subst) in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None
        @@ Formula.subst
             (Map.Poly.set subst ~key:x ~data:(Term.mk_var x sort))
             phi
      in
      RTuple (elems, (x, phi))
  | RRef (elem, (x, phi)) as ty ->
      let sort = sort_of_val ty in
      let elem = set_sort_val ~print subst elem in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None
        @@ Formula.subst
             (Map.Poly.set subst ~key:x ~data:(Term.mk_var x sort))
             phi
      in
      RRef (elem, (x, phi))
  | RArrow (y, t, c, (x, phi)) as ty ->
      let sort = sort_of_val ty in
      let t = set_sort_val ~print subst t in
      let c =
        let subst =
          Map.Poly.set subst ~key:y ~data:(Term.mk_var y @@ sort_of_val t)
        in
        set_sort_comp ~print subst c
      in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None
        @@ Formula.subst
             (Map.Poly.set subst ~key:x ~data:(Term.mk_var x sort))
             phi
      in
      RArrow (y, t, c, (x, phi))
  | RForall (penv, phis, c) ->
      let phis =
        Set.Poly.map phis
          ~f:
            (Formula.subst subst >> Typeinf.typeinf_formula ~print ~default:None)
      in
      RForall (penv, phis, set_sort_comp ~print subst c)
  | RPoly (svs, c) -> RPoly (svs, set_sort_comp ~print subst c)

(** Substitution *)

let rec subst_temp sub ((x1, phi1), (x2, phi2)) =
  ( (x1, Formula.subst (Map.Poly.remove sub x1) phi1),
    (x2, Formula.subst (Map.Poly.remove sub x2) phi2) )

and subst_cont sub = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      Eff (x, subst_comp (Map.Poly.remove sub x) c1, subst_comp sub c2)
  | EVar ev -> EVar ev

and subst_opsig sub (map, opt) = (ALMap.map map ~f:(subst_val sub), opt)

and subst_comp sub c =
  {
    op_sig = subst_opsig sub c.op_sig;
    val_type = subst_val sub c.val_type;
    temp_eff = subst_temp sub c.temp_eff;
    cont_eff = subst_cont sub c.cont_eff;
  }

and subst_val sub = function
  | RGeneral (params, sort, (x, phi)) ->
      RGeneral
        ( List.map params ~f:(subst_val sub),
          sort,
          (x, Formula.subst (Map.Poly.remove sub x) phi) )
  | RTuple (elems, (x, phi)) ->
      RTuple
        ( List.map elems ~f:(subst_val sub),
          (x, Formula.subst (Map.Poly.remove sub x) phi) )
  | RRef (elem, (x, phi)) ->
      RRef (subst_val sub elem, (x, Formula.subst (Map.Poly.remove sub x) phi))
  | RArrow (y, t, c, (x, phi)) ->
      RArrow
        ( y,
          subst_val sub t,
          subst_comp (Map.Poly.remove sub y) c,
          (x, Formula.subst (Map.Poly.remove sub x) phi) )
  | RForall (penv, phis, c) ->
      RForall (penv, Set.Poly.map ~f:(Formula.subst sub) phis, subst_comp sub c)
  | RPoly (svs, c) -> RPoly (svs, subst_comp sub c)

let rec subst_preds_temp sub ((x1, phi1), (x2, phi2)) =
  ((x1, Formula.subst_preds sub phi1), (x2, Formula.subst_preds sub phi2))

and subst_preds_cont sub = function
  | Pure -> Pure
  | Eff (x, c1, c2) -> Eff (x, subst_preds_comp sub c1, subst_preds_comp sub c2)
  | EVar ev -> EVar ev

and subst_preds_opsig sub (map, opt) =
  (ALMap.map map ~f:(subst_preds_val sub), opt)

and subst_preds_comp sub c =
  {
    op_sig = subst_preds_opsig sub c.op_sig;
    val_type = subst_preds_val sub c.val_type;
    temp_eff = subst_preds_temp sub c.temp_eff;
    cont_eff = subst_preds_cont sub c.cont_eff;
  }

and subst_preds_val sub = function
  | RGeneral (params, sort, (x, phi)) ->
      let params = List.map params ~f:(subst_preds_val sub) in
      RGeneral (params, sort, (x, Formula.subst_preds sub phi))
  | RTuple (elems, (x, phi)) ->
      let elems = List.map elems ~f:(subst_preds_val sub) in
      RTuple (elems, (x, Formula.subst_preds sub phi))
  | RRef (elem, (x, phi)) ->
      RRef (subst_preds_val sub elem, (x, Formula.subst_preds sub phi))
  | RArrow (y, t, c, (x, phi)) ->
      let t = subst_preds_val sub t in
      let c = subst_preds_comp sub c in
      RArrow (y, t, c, (x, Formula.subst_preds sub phi))
  | RForall (penv, phis, c) ->
      let sub' = Map.remove_keys sub @@ Map.Poly.keys penv in
      let phis = Set.Poly.map ~f:(Formula.subst_preds sub) phis in
      RForall (penv, phis, subst_preds_comp sub' c)
  | RPoly (svs, c) -> RPoly (svs, subst_preds_comp sub c)

let rec subst_sorts_temp map ((x1, phi1), (x2, phi2)) =
  ((x1, Formula.subst_sorts map phi1), (x2, Formula.subst_sorts map phi2))

and subst_sorts_cont ~config map = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      Eff (x, subst_sorts_comp ~config map c1, subst_sorts_comp ~config map c2)
  | EVar ev -> EVar ev

and subst_sorts_opsig ~config sub (map, opt) =
  (ALMap.map map ~f:(subst_sorts_val ~config sub), opt)

and subst_sorts_comp ~config map c =
  {
    op_sig = subst_sorts_opsig ~config map c.op_sig;
    val_type = subst_sorts_val ~config map c.val_type;
    temp_eff = subst_sorts_temp map c.temp_eff;
    cont_eff = subst_sorts_cont ~config map c.cont_eff;
  }

and subst_sorts_val ~config sub = function
  | RGeneral ([], sort, pred) -> (
      let sort = Term.subst_sorts_sort sub sort in
      let pred = Formula.subst_sorts_pred sub pred in
      match sort with
      | T_dt.SDT dt ->
          let sorts = Datatype.params_of dt in
          let params =
            List.map sorts ~f:(simple_val_of_sort (*ToDo*) ~config)
          in
          mk_rdt params dt pred
      | T_tuple.STuple sorts ->
          let elems = List.map sorts ~f:(simple_val_of_sort (*ToDo*) ~config) in
          mk_rtuple elems pred
      | T_ref.SRef sort ->
          let elem = simple_val_of_sort (*ToDo*) ~config sort in
          mk_rref elem pred
      | Sort.SArrow (s, c) ->
          mk_rarrow (mk_fresh_tvar ())
            (simple_val_of_sort (*ToDo*) ~config s)
            (comp_of_val ~config ~opsig:(`Sort c.op_sig) ~cont:c.cont_eff []
            @@ simple_val_of_sort (*ToDo*) ~config c.val_type)
            pred
      | Sort.SPoly (_svs, _sort) ->
          failwith "instantiation with a type polymorphic type is not supported"
      | _ -> mk_rbase sort pred)
  | RGeneral (params, T_dt.SDT dt, pred) ->
      let params = List.map params ~f:(subst_sorts_val ~config sub) in
      let dt = Datatype.subst_sorts sub dt in
      let pred = Formula.subst_sorts_pred sub pred in
      mk_rdt params dt pred
  | RTuple (elems, pred) ->
      let elems = List.map elems ~f:(subst_sorts_val ~config sub) in
      let pred = Formula.subst_sorts_pred sub pred in
      mk_rtuple elems pred
  | RRef (elem, pred) ->
      let elem = subst_sorts_val ~config sub elem in
      let pred = Formula.subst_sorts_pred sub pred in
      mk_rref elem pred
  | RArrow (y, t, c, pred) ->
      let t = subst_sorts_val ~config sub t in
      let c = subst_sorts_comp ~config sub c in
      let pred = Formula.subst_sorts_pred sub pred in
      mk_rarrow y t c pred
  | RForall (penv, phis, c) ->
      let penv =
        Map.Poly.map ~f:(List.map ~f:(Term.subst_sorts_sort sub)) penv
      in
      let phis = Set.Poly.map ~f:(Formula.subst_sorts sub) phis in
      let c = subst_sorts_comp ~config sub c in
      mk_pred_poly ~config penv phis c
  | RPoly (svs, c) ->
      let sub = Map.remove_keys sub @@ Set.to_list svs in
      let c = subst_sorts_comp ~config sub c in
      mk_type_poly ~config svs c
  | _ -> failwith "subst_sorts_val"

let rename_var map from =
  match Map.Poly.find map from with Some v -> v | None -> from

let rec rename_temp map ((x1, phi1), (x2, phi2)) =
  ( (x1, Formula.rename (Map.Poly.remove map x1) phi1),
    (x2, Formula.rename (Map.Poly.remove map x2) phi2) )

and rename_cont ~config map = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      Eff
        ( x,
          rename_comp ~config (Map.Poly.remove map x) c1,
          rename_comp ~config map c2 )
  | EVar ev -> EVar ev

and rename_opsig ~config map (m, opt) =
  (ALMap.map m ~f:(rename_val ~config map), opt)

and rename_comp ~config map c =
  {
    op_sig = rename_opsig ~config map c.op_sig;
    val_type = rename_val ~config map c.val_type;
    temp_eff = rename_temp map c.temp_eff;
    cont_eff = rename_cont ~config map c.cont_eff;
  }

and rename_val ~config map = function
  | RGeneral (params, sort, (x, phi)) ->
      let params = List.map params ~f:(rename_val ~config map) in
      mk_rcompound params sort (x, Formula.rename (Map.Poly.remove map x) phi)
  | RTuple (elems, (x, phi)) ->
      let elems = List.map elems ~f:(rename_val ~config map) in
      mk_rtuple elems (x, Formula.rename (Map.Poly.remove map x) phi)
  | RRef (elem, (x, phi)) ->
      mk_rref
        (rename_val ~config map elem)
        (x, Formula.rename (Map.Poly.remove map x) phi)
  | RArrow (y, t, c, (x, phi)) ->
      mk_rarrow y (rename_val ~config map t)
        (rename_comp ~config (Map.Poly.remove map y) c)
        (x, Formula.rename (Map.Poly.remove map x) phi)
  | RForall (penv, phis, c) ->
      mk_pred_poly ~config penv (Set.Poly.map ~f:(Formula.rename map) phis)
      @@ rename_comp ~config map c
  | RPoly (svs, c) -> mk_type_poly ~config svs (rename_comp ~config map c)

let rec rename_pvars_temp map ((x1, phi1), (x2, phi2)) =
  ((x1, Formula.rename_pvars map phi1), (x2, Formula.rename_pvars map phi2))

and rename_pvars_cont map = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      Eff (x, rename_pvars_comp map c1, rename_pvars_comp map c2)
  | EVar ev -> EVar ev

and rename_pvars_opsig map (m, opt) =
  (ALMap.map m ~f:(rename_pvars_val map), opt)

and rename_pvars_comp map c =
  {
    op_sig = rename_pvars_opsig map c.op_sig;
    val_type = rename_pvars_val map c.val_type;
    temp_eff = rename_pvars_temp map c.temp_eff;
    cont_eff = rename_pvars_cont map c.cont_eff;
  }

and rename_pvars_val map = function
  | RGeneral (params, sort, (x, phi)) ->
      let params = List.map params ~f:(rename_pvars_val map) in
      RGeneral (params, sort, (x, Formula.rename_pvars map phi))
  | RTuple (elems, (x, phi)) ->
      let elems = List.map elems ~f:(rename_pvars_val map) in
      RTuple (elems, (x, Formula.rename_pvars map phi))
  | RRef (elem, (x, phi)) ->
      RRef (rename_pvars_val map elem, (x, Formula.rename_pvars map phi))
  | RArrow (y, t, c, (x, phi)) ->
      RArrow
        ( y,
          rename_pvars_val map t,
          rename_pvars_comp map c,
          (x, Formula.rename_pvars map phi) )
  | RForall (penv, phis, c) ->
      let map' = Map.remove_keys map (Map.Poly.keys penv) in
      RForall
        ( penv,
          Set.Poly.map ~f:(Formula.rename_pvars map') phis,
          rename_pvars_comp map' c )
  | RPoly (svs, c) -> RPoly (svs, rename_pvars_comp map c)

let rec aconv_temp map (pred1, pred2) =
  ( aconv_pred ~prefix:"x" map pred1 @@ T_trace.STrace true,
    aconv_pred ~prefix:"y" map pred2 @@ T_trace.STrace false )

and aconv_cont map sort = function
  | Pure -> Pure
  | Eff (x, c1, c2) ->
      let x' = mk_fresh_tvar_with "x" in
      Eff
        ( x',
          aconv_comp (Map.Poly.set map ~key:x ~data:(Term.mk_var x' sort)) c1,
          aconv_comp map c2 )
  | EVar ev -> EVar ev

and aconv_opsig map (m, opt) = (ALMap.map m ~f:(aconv_val map), opt)

and aconv_comp map c =
  {
    op_sig = aconv_opsig map c.op_sig;
    val_type = aconv_val map c.val_type;
    temp_eff = aconv_temp map c.temp_eff;
    cont_eff = aconv_cont map (sort_of_val c.val_type) c.cont_eff;
  }

and aconv_pred ?(prefix = "v") map (x, phi) sort =
  let v = mk_fresh_tvar_with prefix in
  (v, Formula.subst (Map.Poly.set map ~key:x ~data:(Term.mk_var v sort)) phi)

and aconv_val map = function
  | RGeneral (params, sort, pred) ->
      let params = List.map params ~f:(aconv_val map) in
      RGeneral (params, sort, aconv_pred map pred sort)
  | RTuple (elems, pred) as ty ->
      let elems = List.map elems ~f:(aconv_val map) in
      RTuple (elems, aconv_pred map pred @@ sort_of_val ty)
  | RRef (t, pred) as ty ->
      RRef (aconv_val map t, aconv_pred map pred @@ sort_of_val ty)
  | RArrow (x, t, c, pred) as ty ->
      let sort = sort_of_val ty in
      let x' = mk_fresh_tvar_with "x" in
      let map' =
        Map.Poly.set map ~key:x ~data:(Term.mk_var x' @@ sort_of_val t)
      in
      RArrow (x', aconv_val map t, aconv_comp map' c, aconv_pred map pred sort)
  | RForall (penv, phis, c) ->
      RForall (penv, Set.Poly.map ~f:(Formula.subst map) phis, aconv_comp map c)
  | RPoly (svs, c) -> RPoly (svs, aconv_comp map c)

let fresh_eff_pvars_temp ~print ((x1, phi1), (x2, phi2)) =
  if Formula.is_atom phi1 && Formula.is_atom phi2 then
    let atm1, _ = Formula.let_atom phi1 in
    let atm2, _ = Formula.let_atom phi2 in
    if Atom.is_pvar_app atm1 && Atom.is_pvar_app atm2 then (
      let pvar1, sorts1, ts1, info1 = Atom.let_pvar_app atm1 in
      let pvar2, sorts2, ts2, info2 = Atom.let_pvar_app atm2 in
      let pvar1' = mk_fresh_pvar () in
      print
      @@ lazy
           (sprintf
              "a new predicate variable %s represents the inductive predicate \
               %s"
              (Ident.name_of_pvar pvar1')
              (Ident.name_of_pvar pvar1));
      let pvar2' = mk_fresh_pvar () in
      print
      @@ lazy
           (sprintf
              "a new predicate variable %s represents the coinductive \
               predicate %s"
              (Ident.name_of_pvar pvar2')
              (Ident.name_of_pvar pvar2));
      let phi1' =
        Formula.mk_atom @@ Atom.mk_pvar_app pvar1' sorts1 ts1 ~info:info1
      in
      let phi2' =
        Formula.mk_atom @@ Atom.mk_pvar_app pvar2' sorts2 ts2 ~info:info2
      in
      ( ((x1, phi1'), (x2, phi2')),
        Map.Poly.of_alist_exn [ (pvar1, `LFP pvar1'); (pvar2, `GFP pvar2') ] ))
    else (((x1, phi1), (x2, phi2)), Map.Poly.empty (*ToDo*))
  else (((x1, phi1), (x2, phi2)), Map.Poly.empty (*ToDo*))

let rec fresh_eff_pvars_val_cont ~print = function
  | Pure -> (Pure, Map.Poly.empty)
  | Eff (x, c1, c2) ->
      let c2', map2 = fresh_eff_pvars_comp ~print c2 in
      (Eff (x, c1, c2'), map2)
  | EVar ev -> (EVar ev, Map.Poly.empty)

and fresh_eff_pvars_comp ~print c =
  let temp_eff, map1 = fresh_eff_pvars_temp ~print c.temp_eff in
  let cont_eff, map2 = fresh_eff_pvars_val_cont ~print c.cont_eff in
  ({ c with temp_eff; cont_eff }, Map.force_merge_list [ map1; map2 ])

and fresh_eff_pvars_val ~print = function
  | RArrow (y, t, c, pred) ->
      let c, map = fresh_eff_pvars_comp ~print c in
      (RArrow (y, t, c, pred), map)
  | t -> (t, Map.Poly.empty)

let rec tsub_of_cont ~config sub = function
  | Pure, Sort.Pure -> sub
  | Eff (_, c1, c2), Sort.Eff (c1', c2') ->
      tsub_of_comp ~config (tsub_of_comp ~config sub (c1, c1')) (c2, c2')
  | EVar ev1, Sort.EVar ev2 when Ident.evar_equal ev1 ev2 -> sub
  | s, cont ->
      failwith
      @@ sprintf "[tsub_of_cont] %s and %s" (str_of_cont ~config s)
           (Term.str_of_cont cont)

and tsub_of_opsig ~config sub = function
  | (opsig, _ (*ToDo*)), Sort.OpSig (opmap, _ (*ToDo*)) ->
      let lefts, boths, _rights = ALMap.split_lbr opsig opmap in
      if List.is_empty lefts (* && List.is_empty rights *) then
        List.fold boths ~init:sub ~f:(fun sub -> snd >> tsub_of_val ~config sub)
      else
        (* an exception raised and not handled is an operation of the
           inferred type, so a type that omits it ends here: say which *)
        failwith
        @@ sprintf
             "[tsub_of_opsig] the operations (raised exceptions included) %s \
              are not in the operation signature %s"
             (String.concat_map_list ~sep:", " lefts ~f:fst)
             (Term.str_of_opsig (Sort.OpSig (opmap, None)))
  | opsig, s ->
      failwith
      @@ sprintf "[tsub_of_opsig] the operation signatures %s and %s"
           (str_of_opsig ~config opsig)
           (Term.str_of_opsig s)

and tsub_of_comp ~config sub (c, c') =
  let sub' = tsub_of_val ~config sub (c.val_type, c'.val_type) in
  let sub'' = tsub_of_opsig ~config sub' (c.op_sig, c'.op_sig) in
  tsub_of_cont ~config sub'' (c.cont_eff, c'.cont_eff)
(* ToDo: c.temp_eff *)

and tsub_of_val ~config sub = function
  | RGeneral ([], sort, _), sort' ->
      let omap, smap, emap = Term.pat_match_sort sort sort' in
      assert (Map.Poly.is_empty emap && Map.Poly.is_empty omap);
      Map.force_merge sub smap ~catch_dup:(fun (svar, s1, s2) ->
          failwith
          @@ sprintf "duplicate definition of %s as %s and %s"
               (Ident.name_of_svar svar) (Term.str_of_sort s1)
               (Term.str_of_sort s2))
  | RGeneral (params, T_dt.SDT dt, _), sort'
    when are_field_params params dt
         &&
         match sort' with
         | T_dt.SDT dt' -> String.(Datatype.name_of dt = Datatype.name_of dt')
         | T_dt.SUS (name, []) -> String.(Datatype.name_of dt = name)
         | _ -> false ->
      (* field parameters have the fields' sorts, which mention no sort
         variable of the instance *)
      sub
  | RGeneral (params, T_dt.SDT dt, _), T_dt.SDT dt'
    when String.(Datatype.name_of dt = Datatype.name_of dt') -> (
      let sorts = Datatype.params_of dt' in
      try
        List.fold2_exn params sorts ~init:sub ~f:(tsub_of_val ~config >> Tuple2.curry)
      with exn_ when not (Common.Timer.is_async exn_) ->
        failwith
        @@ sprintf "[tsub_of_val] (%s) and (%s)"
             (String.concat_map_list ~sep:"," ~f:(str_of_val ~config) params)
             (String.concat_map_list ~sep:"," ~f:Term.str_of_sort sorts))
  | RGeneral (params, T_dt.SUS (name, _), _), T_dt.SDT dt'
    when String.(name = Datatype.name_of dt') -> (
      let sorts = Datatype.params_of dt' in
      try
        List.fold2_exn params sorts ~init:sub ~f:(tsub_of_val ~config >> Tuple2.curry)
      with exn_ when not (Common.Timer.is_async exn_) ->
        failwith
        @@ sprintf "[tsub_of_val] (%s) and (%s)"
             (String.concat_map_list ~sep:"," ~f:(str_of_val ~config) params)
             (String.concat_map_list ~sep:"," ~f:Term.str_of_sort sorts))
  | RGeneral (params, (T_dt.SDT _ | T_dt.SUS _ as s), _), T_dt.SUS (name', sorts)
    when String.(
           (match s with
           | T_dt.SDT dt -> Datatype.name_of dt
           | T_dt.SUS (name, _) -> name
           | _ -> "")
           = name')
         && List.length params = List.length sorts ->
      (* a field's sort names its own parameterised datatype by [SUS] (a
         recursive reference under an arrow or in a tuple): the parameters
         match the [SUS] sort's arguments *)
      List.fold2_exn params sorts ~init:sub
        ~f:(tsub_of_val ~config >> Tuple2.curry)
  | RTuple (elems, _), T_tuple.STuple sorts ->
      List.fold2_exn elems sorts ~init:sub ~f:(tsub_of_val ~config >> Tuple2.curry)
  | RRef (elem, _), T_ref.SRef sort -> tsub_of_val ~config sub (elem, sort)
  | RArrow ((*assume fresh*) _, t, c, _), Sort.SArrow (sort1, c') ->
      tsub_of_comp ~config (tsub_of_val ~config sub (t, sort1)) (c, c')
  | RForall (_penv, _phis, c), sort' ->
      tsub_of_comp ~config sub (c, Sort.mk_fresh_pure_triple_from_sort sort')
  | RPoly (svs1, c), Sort.SPoly (svs2, sort)
  (*ToDo: remove this*)
    when not @@ Set.are_disjoint svs1 svs2 ->
      tsub_of_val ~config sub
        ( mk_type_poly ~config (Set.diff svs1 svs2) c,
          Sort.mk_poly (Set.diff svs2 svs1) sort )
  | RPoly (svs, c), sort' ->
      assert (Set.are_disjoint svs @@ Map.key_set sub);
      let sub' =
        tsub_of_comp ~config sub (c, Sort.mk_fresh_pure_triple_from_sort sort')
      in
      Map.remove_keys sub' @@ Set.to_list svs
  | ty, sort ->
      failwith
      @@ sprintf "cannot instantiate %s with %s" (str_of_val ty ~config)
           (Term.str_of_sort sort)

let update_svmap_with_sub ~config dom svmap sub =
  Map.force_merge svmap
  @@ Map.Poly.filter_mapi sub ~f:(fun ~key ~data ->
         if Map.Poly.mem svmap key then None (*ToDo: should fail?*)
         else
           let refine =
             true (*not config.gen_ref_pred_for_type_vars(*ToDo*)*)
           in
           let svmap = (*ToDo*) Map.Poly.empty in
           Option.some @@ val_of_sort ~config ~refine ~svmap dom data)

(* [instantiate_fixpoint_preds pmap] is called by the instantiation of a
   predicate-polymorphic scheme with the renaming [pmap] of the scheme's bound
   predicates to their fresh copies, and returns the renaming of every least or
   greatest fixpoint predicate whose definition mentions one of them, each to a
   fresh copy defined like the original with [pmap] applied.  A temporal effect
   of a recursive function is such a fixpoint predicate, defined in terms of
   the refinement predicates of the function's environment, so the definition
   is parametric in exactly the predicates the scheme abstracts: an instance
   of the scheme must use an instance of the definition.  Without it the
   instance type kept naming the original definition, whose body names the
   scheme's bound predicates, which no clause of the instance constrains.
   Contract: the result's keys are fixpoint predicates, its values fresh names,
   and it is empty whenever no fixpoint predicate exists (every non-temporal
   problem), so that path is unchanged.  The constraint generator owns the
   fixpoint definitions and installs the function; the default copies
   nothing. *)
let instantiate_fixpoint_preds :
    ((Ident.pvar, Ident.pvar) Map.Poly.t -> (Ident.pvar, Ident.pvar) Map.Poly.t)
    ref =
  ref (fun _ -> Map.Poly.empty)

(* While [Some r], every instantiation of a predicate-polymorphic scheme
   appends to [r] its renaming of the scheme's bound predicates to their fresh
   copies (fixpoint copies excluded).  A caller that must know which copy a
   use made -- RCaml's labelled calls, which a lemma names -- sets it around
   one instantiation and reads it back; [None] (the default) records nothing.
   Setters nest: the constraint generator also sets it around a recursive
   definition's whole body (to learn which copies its recursive calls made),
   so a setter restores the value it found, never [None], and a setter that
   diverted the renamings to its own list hands them on to the one it found.
   Contract: the recorded pairs are exactly the [pmap]s of the [RForall]
   instantiations performed while it is set, in the order they complete. *)
let recorded_renamings : (Ident.pvar * Ident.pvar) list ref option ref =
  ref None

(* Shared instantiation, for a constraint generation that identifies the
   copies of a predicate-polymorphic scheme.  While [None] (the default) every
   instantiation of a scheme [forall P1..Pn. C => T] renames each [Pi] to a
   fresh copy, as bounded predicate polymorphism asks.  While [Some tbl], the
   first instantiation of [Pi] at the argument sorts [ss] makes a fresh copy
   [Pi@k] as usual and records it in [tbl] under [(Pi, ss)], and every later
   instantiation of [Pi] at [ss] reuses that copy, so all uses of one
   abstracted predicate at one sort share a single instance predicate.

   Contract and why it is sound: an instance of [forall P. C => T] may choose
   any predicates for [P] as long as it also emits [C] over them, and
   choosing the same predicate [Q] at several uses emits the same [C[Q/P]]
   each time, so the constraints generated this way are those of the copying
   generation with every copy renamed to the shared one; a solution [s] of
   them gives a solution of the copying system that interprets each copy as
   [s] interprets its shared instance (the renaming lemma: satisfaction of a
   formula under [s] after renaming predicate symbols by [r] is satisfaction
   under [s o r]).  Kinds are copied from the scheme's predicate, so a shared
   instance has the kind of every copy it stands for.  The converse fails: a
   shared instance must hold of the union of all its uses' contexts, so an
   unsatisfiable shared system says nothing about the copying one.  The
   sorts are part of the key because a type-polymorphic scheme instantiated
   at two types must not give one predicate two signatures.  A shared copy
   occurs in the constraint sets of several definitions, so a caller that
   eliminates predicates within one definition's set must keep the shared
   copies ([shared_instance_copies]): eliminating a predicate locally is
   sound only where no other set mentions it, which fresh copies guarantee
   and shared ones do not. *)
let shared_instances :
    (string, (Sort.t list * Ident.pvar) list) Hashtbl.t option ref =
  ref None

(* How many instantiations, since [shared_instances] was last set, reused a
   copy an earlier instantiation had made.  Zero means that no two uses of
   an abstracted predicate at one sort met, so the shared generation made
   one fresh copy per use exactly as the copying generation does: the two
   constraint systems are the same up to the names of the copies (and the
   shared generation keeps its copies from local elimination, which
   changes no solution), so the shared one is satisfiable exactly when the
   copying one is and answers nothing that the copying run cannot. *)
let shared_instance_reuses = ref 0

(* the shared copies made so far (empty when sharing is off) *)
let shared_instance_copies () =
  match !shared_instances with
  | None -> Set.Poly.empty
  | Some tbl ->
      Hashtbl.fold tbl ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
          List.fold data ~init:acc ~f:(fun acc (_, pv) -> Set.add acc pv))

(* The scheme predicates whose instances read the use's scope.  An instance
   of [forall P. C => T] may interpret [P] by any formula over the variables
   in scope at the use, so a copy of [P] may take those variables as leading
   arguments: [P] becomes [P@k(d1..dm, -)] for the use's dependency arguments
   [d1..dm] (the [dom] of [instantiate_val]), in the type and in the copied
   constraints alike.  Every clause is universally closed, so the copied
   constraints are then required for every value of the [di]: the instance
   is checked pointwise in the use's scope, which is what a hand-written
   first-order ghost parameter carrying the context achieves.  Sound because
   it is ordinary instantiation by a formula whose free variables are in
   scope, and the copied constraints are the scheme's bound at that formula.
   The constraint generator puts here the predicates of the definitions it
   checks once over universal predicates ([Universal_interface],
   [Full_universal]): for them
   an instance that cannot see the client's variables is the reason a
   program needs a ghost parameter at all.  Empty otherwise (the default),
   and then every instantiation is the plain renaming. *)
(* Per input file: the constraint generator resets it at the start of each
   file, with its own per-file record of universals, and constraint
   generation runs before any solver domain exists. *)
let scoped_instance_pvars : Ident.pvar Set.Poly.t ref = (* global-ok: per file *)
  ref Set.Poly.empty

(* The suffix naming a predicate's instance at the sorts [sorts] of its
   arguments, [P] becoming [P[key]]: the sorts printed and joined by
   commas, spaces as underscores.  The constraint generator names every
   per-sort-instance copy of a sort-polymorphic definition checked once
   ([P'], universals, shared refinements) this way, and two copies are the
   same predicate exactly when their keys agree, so the key must tell
   distinct sort lists of one arity apart: it relies on the printed form of
   a sort being injective, with balanced parentheses so that a comma inside
   one sort is not read as a separator. *)
let sort_instance_key sorts =
  String.map ~f:(function ' ' -> '_' | c -> c)
  @@ String.concat_map_list ~sep:"," sorts ~f:Term.str_of_sort

(* The shared refinements of the sort-polymorphic definitions checked once
   per ground sort instance whose argument sorts mention a sort variable,
   with those generic sorts.  A shared refinement is one predicate for
   every use of a monomorphic definition, and one predicate cannot be at
   two sorts; a use's constraints, which read it outside any interface
   clause, are type-checked when the client is eliminated, before the
   instances are emitted.  So an instantiation of the definition's
   sort-polymorphic type renames each to its instance's copy [S[key]],
   [key] its argument sorts there (the [RPoly] case of [instantiate_val]),
   and records the copy in [sort_instance_copies] (copy -> origin and its
   sorts there), from which the generator finds the instances and adds the
   definition's constraints at each, renaming [S] the same way: one shared
   refinement per instance, shared by the uses at that instance.  Sound
   because each instance's problem is then the monomorphic encoding of the
   definition copied at that sort instance, whose uses are the uses at that
   instance, and distinct instances share no shared refinement.  Per input
   file, reset by the constraint generator with [scoped_instance_pvars];
   empty unless the generator checks once a sort-polymorphic definition
   with such a refinement. *)
let sort_instance_pvars : (Ident.pvar, Sort.t list) Map.Poly.t ref = (* global-ok: per file *)
  ref Map.Poly.empty

let sort_instance_copies :
    (Ident.pvar, Ident.pvar * Sort.t list) Map.Poly.t ref = (* global-ok: per file *)
  ref Map.Poly.empty

(* The copies instantiations made of each predicate in
   [scoped_instance_pvars], copies of copies included (a use inside a
   definition that is itself instantiated per use is copied with it): the
   origin of each copy made so far, and the copies that were copied again.
   A use usually copies twice (its client's own scheme is instantiated in
   turn), so the copies of one origin that were not copied again are what
   the uses left.  Only read for reporting (the constraint generator prints
   them under [verbose]).  Reset with [scoped_instance_pvars]. *)
let scoped_copy_origin : (string, string) Hashtbl.t =
  (* global-ok: per file, like [scoped_instance_pvars] *)
  Hashtbl.create (module String)

let scoped_copy_parents : string Hash_set.t =
  (* global-ok: per file, like [scoped_instance_pvars] *)
  Hash_set.create (module String)

let record_scoped_copy key pv =
  let name = Ident.name_of_pvar key in
  let origin =
    if Set.mem !scoped_instance_pvars key then Some name
    else Hashtbl.find scoped_copy_origin name
  in
  Option.iter origin ~f:(fun o ->
      Hash_set.add scoped_copy_parents name;
      Hashtbl.set scoped_copy_origin ~key:(Ident.name_of_pvar pv) ~data:o)

(* for each origin with a copy, the number of its copies that were not
   copied again, and the number of its copies among [present] *)
let scoped_copy_counts present =
  Hashtbl.fold scoped_copy_origin ~init:Map.Poly.empty
    ~f:(fun ~key:copy ~data:o acc ->
      let leaf = if Hash_set.mem scoped_copy_parents copy then 0 else 1 in
      let here = if Set.mem present copy then 1 else 0 in
      Map.Poly.update acc o ~f:(function
        | None -> (leaf, here)
        | Some (l, h) -> (l + leaf, h + here)))

(* the copy of the scheme predicate [key] at the argument sorts [sorts] that
   an instantiation uses: fresh, or the shared one (see [shared_instances]) *)
let instance_copy_aux key sorts =
  let fresh () =
    Ident.mk_fresh_pvar ()
      ~prefix:(Some (Ident.name_of_pvar key ^ "@"))
  in
  match !shared_instances with
  | None -> fresh ()
  | Some tbl -> (
      let name = Ident.name_of_pvar key in
      let known = Option.value ~default:[] (Hashtbl.find tbl name) in
      match
        List.find known ~f:(fun (sorts', _) -> Stdlib.(sorts' = sorts))
      with
      | Some (_, pv) ->
          incr shared_instance_reuses;
          pv
      | None ->
          let pv = fresh () in
          Hashtbl.set tbl ~key:name ~data:((sorts, pv) :: known);
          pv)

let instance_copy key sorts =
  let pv = instance_copy_aux key sorts in
  record_scoped_copy key pv;
  (* a copy of a predicate that depends on an operation's universal reads
     it as the original does *)
  Option.iter (Hashtbl.find op_poly_deps key) ~f:(fun d ->
      Hashtbl.set op_poly_deps ~key:pv ~data:d);
  pv

let rec instantiate_cont ~print ~config dom kind_map (sub, svmap) sort =
  function
  | Pure, Sort.Pure -> (Pure, Set.Poly.empty, kind_map)
  | Eff (x, c1, c2), Sort.Eff (c1', c2') ->
      let dom' = dom @ [ (Term.mk_var x sort, sort) ] in
      let c1, cs1, kind_map =
        instantiate_comp ~print ~config dom' kind_map (sub, svmap) (c1, c1')
      in
      let c2, cs2, kind_map =
        instantiate_comp ~print ~config dom kind_map (sub, svmap) (c2, c2')
      in
      (Eff (x, c1, c2), Set.union cs1 cs2, kind_map)
  | Eff (x, c1, c2), Sort.Pure ->
      (* ToDo: check constraints on c1 and c2 *)
      (Eff (x, c1, c2), Set.Poly.empty, kind_map)
  | s, cont ->
      failwith
      @@ sprintf "[instantiate_cont] %s and %s" (str_of_cont ~config s)
           (Term.str_of_cont cont)

(* Instantiates the refined operation signature [map] at the target sort's
   signature [opsig].  Every operation [map] lists must be in [opsig]: an
   entry the target lacks has no sort to be instantiated at.  That happens on
   a valid program when an asserted type lists fewer operations than the
   definition's inferred signature (a [unit -> unit] assertion on a function
   whose answer-type-polymorphic operation escapes it), so the mismatch is a
   refusal naming the operation -- not an internal error, and not a failed
   assertion, which would turn a typing this generator cannot state into an
   answer about the program. *)
and instantiate_opsig ~print ~config dom kind_map (sub, svmap)
    ((map, opt), opsig) =
  match opsig with
  | Sort.OpSig (opsig, _ (*ToDo*)) ->
      let cs = ref Set.Poly.empty in
      let kind_map_ref = ref kind_map in
      ( ( ALMap.mapi map ~f:(fun op t ->
              let t, constrs, kind_map =
                let sop =
                  (* [ALMap.find_exn] is [Stdlib.List.assoc], which raises
                     [Stdlib.Not_found] *)
                  try ALMap.find_exn op opsig
                  with Stdlib.Not_found ->
                    Common.Refusal.refuse
                      "the type at this use performs the operation %s, which \
                       the expected type's operation signature [%s] does not \
                       list; an asserted or expected type must list every \
                       operation the definition may perform"
                      op
                      (String.concat ~sep:", " (List.map ~f:fst opsig))
                in
                instantiate_val ~print ~config dom !kind_map_ref (sub, svmap)
                  (t, sop)
              in
              cs := Set.union !cs constrs;
              kind_map_ref := kind_map;
              t),
          opt ),
        !cs,
        !kind_map_ref )
  | _ -> failwith "[instantiate_opsig]"

and instantiate_comp ~print ~config dom kind_map (sub, svmap) (c, c') =
  let op_sig, constrs1, kind_map =
    instantiate_opsig ~print ~config dom kind_map (sub, svmap)
      (c.op_sig, c'.op_sig)
  in
  let val_type, constrs2, kind_map =
    instantiate_val ~print ~config dom kind_map (sub, svmap)
      (c.val_type, c'.val_type)
  in
  let cont_eff, constrs3, kind_map =
    instantiate_cont ~print ~config dom kind_map (sub, svmap)
      (sort_of_val c.val_type) (c.cont_eff, c'.cont_eff)
  in
  ( { op_sig; val_type; temp_eff = subst_sorts_temp sub c.temp_eff; cont_eff },
    Set.Poly.union_list [ constrs1; constrs2; constrs3 ],
    kind_map )

and instantiate_val ~print ~config dom kind_map (sub, svmap) = function
  | RGeneral ([], sort, pred), sort' -> (
      let sort_inst = Term.subst_sorts_sort sub sort in
      let monomorphic_rank_at_instance_svar =
        (* A sort variable of a type that is not quantified here (a member of
           a recursive group kept monomorphic although the host compiler
           generalised its result) meets a fresh variable of the use's
           instance: the value has one rank, so the instance is that rank.
           A variable [sub] already instantiates is never rebound to another
           variable: that would split one instance of a scheme. *)
        match (sort, sort') with
        | Sort.SVar svar, Sort.SVar svar' ->
            (not (Map.Poly.mem sub svar)) && not (Ident.svar_equal svar svar')
        | _ -> false
      in
      let sort_inst, sub =
        if
          Sort.is_svar sort_inst
          && ((not @@ Sort.is_svar sort') || monomorphic_rank_at_instance_svar)
        then
          (* A late concrete instance also fixes the predicate's argument
             rank; changing only the enclosing value sort leaves it generic. *)
          let sub =
            match sort with
            | Sort.SVar svar -> Map.Poly.set sub ~key:svar ~data:sort'
            | _ -> sub
          in
          (sort', sub)
        else (sort_inst, sub)
      in
      let pred = Formula.subst_sorts_pred sub pred in
      if Stdlib.(sort_inst <> sort') && not (eq_dt sort_inst sort') then
        failwith
        @@ sprintf "[instantiate_val] %s and %s does not match"
             (Term.str_of_sort sort_inst)
             (Term.str_of_sort sort');
      (* The original sort variable identifies its supplied refinement template. *)
      match sort with
      | Sort.SVar svar when Map.Poly.mem svmap svar ->
          ( conj_pred_val pred (Map.Poly.find_exn svmap svar),
            Set.Poly.empty,
            kind_map )
      | Sort.SPoly (_svs, _sort) ->
          failwith "instantiation with a type polymorphic type is not supported"
      | _ ->
          (* The substitution determines the value's rank even when there
             is no separately generated refinement template for it. *)
          let ty = mk_rbase sort_inst pred in
          let ty =
            match sort_inst with
            | Sort.SArrow _ -> subst_sorts_val ~config Map.Poly.empty ty
            | _ -> ty
          in
          (ty, Set.Poly.empty, kind_map)
      )
  | RGeneral (params, T_dt.SDT dt, pred), ((T_dt.SDT _ | T_dt.SUS (_, [])) as sort')
    when are_field_params params dt
         &&
         match sort' with
         | T_dt.SDT dt' -> String.(dt.name = dt'.name)
         | T_dt.SUS (name, _) -> String.(dt.name = name)
         | _ -> false ->
      (* each field parameter at its own sort, the field's *)
      let pred = Formula.subst_sorts_pred sub pred in
      let params, constrss, kind_maps =
        List.unzip3
        @@ List.map params ~f:(fun t ->
            instantiate_val ~print ~config dom kind_map (sub, svmap)
              (t, sort_of_val t))
      in
      ( mk_rdt params dt pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RGeneral (params, T_dt.SDT dt, pred), T_dt.SDT dt'
    when String.(dt.name = dt'.name) ->
      let dt = Datatype.subst_sorts sub dt in
      let pred = Formula.subst_sorts_pred sub pred in
      (*print_endline @@ Datatype.str_of dt ^ " and " ^ Datatype.str_of dt';*)
      let params, constrss, kind_maps =
        List.unzip3
        @@ List.map2_exn params (Datatype.params_of dt')
             ~f:
               (Tuple2.curry
               @@ instantiate_val ~print ~config dom kind_map (sub, svmap))
      in
      ( mk_rdt params dt pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RGeneral (params, T_dt.SDT dt, pred), T_dt.SUS (name', sorts)
    when String.(dt.name = name') && List.length params = List.length sorts ->
      (* the instance names the datatype by [SUS] (a recursive reference
         under an arrow or in a tuple); its arguments are the parameters' *)
      let dt = Datatype.subst_sorts sub dt in
      let pred = Formula.subst_sorts_pred sub pred in
      let params, constrss, kind_maps =
        List.unzip3
        @@ List.map2_exn params sorts
             ~f:
               (Tuple2.curry
               @@ instantiate_val ~print ~config dom kind_map (sub, svmap))
      in
      ( mk_rdt params dt pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RGeneral (params, T_dt.SUS (name, _), pred), T_dt.SDT dt'
    when String.(name = dt'.name) ->
      let pred = Formula.subst_sorts_pred sub pred in
      let params, constrss, kind_maps =
        List.unzip3
        @@ List.map2_exn params (Datatype.params_of dt')
             ~f:
               (Tuple2.curry
               @@ instantiate_val ~print ~config dom kind_map (sub, svmap))
      in
      ( mk_rdt params dt' pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RGeneral (params, T_dt.SUS (name, _), pred), T_dt.SUS (name', sorts)
    when String.(name = name') ->
      let pred = Formula.subst_sorts_pred sub pred in
      let params, constrss, kind_maps =
        List.unzip3
        @@ List.map2_exn params sorts
             ~f:
               (Tuple2.curry
               @@ instantiate_val ~print ~config dom kind_map (sub, svmap))
      in
      ( mk_rus params name' sorts pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RTuple (elems, pred), T_tuple.STuple sorts ->
      let pred = Formula.subst_sorts_pred sub pred in
      let elems, constrss, kind_maps =
        List.unzip3
        @@ List.map2_exn elems sorts
             ~f:
               (Tuple2.curry
               @@ instantiate_val ~print ~config dom kind_map (sub, svmap))
      in
      ( mk_rtuple elems pred,
        Set.Poly.union_list constrss,
        Map.force_merge_list kind_maps )
  | RRef (elem, pred), T_ref.SRef sort ->
      let pred = Formula.subst_sorts_pred sub pred in
      let elem, constrs, kind_map =
        instantiate_val ~print ~config dom kind_map (sub, svmap) (elem, sort)
      in
      (mk_rref elem pred, constrs, kind_map)
  | RArrow (x, t, c, pred), Sort.SArrow (sort1, full_sort2) ->
      (*assume [full_sort2] matches with c*)
      let pred = Formula.subst_sorts_pred sub pred in
      let t, constrs1, kind_map =
        instantiate_val ~print ~config dom kind_map (sub, svmap) (t, sort1)
      in
      let dom' = dom @ [ (Term.mk_var x sort1, sort1) ] in
      let c, constrs2, kind_map =
        instantiate_comp ~print ~config dom' kind_map (sub, svmap)
          (c, full_sort2)
      in
      (mk_rarrow x t c pred, Set.union constrs1 constrs2, kind_map)
  | (RForall (penv, constrs, c) as ty0), sort ->
      if
        is_pure_opsig c.op_sig
        && ((not config.enable_temp_eff) || is_pure_temp c.temp_eff)
        && is_pure_cont c.cont_eff
      then (
        print
        @@ lazy
             (sprintf "instantiate %s with %s" (str_of_val ~config ty0)
                (Term.str_of_sort sort));
        let penv =
          Map.Poly.map penv ~f:(List.map ~f:(Term.subst_sorts_sort sub))
        in
        let constrs = Set.Poly.map constrs ~f:(Formula.subst_sorts sub) in
        let t, constrs', kind_map =
          instantiate_val ~print ~config dom kind_map (sub, svmap)
            (c.val_type, sort)
        in
        let pmap =
          Map.Poly.mapi penv ~f:(fun ~key ~data -> instance_copy key data)
        in
        Option.iter !recorded_renamings ~f:(fun r ->
            r := !r @ Map.Poly.to_alist pmap);
        (* [op_poly_instances_in_scope]: a use inside an open operation scope
           (a handler clause checked once for every value of its operation's
           universal [Y]) makes copies that may depend on [Y], as every other
           predicate made there does ([mk_refpred]).  The copy takes the
           scope's universals that its original does not already read, after
           the original's own leading universals; its clauses are generated
           inside the scope, so they are closed over [Y] and read at each
           value of [Y], which instantiates the scheme at relations that are
           functions of [Y]: one instance per value, as the handling rule's
           premise types the clause for a rigid [Y].  Without it a copy is one
           relation for every [Y], and a clause passing it a value refined by a
           predicate made in the scope asks it to hold the union over every
           [Y] of that refinement.  Not taken while the copies are recorded
           (a lemma's labelled call, polymorphic recursion) or shared across
           uses, whose readers expect the original's arity. *)
        let op_extra =
          if
            config.op_poly_instances_in_scope
            && (not (List.is_empty !op_poly_scope))
            && Option.is_none !recorded_renamings
            && Option.is_none !shared_instances
          then
            Map.Poly.filter_mapi pmap ~f:(fun ~key ~data:_ ->
                   let own = op_poly_deps_of key in
                   match
                     List.filter !op_poly_scope ~f:(fun (u, _) ->
                         not
                           (List.exists own ~f:(fun (u', _) ->
                                Ident.tvar_equal u u')))
                   with
                   | [] -> None
                   | extra -> Some extra)
          else Map.Poly.empty
        in
        Map.Poly.iteri op_extra ~f:(fun ~key ~data ->
            Hashtbl.set op_poly_deps
              ~key:(Map.Poly.find_exn pmap key)
              ~data:(op_poly_deps_of key @ data));
        let op_atoms =
          if Map.is_empty op_extra then Fn.id
          else
            Formula.map_atom ~f:(function
              | Atom.App (Predicate.Var (p, sorts), args, _)
                when Map.Poly.mem op_extra p ->
                  let extra = Map.Poly.find_exn op_extra p in
                  let n = List.length (op_poly_deps_of p) in
                  let us, sorts = List.split_n sorts n in
                  let uargs, args = List.split_n args n in
                  Formula.mk_atom
                  @@ Atom.mk_pvar_app p
                       (us @ List.map extra ~f:snd @ sorts)
                       (uargs
                       @ List.map extra ~f:(fun (u, s) -> Term.mk_var u s)
                       @ args)
              | atom -> Formula.mk_atom atom)
        in
        let pmap = Map.force_merge pmap (!instantiate_fixpoint_preds pmap) in
        (* the copies that read the use's scope ([scoped_instance_pvars]) *)
        let scoped =
          Map.Poly.filter_keys pmap ~f:(Set.mem !scoped_instance_pvars)
        in
        (* the scope arguments a refinement template of this use would take
           ([filter_dom]: references, unit and functions only when asked) *)
        let dom = filter_dom ~config dom in
        let extending = not (Map.is_empty scoped || List.is_empty dom) in
        (* Every clause is universally closed, so its free variables may be
           renamed; those named like a scope argument must be, or the clause
           would be required only where the two coincide (a weaker clause).
           The type's own binders are renamed apart for the same reason
           ([aconv_val]); its free variables stay, they name the scope. *)
        let apart phi =
          let dom_vars =
            Set.Poly.of_list
            @@ List.filter_map dom ~f:(fun (term, _) ->
                if Term.is_var term then Some (fst (fst (Term.let_var term)))
                else None)
          in
          let clash = Set.filter (Formula.tvs_of phi) ~f:(Set.mem dom_vars) in
          if Set.is_empty clash then phi
          else
            Formula.rename
              (Map.Poly.of_alist_exn @@ Set.to_list
              @@ Set.Poly.map clash ~f:(fun x -> (x, mk_fresh_tvar_with "d")))
              phi
        in
        let t = if extending then aconv_val Map.Poly.empty t else t in
        let extend_atoms =
          if not extending then Fn.id
          else
            Formula.map_atom ~f:(function
              | Atom.App (Predicate.Var (p, sorts), args, _)
                when Map.Poly.mem scoped p ->
                  (* the scope arguments go after an operation universal's
                     leading arguments, which stay first (those [op_atoms]
                     added included) *)
                  let n =
                    List.length (op_poly_deps_of p)
                    + List.length
                        (Option.value ~default:[] (Map.Poly.find op_extra p))
                  in
                  let us, sorts = List.split_n sorts n in
                  let uargs, args = List.split_n args n in
                  Formula.mk_atom
                  @@ Atom.mk_pvar_app (Map.Poly.find_exn scoped p)
                       (us @ List.map dom ~f:snd @ sorts)
                       (uargs @ List.map dom ~f:fst @ args)
              | atom -> Formula.mk_atom atom)
        in
        let constrs'', t' =
          ( Set.Poly.map
              ~f:
                (op_atoms
                >> (if extending then apart >> extend_atoms else Fn.id)
                >> Formula.rename_pvars pmap)
            @@ Set.union constrs constrs',
            rename_pvars_val pmap @@ map_formula_val ~f:(op_atoms >> extend_atoms) t )
        in
        print
        @@ lazy
             (sprintf "pvars instantiated type: %s\nconstraints: %s"
                (str_of_val ~config t')
                (Formula.str_of @@ Formula.and_of @@ Set.to_list constrs''));
        (* Every use of a generalised type makes its own copy of the
           unknowns, and each copy carries the constraints of the original,
           so each copy must also carry the original's kind: the entry is
           copied, not moved.  Moving it (renaming the key) gave the kind to
           the first copy only, and every later use of the same generalised
           function got an ordinary unknown in its place -- for a recursive
           function read as an expectation, an unknown in its return
           refinement that was no longer admissible, whose least solution
           [false] made every bound on that use hold vacuously.  The
           original's entry stays, since the original's name may still
           occur (in the definition's own constraints or in a later
           instantiation of the same type). *)
        let kind_map =
          Map.Poly.fold pmap ~init:kind_map ~f:(fun ~key ~data acc ->
              match Map.Poly.find kind_map (Ident.pvar_to_tvar key) with
              | Some kind -> Map.Poly.set acc ~key:(Ident.pvar_to_tvar data) ~data:kind
              | None -> acc)
        in
        (t', constrs'', kind_map))
      else
        (* Unreachable from generated types: every predicate-polymorphic
           type the constraint generator builds closes a pure computation
           over the bound value's type, including a non-value binding's
           (whose effect stays at the binding).  Instantiating one whose
           computation performs an effect would have to say what the effect
           of a use is; a use of a variable performs nothing, so the only
           sound reading keeps the effect at the binding, which is how such
           a type is never made. *)
        failwith
          "[instantiate_val] a predicate-polymorphic type over an effectful \
           computation is never generated"
  | RPoly (svs1, c), Sort.SPoly (svs2, sort)
  (*ToDo: remove this*)
    when not @@ Set.are_disjoint svs1 svs2 ->
      instantiate_val ~print ~config dom kind_map (sub, svmap)
        ( mk_type_poly ~config (Set.diff svs1 svs2) c,
          Sort.mk_poly (Set.diff svs2 svs1) sort )
  | (RPoly (svs, c) as ty0), sort0 ->
      if
        is_pure_opsig c.op_sig
        && ((not config.enable_temp_eff) || is_pure_temp c.temp_eff)
        && is_pure_cont c.cont_eff
      then (
        print
        @@ lazy
             (sprintf "instantiate %s with %s" (str_of_val ~config ty0)
                (Term.str_of_sort sort0));
        let t, constrs, kind_map =
          let t = c.val_type in
          let sub' =
            Map.Poly.filter_keys ~f:(Set.mem svs)
            @@ tsub_of_val ~config sub (t, sort0)
          in
          (*print_endline @@ str_of_sort_subst Term.str_of_sort sub';*)
          let svmap' = update_svmap_with_sub ~config dom svmap sub' in
          instantiate_val ~print ~config dom kind_map (sub', svmap') (t, sort0)
        in
        (* a shared refinement of a definition checked once per sort
           instance becomes this instance's copy, named by the sorts it is
           applied at here (see [sort_instance_pvars]); the key is read off
           the instantiated type and constraints, so it is the sorts the
           use applies it at.  Only a ground instance is renamed here: a use
           inside another sort-polymorphic definition applies it at that
           definition's sort variables, which a later instantiation
           substitutes, and a name made now would keep the variable in its
           text and miss the substitution (the copy would then be read by
           no instance of the definition, and its uses unconstrained); such
           an occurrence keeps the generic name and is renamed, at its
           final sorts, where the instances are emitted *)
        let t, constrs, kind_map =
          if Map.Poly.is_empty !sort_instance_pvars then (t, constrs, kind_map)
          else
            let pmap =
              Set.fold
                (Set.union (pred_sort_env_of_val t)
                   (Set.concat_map constrs
                      ~f:(Formula.pred_sort_env_of ~bpvs:Set.Poly.empty)))
                ~init:Map.Poly.empty
                ~f:(fun m (pv, sorts) ->
                  if
                    Map.Poly.mem !sort_instance_pvars pv
                    && List.for_all sorts ~f:(fun s ->
                           Set.is_empty (Term.svs_of_sort s))
                  then (
                    let pv' =
                      Ident.Pvar
                        (Ident.name_of_pvar pv ^ "[" ^ sort_instance_key sorts
                       ^ "]")
                    in
                    sort_instance_copies :=
                      Map.Poly.set !sort_instance_copies ~key:pv'
                        ~data:(pv, sorts);
                    Map.Poly.set m ~key:pv ~data:pv')
                  else m)
            in
            if Map.Poly.is_empty pmap then (t, constrs, kind_map)
            else
              ( rename_pvars_val pmap t,
                Set.Poly.map constrs ~f:(Formula.rename_pvars pmap),
                Map.Poly.fold pmap ~init:kind_map ~f:(fun ~key ~data acc ->
                    match Map.Poly.find kind_map (Ident.pvar_to_tvar key) with
                    | Some kind ->
                        Map.Poly.set acc ~key:(Ident.pvar_to_tvar data) ~data:kind
                    | None -> acc) )
        in
        print
        @@ lazy
             (sprintf "svars instantiated type: %s\nconstraints: %s"
                (str_of_val ~config t)
                (Formula.str_of @@ Formula.and_of @@ Set.to_list constrs));
        (t, constrs, kind_map))
      else failwith "not supported"
  | ty0, sort0 ->
      failwith
      @@ sprintf "cannot instantiate %s with %s" (str_of_val ty0 ~config)
           (Term.str_of_sort sort0)

(** Refinement type environments *)
module Env = struct
  type t = env

  let mk_empty () : t = (Map.Poly.empty, Set.Poly.empty)
  let to_sort_env (senv, _phis) = Map.Poly.map senv ~f:sort_of_val
  let of_list l = (Map.of_list_exn l, Set.Poly.empty)
  let add_phi (senv, phis) phi : t = (senv, Set.add phis phi)
  let add_phis (senv, phis1) phis2 : t = (senv, Set.union phis1 phis2)

  let set_ty (senv, phis) tvar ty : t =
    (Map.Poly.set senv ~key:tvar ~data:ty, phis)

  let remove (senv, phis) tvar = (Map.Poly.remove senv tvar, phis)
  let look_up (senv, _) tvar = Map.Poly.find senv tvar
  let look_up_exn (senv, _) tvar = Map.Poly.find_exn senv tvar

  let disj_union (senv1, phis1) (senv2, phis2) : t =
    try (Map.force_merge senv1 senv2, Set.union phis1 phis2)
    with exn_ when not (Common.Timer.is_async exn_) ->
      failwith
      @@ sprintf "duplicate definition: %s"
      @@ String.concat_map_set ~sep:"," ~f:Ident.name_of_tvar
      @@ Set.inter (Map.Poly.key_set senv1) (Map.Poly.key_set senv2)

  let disj_union_list = List.fold ~init:(mk_empty ()) ~f:disj_union

  let set_with (senv1, phis1) (senv2, phis2) =
    ( Map.force_merge
        (Map.Poly.filter_keys senv1 ~f:(Fn.non @@ Map.Poly.mem senv2))
        senv2,
      Set.union phis1 phis2 )

  let subst_sorts ~config map (senv, phis) =
    ( Map.Poly.map senv ~f:(subst_sorts_val ~config map),
      Set.Poly.map ~f:(Formula.subst_sorts map) phis )

  let rename ~config map (senv, phis) =
    ( Map.Poly.map senv ~f:(rename_val ~config map),
      Set.Poly.map ~f:(Formula.rename map) phis )

  let rename_bound_vars ~config map (senv, phis) =
    ( Map.rename_keys ~f:(Map.Poly.find map)
      @@ Map.Poly.map senv ~f:(rename_val ~config map),
      Set.Poly.map ~f:(Formula.rename map) phis )

  let update_with ~config (senv1, phis1) (senv2, phis2) =
    let shared = Set.inter (Map.Poly.key_set senv1) (Map.Poly.key_set senv2) in
    (* variables in senv1 that are masked by senv2 are renamed *)
    let map =
      Map.of_set_exn
      @@ Set.Poly.map shared ~f:(fun x -> (x, Ident.mk_fresh_tvar ()))
    in
    let senv1 = Map.rename_keys senv1 ~f:(Map.Poly.find map) in
    let senv1, phis1 = rename ~config map (senv1, phis1) in
    let senv2, phis2 = rename ~config map (senv2, phis2) in
    ((Map.force_merge senv1 senv2, Set.union phis1 phis2), map)

  let singleton_ty tvar ty = (Map.Poly.singleton tvar ty, Set.Poly.empty)
  let singleton_phi phi = (Map.Poly.empty, Set.Poly.singleton phi)

  let dep_args_of (senv, _) =
    List.filter_map (Map.Poly.to_alist senv) ~f:(fun (var, ty) ->
        if is_rarrow ty || is_pred_poly ty || is_type_poly ty then None
        else Some (Term.mk_var var @@ sort_of_val ty, sort_of_val ty))

  let str_of ~config (senv, phis) =
    String.concat ~sep:"\n"
    @@ (List.map ~f:(fun (tvar, ty) ->
            sprintf "%s : %s" (name_of_tvar tvar) (str_of_val ~config ty))
       @@ Map.Poly.to_alist senv)
    @ List.map ~f:Formula.str_of @@ Set.to_list phis

  let svs_of (senv, phis) =
    Set.union
      (Set.concat_map phis ~f:Formula.svs_of)
      (Set.Poly.union_list @@ Map.Poly.data
      @@ Map.Poly.map senv ~f:(fun t -> Term.svs_of_sort @@ sort_of_val t))

  let pure_formula_of (_, phis) = phis |> Set.to_list |> Formula.and_of

  let pred_sort_env_of ?(bpvs = Set.Poly.empty) (renv, phis) =
    let pred_senv =
      Map.Poly.fold renv ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
          Set.union acc @@ pred_sort_env_of_val ~bpvs data)
    in
    let pred_senv =
      Set.fold phis ~init:pred_senv ~f:(fun acc phi ->
          Set.union acc @@ Formula.pred_sort_env_of ~bpvs phi)
    in
    try Map.of_set_exn pred_senv
    with exn_ when not (Common.Timer.is_async exn_) ->
      failwith
      @@ String.concat_map_set ~sep:"\n" pred_senv ~f:(fun (pvar, sorts) ->
             Ident.name_of_pvar pvar ^ ": ("
             ^ String.concat_map_list ~sep:"," sorts ~f:Term.str_of_sort
             ^ ")")

  let pvs_of (renv, phis) =
    Set.Poly.union_list
    @@ List.map (Map.Poly.data renv) ~f:pvs_of_val
    @ Set.to_list
    @@ Set.Poly.map phis ~f:Formula.pvs_of
end

let of_fsym ~print ~config fsym sort =
  let args_sorts, ret_sort = Sort.args_ret_of sort in
  let rec inner ts sorts =
    match sorts with
    | [] ->
        mk_val ~config ret_sort
        @@
        let v = mk_fresh_tvar_with "v" in
        ( v,
          Formula.eq (Term.mk_var v ret_sort)
          @@ Term.mk_fsym_app fsym @@ List.rev ts )
    | s :: tl ->
        let x = mk_fresh_tvar_with "x" in
        mk_rarrow x
          (simple_val_of_sort ~config s)
          (pure_comp_of_val ~config @@ inner (Term.mk_var x s :: ts) tl)
        @@ mk_fresh_trivial_pred ()
  in
  let res = inner [] args_sorts in
  print
  @@ lazy
       (sprintf "[Rtype.of_fsym] %s : %s" (Term.str_of_funsym fsym)
          (str_of_val ~config res));
  res

let of_psym ~print ~config psym sort =
  let args_sorts, ret_sort = Sort.args_ret_of sort in
  assert (Term.is_bool_sort ret_sort);
  let rec inner ts sorts =
    match sorts with
    | [] ->
        mk_val ~config ret_sort
        @@
        let v = Ident.mk_fresh_tvar () in
        ( v,
          Formula.eq (Term.mk_var v T_bool.SBool)
          @@ T_bool.of_atom @@ Atom.mk_psym_app psym @@ List.rev ts )
    | s :: tl ->
        let x = mk_fresh_tvar_with "x" in
        mk_rarrow x
          (simple_val_of_sort ~config s)
          (pure_comp_of_val ~config @@ inner (Term.mk_var x s :: ts) tl)
        @@ mk_fresh_trivial_pred ()
  in
  let res = inner [] args_sorts in
  print
  @@ lazy
       (sprintf "[Rtype.of_psym] %s : %s"
          (Predicate.str_of_psym psym)
          (str_of_val ~config res));
  res

let of_unop ~config = function
  | Formula.Not ->
      let x = mk_fresh_tvar_with "x" in
      let r = mk_fresh_tvar_with "r" in
      mk_rarrow x
        (mk_rbase T_bool.SBool @@ mk_fresh_trivial_pred ())
        (pure_comp_of_val ~config
        @@ mk_rbase T_bool.SBool
             ( r,
               Formula.neq
                 (Term.mk_var r T_bool.SBool)
                 (Term.mk_var x T_bool.SBool) ))
      @@ mk_fresh_trivial_pred ()

let of_binop ~config = function
  | Formula.And ->
      let rec inner ts sorts =
        match sorts with
        | [] ->
            mk_rbase T_bool.SBool
            @@
            let v = Ident.mk_fresh_tvar () in
            ( v,
              Formula.eq (Term.mk_var v T_bool.SBool)
              @@ T_bool.of_formula @@ Formula.and_of
              @@ List.map ts ~f:Formula.of_bool_term )
        | s :: tl ->
            let x = mk_fresh_tvar_with "x" in
            mk_rarrow x
              (mk_val ~config s @@ mk_fresh_trivial_pred ())
              (pure_comp_of_val ~config @@ inner (Term.mk_var x s :: ts) tl)
            @@ mk_fresh_trivial_pred ()
      in
      inner [] [ T_bool.SBool; T_bool.SBool ]
  | Formula.Or ->
      let rec inner ts sorts =
        match sorts with
        | [] ->
            mk_rbase T_bool.SBool
            @@
            let v = Ident.mk_fresh_tvar () in
            ( v,
              Formula.eq (Term.mk_var v T_bool.SBool)
              @@ T_bool.of_formula @@ Formula.or_of
              @@ List.map ts ~f:Formula.of_bool_term )
        | s :: tl ->
            let x = mk_fresh_tvar_with "x" in
            mk_rarrow x
              (mk_val ~config s @@ mk_fresh_trivial_pred ())
              (pure_comp_of_val ~config @@ inner (Term.mk_var x s :: ts) tl)
            @@ mk_fresh_trivial_pred ()
      in
      inner [] [ T_bool.SBool; T_bool.SBool ]
  | Imply | Iff | Xor -> failwith "unsupported bop"

let is_fsym = function
  | "Stdlib.+" | "Stdlib.-" | "Stdlib.*" | "Stdlib./" | "Stdlib.mod"
  | "Stdlib.\\#mod" | "Stdlib.+." | "Stdlib.-." | "Stdlib.*." | "Stdlib./."
  | "Stdlib.~-" | "Stdlib.abs" | "Stdlib.float_of_int" | "Stdlib.int_of_float"
  | "Stdlib.ref" | "Stdlib.!" | "Stdlib.:=" ->
      true
  | _ -> false

let is_psym = function
  | "Stdlib.>" | "Stdlib.<" | "Stdlib.>=" | "Stdlib.<=" | "Stdlib.="
  | "Stdlib.==" | "Stdlib.<>" | "Stdlib.!=" ->
      true
  | _ -> false

let is_unop = function "Stdlib.not" -> true | _ -> false

let is_binop = function
  | "Stdlib.&&" | "Stdlib.&" | "Stdlib.||" | "Stdlib.or" -> true
  | _ -> false

let fsym_of_str sort = function
  | "Stdlib.~-" -> T_int.Neg
  | "Stdlib.abs" -> T_int.Abs
  | "Stdlib.+" -> T_int.Add
  | "Stdlib.-" -> T_int.Sub
  | "Stdlib.*" -> T_int.Mul
  | "Stdlib./" -> T_int.Div Value.Truncated
  | "Stdlib.mod" | "Stdlib.\\#mod" -> T_int.Rem Value.Truncated
  | "Stdlib.~-." -> T_real.RNeg
  | "Stdlib.+." -> T_real.RAdd
  | "Stdlib.-." -> T_real.RSub
  | "Stdlib.*." -> T_real.RMul
  | "Stdlib./." -> T_real.RDiv
  | "Stdlib.float_of_int" -> T_irb.IntToReal
  | "Stdlib.int_of_float" -> T_irb.RealToInt
  | "Stdlib.ref" -> T_ref.Ref sort
  | "Stdlib.!" ->
      T_ref.Deref
        (match sort with
        | T_ref.SRef sort -> sort
        | _ ->
            failwith
            @@ sprintf "Stdlib.! in fsym_of_str: %s" (Term.str_of_sort sort))
  | "Stdlib.:=" ->
      T_ref.Update
        (match sort with
        | T_ref.SRef sort -> sort
        | _ ->
            failwith
            @@ sprintf "Stdlib.:= in fsym_of_str: %s" (Term.str_of_sort sort))
  | s -> failwith @@ "unknown fsym: " ^ s

let psym_of_str sort = function
  | "Stdlib.>" -> (
      match sort with
      | T_int.SInt -> T_int.Gt
      | T_real.SReal -> T_real.RGt
      | _ -> T_num.NGt (mk_fresh_svar ()))
  | "Stdlib.<" -> (
      match sort with
      | T_int.SInt -> T_int.Lt
      | T_real.SReal -> T_real.RLt
      | _ -> T_num.NLt (mk_fresh_svar ()))
  | "Stdlib.>=" -> (
      match sort with
      | T_int.SInt -> T_int.Geq
      | T_real.SReal -> T_real.RGeq
      | _ -> T_num.NGeq (mk_fresh_svar ()))
  | "Stdlib.<=" -> (
      match sort with
      | T_int.SInt -> T_int.Leq
      | T_real.SReal -> T_real.RLeq
      | _ -> T_num.NLeq (mk_fresh_svar ()))
  (* [==] and [!=] reach here only at an immediate sort, where they are [=]
     and [<>] ([of_structural_comparison] types them everywhere else) *)
  | "Stdlib.=" | "Stdlib.==" -> T_bool.Eq
  | "Stdlib.<>" | "Stdlib.!=" -> T_bool.Neq
  | s -> failwith @@ "unknown psym: " ^ s

let unop_of_str = function
  | "Stdlib.not" -> Formula.Not
  | s -> failwith @@ "unknown unop: " ^ s

let binop_of_str = function
  | "Stdlib.&&" | "Stdlib.&" -> Formula.And
  | "Stdlib.||" | "Stdlib.or" -> Formula.Or
  | s -> failwith @@ "unknown binop: " ^ s

(* Library functions given by a refinement type of their own, because they
   are not functions of their arguments and so have no term to stand for them.

   [Stdlib.Random.int : (n:{n:int | 0 < n <= 2^30 - 1}) ->
   {r:int | 0 <= r && r < n}].  OCaml's [Random.int n] returns an integer
   drawn from [0, n) when [0 < n < 2^30] and raises [Invalid_argument]
   otherwise; the draw is modelled as a nondeterministic choice, which every
   run may make, so a property proved holds for every outcome of the
   generator.  The bound's range is an obligation on the argument: RCaml
   reads an escaping exception as a failure, so a call outside it fails, as
   a division by zero does (a program with a handler that can catch the
   exception has each call rewritten to raise it before typing, and the
   handler runs as in OCaml).  This is OCaml's meaning: in the dialect of
   some verifiers' benchmark files, [Random.int 0] stands for an arbitrary
   integer, and such a file is read here as a call that fails. *)
let is_stdlib_model = function "Stdlib.Random.int" -> true | _ -> false

let of_stdlib_model ~config name =
  match name with
  | "Stdlib.Random.int" ->
      (* OCaml's [Random.int n] raises [Invalid_argument] unless
         [0 < n < 2^30] (its check is [n <= 0x3FFFFFFF]), and RCaml reads an
         escaping exception as a failure, so the bound's range is a
         precondition, as a divisor's non-zeroness is for [/].  A program
         with a handler that can catch the exception has each application
         rewritten to raise it before typing, so the handler runs as in
         OCaml. *)
      let n = mk_fresh_tvar_with "n" in
      let n' = mk_fresh_tvar_with "n" in
      let v = mk_fresh_tvar_with "v" in
      let vt = Term.mk_var v T_int.SInt in
      mk_rarrow n
        (mk_val ~config T_int.SInt
           ( n',
             Formula.and_of
               [
                 Formula.gt (Term.mk_var n' T_int.SInt) (T_int.zero ());
                 Formula.leq
                   (Term.mk_var n' T_int.SInt)
                   (T_int.from_int 0x3FFFFFFF);
               ] ))
        (pure_comp_of_val ~config
        @@ mk_val ~config T_int.SInt
             ( v,
               Formula.and_of
                 [
                   Formula.geq vt (T_int.zero ());
                   Formula.lt vt (Term.mk_var n T_int.SInt);
                 ] ))
      @@ mk_fresh_trivial_pred ()
  | _ -> failwith @@ "no refinement type for the library function " ^ name

(* OCaml's polymorphic comparison at a datatype or tuple sort.

   [<], [>], [<=], [>=] and [compare] at such a sort are given by
   [Datatype.cmp_term], OCaml's structural order (constant constructors before
   non-constant ones, each group in declaration order, then the arguments
   lexicographically), whose definitions [Cmp_<dt>] are registered in the
   function environment here, so that every later reader sees the applications
   as defined functions rather than as free function variables.  At a
   Peano-shaped datatype ([type nat = Z | S of nat]) the order is that of the
   generated sizes, and the sizes are compared instead: the same answer, in
   the terms PCSat's templates over datatype values are built from.

   Outside the comparable sorts -- a sort that reaches a function, an
   uninterpreted or abstract sort, an exception, a reference, a real, a
   codatatype or a parametric datatype -- OCaml's comparison either raises
   ([Invalid_argument] on a closure or an abstract value, but only when the
   comparison reaches one, which depends on the values) or orders by
   something this logic does not model (an exception's creation, a
   reference's current contents, [nan]); the comparison is refused rather
   than given an approximate meaning.  [=] and [<>] are SMT equality, which is
   OCaml's on the comparable sorts; at a datatype or tuple sort reaching a
   function they are refused for the same reason.

   A comparison inside a polymorphic function, whose argument sort is still a
   sort variable here, is left to the numeric reading as before. *)
let is_structural_compare = String.equal "Stdlib.compare"

let is_structured_sort = function
  | T_dt.SDT _ | T_tuple.STuple _ -> true
  | _ -> false

(* whether a value of [sort] can contain a function *)
let reaches_arrow sort =
  let rec go visited = function
    | Sort.SArrow _ -> true
    | T_tuple.STuple sorts -> List.exists sorts ~f:(go visited)
    | T_dt.SDT dt ->
        let name = Datatype.name_of dt in
        (not (Set.mem visited name))
        &&
        let visited = Set.add visited name in
        List.exists (Datatype.conses_of dt) ~f:(fun cons ->
            List.exists (Datatype.sorts_of_cons dt cons) ~f:(go visited))
    | _ -> false
  in
  go Set.Poly.empty sort

(* the datatype environment's own entry for [dt] when there is one, so that
   the registered definitions are the ones the solvers' generators make *)
let canonical_dt dt =
  match DTEnv.look_up_dt (get_dtenv ()) (Datatype.name_of dt) with
  | Some dt' when not (Datatype.is_poly dt') -> dt'
  | _ -> dt

(* registers [Cmp_<dt>] for every datatype a comparison at [sort] calls *)
let register_cmp_funs sort =
  let rec go visited = function
    | T_tuple.STuple sorts -> List.fold sorts ~init:visited ~f:go
    | T_dt.SDT dt ->
        let dt = canonical_dt dt in
        let name = Datatype.name_of dt in
        if Set.mem visited name then visited
        else (
          update_fenv
            (Map.Poly.of_alist_exn [ Datatype.cmp_fun_of dt ]);
          List.fold (Datatype.conses_of dt) ~init:(Set.add visited name)
            ~f:(fun visited cons ->
              List.fold (Datatype.sorts_of_cons dt cons) ~init:visited ~f:go))
    | _ -> visited
  in
  ignore (go Set.Poly.empty sort : string Set.Poly.t)

let refuse_comparison name sort =
  Common.Refusal.refuse
    "the comparison %s at the type %s is not supported: OCaml compares such \
     values by a representation this tool does not model, or raises when the \
     comparison reaches a function"
    name (Term.str_of_sort sort)

(* [compare]: OCaml's runtime returns exactly -1, 0 or 1 *)
let compare_term = Datatype.cmp_term

(* the formula [a op b] for an ordering operator at a comparable structured
   sort *)
let structural_order_formula name sort a b =
  let lhs, rhs =
    match sort with
    | T_dt.SDT dt when Datatype.is_peano dt ->
        let dt = canonical_dt dt in
        update_fenv (Map.Poly.of_alist_exn [ Datatype.size_fun_of dt ]);
        (Datatype.app_size_fun dt a, Datatype.app_size_fun dt b)
    | _ ->
        register_cmp_funs sort;
        (Datatype.cmp_term sort a b, T_int.zero ())
  in
  match name with
  | "Stdlib.<" -> Formula.lt lhs rhs
  | "Stdlib.>" -> Formula.gt lhs rhs
  | "Stdlib.<=" -> Formula.leq lhs rhs
  | "Stdlib.>=" -> Formula.geq lhs rhs
  | _ -> failwith @@ "structural_order_formula: " ^ name

(* the refinement type of a binary primitive whose result [v] satisfies
   [result args v] *)
let of_binary_primitive ~config sort result =
  let args_sorts, ret_sort = Sort.args_ret_of sort in
  let rec inner ts = function
    | [] ->
        mk_val ~config ret_sort
        @@
        let v = Ident.mk_fresh_tvar () in
        (v, result (List.rev ts) (Term.mk_var v ret_sort))
    | s :: tl ->
        let x = mk_fresh_tvar_with "x" in
        mk_rarrow x
          (simple_val_of_sort ~config s)
          (pure_comp_of_val ~config @@ inner (Term.mk_var x s :: ts) tl)
        @@ mk_fresh_trivial_pred ()
  in
  inner [] args_sorts

(* OCaml's physical equality [==] and its negation [!=].

   On an immediate value -- an [int], a [bool], or a constructor of a
   datatype whose constructors all take no argument ([unit], an enumeration)
   -- OCaml represents the value by itself, so [x == y] is [x = y] exactly and
   the structural reading is kept.  On any other value (a record, a tuple, a
   list cell, a reference, a closure, a [float], a string, or a value whose
   sort is still a sort variable here and may be instantiated by any of
   these) [x == y] compares addresses: two separately built [[1]] are
   structurally equal and physically different, and the answer depends on
   sharing, which this logic does not model.  What holds of every value is
   that [x == y] implies [x = y] (the same block has the same contents; [nan]
   is the one exception in OCaml and has no counterpart in this logic's
   reals), so the result is an otherwise unconstrained boolean [v] with
   [v => x = y] for [==] and [x <> y => v] for [!=].  Each occurrence is a
   choice of its own: [x == x] is not known to be [true], and [x == y] and
   [x != y] are not known to be each other's negation -- facts lost, never a
   wrong one assumed. *)
let is_physical_equality = function
  | "Stdlib.==" | "Stdlib.!=" -> true
  | _ -> false

(* whether OCaml represents every value of [sort] as an immediate word *)
let is_immediate_sort = function
  | T_int.SInt | T_bool.SBool -> true
  | T_dt.SDT dt ->
      Datatype.is_dt dt
      && List.for_all (Datatype.conses_of dt) ~f:(fun cons ->
             List.is_empty (Datatype.sorts_of_cons dt cons))
  | _ -> false

(* the refinement of the result [v] of [a == b] (or [a != b]) at a sort that
   is not immediate *)
let physical_equality_formula name v a b =
  let v_true = Formula.eq v (T_bool.mk_true ()) in
  match name with
  | "Stdlib.==" -> Formula.mk_imply v_true (Formula.eq a b)
  | "Stdlib.!=" -> Formula.mk_imply (Formula.neq a b) v_true
  | _ -> assert false

(* [None] when the primitive [name] at [sort] keeps its numeric reading *)
let of_structural_comparison ~config name sort =
  match Sort.args_of sort with
  | arg_sort :: _ when is_physical_equality name ->
      if is_immediate_sort arg_sort then None
      else
        Some
          (of_binary_primitive ~config sort (fun args v ->
               match args with
               | [ a; b ] -> physical_equality_formula name v a b
               | _ -> assert false))
  | arg_sort :: _ when is_structural_compare name -> (
      match arg_sort with
      | T_int.SInt ->
          Some
            (of_binary_primitive ~config sort (fun args v ->
                 match args with
                 | [ a; b ] -> Formula.eq v (compare_term T_int.SInt a b)
                 | _ -> assert false))
      | _ when Datatype.is_structurally_comparable_sort arg_sort ->
          register_cmp_funs arg_sort;
          Some
            (of_binary_primitive ~config sort (fun args v ->
                 match args with
                 | [ a; b ] -> Formula.eq v (compare_term arg_sort a b)
                 | _ -> assert false))
      | _ -> refuse_comparison name arg_sort)
  | arg_sort :: _ when is_structured_sort arg_sort -> (
      match name with
      | "Stdlib.<" | "Stdlib.>" | "Stdlib.<=" | "Stdlib.>=" ->
          if Datatype.is_structurally_comparable_sort arg_sort then
            Some
              (of_binary_primitive ~config sort (fun args v ->
                   match args with
                   | [ a; b ] ->
                       Formula.eq v
                         (T_bool.of_formula
                            (structural_order_formula name arg_sort a b))
                   | _ -> assert false))
          else refuse_comparison name arg_sort
      | ("Stdlib.=" | "Stdlib.<>") when reaches_arrow arg_sort ->
          refuse_comparison name arg_sort
      | _ -> None)
  | _ -> None

(** refinement types of constants *)
let of_term ~print ~config term =
  let sort = Term.sort_of term in
  if Term.is_var term then
    let (tvar, sort), _ = Term.let_var term in
    let name = Ident.name_of_tvar tvar in
    match
      if is_psym name || is_structural_compare name then
        of_structural_comparison ~config name sort
      else None
    with
    | Some rty -> rty
    | None -> (
    if is_fsym name then
      of_fsym ~print ~config
        (fsym_of_str (List.hd_exn @@ Sort.args_of sort) name)
        sort
    else if is_psym name then
      of_psym ~print ~config
        (psym_of_str (List.hd_exn @@ Sort.args_of sort) name)
        sort
    else if is_unop name then of_unop ~config (unop_of_str name)
    else if is_binop name then of_binop ~config (binop_of_str name)
    else if is_stdlib_model name then of_stdlib_model ~config name
    else
      mk_val ~config sort
      @@
      let v = mk_fresh_tvar_with "v" in
      (v, Formula.eq (Term.mk_var v sort) term))
  else
    mk_val ~config sort
    @@
    let v = mk_fresh_tvar_with "v" in
    (v, Formula.eq (Term.mk_var v sort) term)

let renv_key : Env.t Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id Env.mk_empty

let set_renv renv = Domain.DLS.set renv_key renv
let get_renv () = Domain.DLS.get renv_key

let default_cgen_config =
  {
      depend_on_func_args = false;
      depend_on_ref_args = false;
      depend_on_unit_args = false;
      gen_ref_pred_for_type_vars = false;
      share_ref_pred_with_same_type_vars = false;
      gen_ref_pred_for_fun_types = false;
      gen_ref_pred_for_ref_types = false;
      gen_ref_pred_for_tup_elems = false;
      gen_ref_pred_for_dt_params = true;
      constructor_field_refinement = Simple_fields;
      never_fail = false;
      can_fail_only_at_total_apps = false;
      can_cause_temp_eff_only_at_total_apps = false;
      enable_temp_eff = false;
      enable_pred_poly_for_constructors = false;
      enable_pred_poly_for_ref_types = false;
      instantiate_svars_to_int = false;
      fresh_pred_for_cont_composition = true;
      generic_constructor_instantiation = true;
      pred_poly_encoding = Copying;
      sort_polymorphic_check_once = false;
      function_field_refinement = Like_other_fields;
      polymorphic_recursion_check_once = false;
      functor_dependency_sets = Whole_signature;
      per_operation_polymorphism = false;
      op_poly_resumed_value_in_scope = false;
      op_poly_instances_in_scope = false;
      dependency_by_scope = false;
      op_poly_bound_by_entry = false;
      generalize_nonvalue_bindings = true;
      external_determinism = External_determinism.Oracle;
      external_return = External_return.May_not_return;
      external_exceptions = External_exceptions.No_exceptions;
      external_calls = External_calls.External_havoc_arguments;
  }

let cgen_config_key : config Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> default_cgen_config)

let set_cgen_config config = Domain.DLS.set cgen_config_key config
let get_cgen_config () = Domain.DLS.get cgen_config_key

module Assertion = struct
  type kind =
    | Type of t
    | FinEff of string Grammar.RegWordExp.t
    | InfEff of string Grammar.RegWordExp.t

  type direction = DUp | DDown
  type dir_map = (Ident.tvar, direction) Map.Poly.t
  type priority = Ident.tvar list
  type fronts = (Ident.tvar, Logic.term) Map.Poly.t
end
