(* The refinement type of a ghost instantiation site: an occurrence of
   [__coar_ghost ()], which [GhostParams.insert] places before every
   argument passed at a function-typed parameter.

   At a site whose integer variables in scope are [xs], [__coar_ghost] gets
   [unit -> {r:int | o(xs, r)}] with a fresh unknown [o] of kind [FN]: the
   graph of a total function from [xs] to [r].  So the constraint solver
   chooses the instantiation as a function of exactly the variables in scope
   at the site, which is the condition of Unno, Terauchi and Kobayashi (POPL
   2013, Section 4.1) on an extra parameter's instantiation: an integer
   expression whose free variables are the integer variables bound there.
   Totality is what soundness needs (an empty [o] would make every
   constraint that assumes it vacuous); single-valuedness is not needed (any
   value of a total relation is one choice of the ghost, and the ghosts are
   never read by the program), but it is what P13's instantiation is, and it
   keeps the unknown a function so that the instance stays a pfwCSP.

   The unknown's arguments are first-order variables, so the problem has no
   dependency-quantified unknown: a dependency set in the DQ classes ranges
   over universal predicate or function variables, and an argument is not
   one.  Boolean, datatype and function variables in scope are left out:
   P13's instantiations are integer expressions over integer variables.

   A configuration may instead ask for a selector ([rtype]'s [selector]): one
   constant per site picking a copy of an in-scope integer up to a small
   offset, a smaller hypothesis space with the same totality. *)

open Core
open Ast
open Ast.LogicOld

(* the prefix of the unknowns this module creates, by which
   [add_site_kinds] finds them in a site's type *)
let pvar_prefix = "ghost_inst"

(* the prefix of the selector constants [rtype ~selector_constant:true]
   creates: integer unknowns of no argument, which [add_site_kinds] gives kind
   [IntFun] and [Cgen.pcsp_of] keeps out of each constraint's universal
   variables *)
let selector_const_prefix = "ghost_sel_const"

let is_selector_const x =
  String.is_prefix ~prefix:selector_const_prefix (Ident.name_of_tvar x)

let is_inst_term term =
  Term.is_var term
  &&
  let (x, _), _ = Term.let_var term in
  String.equal (Ident.name_of_tvar x) GhostParams.inst_name

(* [rtype ~config ~selector dep_args]: the site's type for the integer
   variables [xs] among [dep_args] (the variables in scope, as
   [Rtype.Env.dep_args_of] lists them).
   - [selector = None]: [unit -> {r:int | o(xs, r)}] with [o] fresh, of kind
     [FN] by [add_site_kinds].
   - [selector = Some k]: [unit -> {r:int | o(s) /\ r = c_s}] where [s] is a
     fresh integer variable, [o] a fresh unknown of kind [FN] with no input
     (so its graph holds of exactly one integer: a selector constant chosen
     by the solver), and [c_s] the ite chain over the candidates
     [x + d] for [d] in [0, -1, 1, ..., -k, k] and [x] in [xs] (offset
     first, then variable), [c_s] the [s]-th candidate and [0] when [s] is
     out of range.  The chain is total, so [r] has a value for every [s]:
     the site is a total function of [xs], as soundness needs; the
     hypothesis space shrinks from every function the solver can express to
     a copy of an in-scope integer up to [k] apart, which is what the
     instantiations of P13's examples are (an argument, or an argument
     minus one), and it is one integer per site to synthesise instead of a
     function.  [s] occurs free in the refinement, so every constraint that
     assumes the site quantifies it universally, which, [o] holding of one
     value only, is the same as substituting that value.
   - [negations] (with [Some k] only): the candidates [-x] for [x] in [xs]
     follow the offset candidates, so the copies keep the first indices and
     the chain stays total.  An instantiation can be the negation of an
     in-scope integer, which no copy up to an offset is: passing [f x] where
     [f] negates its argument instantiates the next site with [-a] for the
     ghost [a] of [x].  It lengthens the chain by [|xs|], and the chain is
     copied into every constraint that assumes the site.
   - [selector_constant] (with [Some k] only): the selector is not the
     argument of an [FN] atom but an integer unknown of no argument, kind
     [IntFun] ([add_site_kinds]), so the refinement is [r = c_s] with [s]
     rigid: one integer for the whole problem, which every constraint that
     assumes the site reads, instead of a variable each constraint quantifies
     and the atom [o(s)] ties to one value.  Same hypothesis space and the
     same totality: whatever integer the solver gives [s], [c_s] is defined.
     Why: the atom [o(s)] is an unknown application in the body of every
     constraint that assumes the site, and the joint condensation of the
     clauses' pure parts (run while the definitions of recursive predicates
     are read off) seeds on two copies of it; once [s] is bound that way,
     every atom reading [r] or an in-scope integer is linked to it, and on a
     program that passes a closure of a closure the enumeration of joint
     closures grew to about 100,000 per resolvent, all refused, and the
     constraints were never built.  A constant is a term, not an atom, so
     no seed binds it.  Wherever a step of the pipeline does not know the
     constant and quantifies [s] universally in a constraint, that
     constraint is only stronger (it holds at the solver's value too), so
     the encoding stays sound. *)
let rtype ~config ~selector ?(negations = false) ?(selector_constant = false)
    (dep_args : (Term.t * Sort.t) list) =
  let ints = List.filter dep_args ~f:(fun (_, s) -> Term.is_int_sort s) in
  let pv = Ident.mk_fresh_pvar ~prefix:(Some pvar_prefix) () in
  let r = Rtype.mk_fresh_tvar_with "ghost" in
  let phi =
    match selector with
    | None ->
        Formula.mk_atom
        @@ Atom.mk_pvar_app pv
             (List.map ints ~f:snd @ [ T_int.SInt ])
             (List.map ints ~f:fst @ [ Term.mk_var r T_int.SInt ])
    | Some k ->
        let s =
          Term.mk_var
            (if selector_constant then
               Ident.mk_fresh_tvar ~prefix:(Some selector_const_prefix) ()
             else Rtype.mk_fresh_tvar_with "ghost_sel")
            T_int.SInt
        in
        let offsets =
          0
          :: List.concat_map
               (List.range 1 (max k 0 + 1))
               ~f:(fun d -> [ -d; d ])
        in
        let cands =
          List.concat_map offsets ~f:(fun d ->
              List.map ints ~f:(fun (x, _) ->
                  if d = 0 then x else T_int.mk_add x (T_int.from_int d)))
          @
          if negations then List.map ints ~f:(fun (x, _) -> T_int.mk_neg x)
          else []
        in
        let chain =
          List.foldi (List.rev cands) ~init:(T_int.zero ()) ~f:(fun i acc c ->
              let idx = List.length cands - 1 - i in
              T_bool.ifte (Formula.eq s (T_int.from_int idx)) c acc)
        in
        let defines_r = Formula.eq (Term.mk_var r T_int.SInt) chain in
        if selector_constant then defines_r
        else
          Formula.mk_and
            (Formula.mk_atom @@ Atom.mk_pvar_app pv [ T_int.SInt ] [ s ])
            defines_r
  in
  Rtype.mk_rarrow
    (Rtype.mk_fresh_tvar_with "u")
    (Rtype.simple_val_of_sort ~config
    @@ Datatype.sort_of @@ Datatype.mk_unit_dt ())
    (Rtype.pure_comp_of_val ~config @@ Rtype.mk_rbase T_int.SInt (r, phi))
    (Rtype.mk_fresh_trivial_pred ())

(* [add_site_kinds term cty kind_map]: when [term] is [__coar_ghost], the
   site's unknown in its type [cty] gets kind [FN], or its selector constant
   kind [IntFun]; otherwise [kind_map] unchanged *)
let add_site_kinds term cty kind_map =
  if not (is_inst_term term) then kind_map
  else
    let kind_map =
      Set.fold (Rtype.pvs_of_val cty) ~init:kind_map ~f:(fun kind_map pv ->
          if String.is_prefix ~prefix:pvar_prefix (Ident.name_of_pvar pv) then
            Map.Poly.set kind_map ~key:(Ident.pvar_to_tvar pv) ~data:Kind.FN
          else kind_map)
    in
    Set.fold (Rtype.tvs_of_val cty) ~init:kind_map ~f:(fun kind_map x ->
        if is_selector_const x then
          Map.Poly.set kind_map ~key:x ~data:Kind.IntFun
        else kind_map)
