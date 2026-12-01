open Core
open Common.Ext
open Common.Util
open Common.Combinator

(** First-Order Fixpoint Logic with Theories *)

module Priority = struct
  type t = int

  let lowest = 0
  let let_forall_exists = lowest + 2
  let seq = let_forall_exists + 2
  let ite = seq + 2
  let assign = ite + 2
  let comma = assign + 2
  let imply_iff_xor = comma + 2
  let binary_or = imply_iff_xor + 2
  let binary_and = binary_or + 2
  let eq_neq_lt_leq_gt_geq = binary_and + 2
  let append_power = eq_neq_lt_leq_gt_geq + 2
  let cons = append_power + 2
  let add_sub = cons + 2
  let mul_div_mod = add_sub + 2
  let neg_deref = mul_div_mod + 2
  let fun_app = neg_deref + 2
  let bracket = fun_app + 2
  let highest = bracket + 2

  let add_paren outer_priority inner_priority inner_str =
    if outer_priority > inner_priority then String.paren inner_str
    else inner_str
end

module Sort = struct
  type t = ..
  and e = ..
  and o = ..

  type c = { op_sig : o; val_type : t; cont_eff : e }
  type t += SVar of Ident.svar | SArrow of t * c | SPoly of Ident.svar_set * t
  type e += EVar of Ident.evar | Pure | Eff of c * c

  type o +=
    | OpSig of
        (string, t) ALMap.t
        * Ident.rvar option (* Some r: open / None: closed *)

  (** Construction *)
  let empty_closed_opsig = OpSig (ALMap.empty, None)

  let mk_empty_open_opsig_from_rvar rv = OpSig (ALMap.empty, Some rv)

  let mk_fresh_empty_open_opsig () =
    OpSig (ALMap.empty, Some (Ident.mk_fresh_rvar ()))

  let mk_cont_eff c1 c2 = Eff (c1, c2)
  let mk_fresh_evar () = EVar (Ident.mk_fresh_evar ())
  let mk_fresh_svar () = SVar (Ident.mk_fresh_svar ())

  let mk_fresh_triple_from_sort sort =
    {
      op_sig = mk_fresh_empty_open_opsig ();
      val_type = sort;
      cont_eff = mk_fresh_evar ();
    }

  let mk_fresh_triple () = mk_fresh_triple_from_sort @@ mk_fresh_svar ()

  let mk_fresh_pure_triple_from_sort sort =
    { op_sig = mk_fresh_empty_open_opsig (); val_type = sort; cont_eff = Pure }

  let mk_fresh_pure_triple () =
    mk_fresh_pure_triple_from_sort @@ mk_fresh_svar ()

  let mk_triple_from_sort sort =
    { op_sig = empty_closed_opsig; val_type = sort; cont_eff = Pure }

  let mk_arrow ?(opsig = empty_closed_opsig) ?(cont = Pure) s1 s2 =
    SArrow (s1, { op_sig = opsig; val_type = s2; cont_eff = cont })

  let rec mk_eff_fun ?(opsig = empty_closed_opsig) ?(opsigs = None)
      ?(cont = Pure) ?(conts = None) sargs sret =
    match sargs with
    | [] -> sret
    | s :: ss ->
        {
          op_sig = opsig;
          val_type =
            SArrow
              ( s,
                match (opsigs, conts) with
                | Some (o :: os), Some (c :: cs) ->
                    mk_eff_fun ~opsig:o ~opsigs:(Some os) ~cont:c
                      ~conts:(Some cs) ss sret
                | Some (o :: os), None ->
                    mk_eff_fun ~opsig:o ~opsigs:(Some os) ss sret
                | None, Some (c :: cs) ->
                    mk_eff_fun ~cont:c ~conts:(Some cs) ss sret
                | _ -> mk_eff_fun ss sret );
          cont_eff = cont;
        }

  let rec mk_fun = function
    | [ s ] -> s
    | s :: ss -> mk_arrow s (mk_fun ss)
    | _ -> assert false

  let rec of_args_ret_pure args ret =
    match args with
    | [] -> ret
    | hd :: tl ->
        SArrow (hd, mk_fresh_pure_triple_from_sort @@ of_args_ret_pure tl ret)

  let rec of_args_ret ?opsig sargs sret =
    match sargs with
    | [] -> ([], [], sret)
    | sarg :: sargs' ->
        let evar = mk_fresh_evar () in
        let ovar =
          match opsig with
          | Some opsig -> opsig
          | None -> mk_fresh_empty_open_opsig ()
        in
        let ovars, evars, sret' = of_args_ret ?opsig sargs' sret in
        ( ovar :: ovars,
          evar :: evars,
          SArrow (sarg, { op_sig = ovar; val_type = sret'; cont_eff = evar }) )

  let mk_poly svs s = if Set.is_empty svs then s else SPoly (svs, s)

  (** Observation *)
  let is_open_opsig = function OpSig (_, Some _) -> true | _ -> false

  let is_closed_opsig = function OpSig (_, None) -> true | _ -> false

  let is_empty_opsig = function
    | OpSig (map, _) -> ALMap.is_empty map
    | _ -> false

  let is_empty_open_opsig = function
    | OpSig (map, Some _) -> ALMap.is_empty map
    | _ -> false

  let is_empty_closed_opsig = function
    | OpSig (map, None) -> ALMap.is_empty map
    | _ -> false

  let is_pure = function Pure -> true | _ -> false
  let is_eff = function Eff _ -> true | _ -> false
  let is_evar = function EVar _ -> true | _ -> false
  let is_svar = function SVar _ -> true | _ -> false
  let is_arrow = function SArrow _ -> true | _ -> false
  let is_poly = function SPoly _ -> true | _ -> false
  let is_pure_triple c = is_pure c.cont_eff && is_empty_opsig c.op_sig
  let let_eff = function Eff (c1, c2) -> (c1, c2) | _ -> assert false
  let let_evar = function EVar ev -> ev | _ -> assert false

  let rec arity_of = function
    | SArrow (_, c) -> 1 + arity_of c.val_type
    | _ -> 0 (* assert false*)

  let rec ret_of = function SArrow (_, c) -> ret_of c.val_type | sort -> sort

  let rec ret_of_comp c =
    match c.val_type with SArrow (_, c) -> ret_of_comp c | _ -> c

  let rec args_of = function
    | SArrow (s, c) -> s :: args_of c.val_type
    | _ -> []

  let rec args_ret_of = function
    | SArrow (s, c) ->
        let args, ret = args_ret_of c.val_type in
        (s :: args, ret)
    | s -> ([], s)

  let rec args_ret_of_comp c =
    match c.val_type with
    | SArrow (s, c) ->
        let args, ret = args_ret_of_comp c in
        (s :: args, ret)
    | _ -> ([], c)

  let rec mono_type_of = function SPoly (_, s) -> mono_type_of s | s -> s

  let rec poly_env_of = function
    | SPoly (svs, s) -> Set.union svs (poly_env_of s)
    | _ -> Set.Poly.empty

  let rec pure_sort_of = function
    | SVar svar -> SVar svar
    | SArrow (s, c) -> mk_arrow (pure_sort_of s) (pure_sort_of c.val_type)
    | SPoly (svs, s) -> mk_poly svs (pure_sort_of s)
    | s -> s

  let rec num_conts = function
    | EVar _ | Pure -> 0
    | Eff (_, c) -> 1 + num_conts c.cont_eff
    | _ -> failwith "num_conts"
end

type sort_bind = Ident.tvar * Sort.t
type sort_env_set = sort_bind Set.Poly.t
type sort_env_list = sort_bind list
type sort_env_map = (Ident.tvar, Sort.t) Map.Poly.t
type pred_bind = Ident.pvar * Sort.t list
type pred_sort_env_set = pred_bind Set.Poly.t
type pred_sort_env_list = pred_bind list
type pred_sort_env_map = (Ident.pvar, Sort.t list) Map.Poly.t

let str_of_pred_sort_env_set str_of_sort penv =
  String.concat_map_set ~sep:", " penv ~f:(fun (pvar, sorts) ->
      sprintf "(%s:%s)" (Ident.name_of_pvar pvar)
      @@ String.concat_map_list ~sep:" -> " ~f:str_of_sort sorts)

type sort_subst = (Ident.svar, Sort.t) Map.Poly.t
type eff_subst = (Ident.evar, Sort.e) Map.Poly.t
type opsig_subst = (Ident.rvar, Sort.o) Map.Poly.t

(* The start of the [Failure] message by which [Term.subst_opsigs_opsig]
   reports an operation that a row would list with two different signatures,
   so that a caller can tell that failure from others. *)
let row_conflict_prefix = "row signature conflict: "

let str_of_sort_env_list str_of_sort senv =
  String.concat_map_list ~sep:" " senv ~f:(fun (tvar, sort) ->
      sprintf "(%s:%s)" (Ident.name_of_tvar tvar) (str_of_sort sort))

let str_of_sort_env_map str_of_sort senv =
  String.concat_map_list ~sep:" " (Map.Poly.to_alist senv)
    ~f:(fun (tvar, sort) ->
      sprintf "(%s:%s)" (Ident.name_of_tvar tvar) (str_of_sort sort))

let str_of_sort_subst str_of_sort sub =
  String.concat_map_list ~sep:", " (Map.Poly.to_alist sub)
    ~f:(fun (svar, sort) ->
      String.paren
      @@ sprintf "%s |-> %s" (Ident.name_of_svar svar) (str_of_sort sort))

(* Adds one binding and re-composes the whole substitution, so the result stays
   idempotent and a single substitution pass resolves everything.  Sort
   unification used to call this per binding and was quadratic because of it --
   reading a 64 KB quantified-SMT file spent 82% of its time here -- and now
   keeps its bindings uncomposed and resolves them with path compression
   instead, composing once at the end.  Nothing calls this today; if you reach
   for it in a loop, that is the cost you are buying. *)
let update_sort_subst subst_sorts_sort smap svar sort =
  Map.Poly.add_exn ~key:svar ~data:sort
    (Map.Poly.map smap ~f:(subst_sorts_sort (Map.Poly.singleton svar sort)))

(* With [taken], each name is [Ident.mk_fresh_tvar_avoiding]'s draw instead of
   [Ident.mk_fresh_tvar]'s: the same name and counter advance where [taken]
   does not hold of the first draw, another draw where it does. *)
let mk_fresh_sort_env_list ?(prefix = None) ?taken sorts =
  let fresh =
    match taken with
    | None -> fun () -> Ident.mk_fresh_tvar ~prefix ()
    | Some taken ->
        let prefix = Option.value prefix ~default:Ident.default_tvar_prefix in
        fun () -> Ident.mk_fresh_tvar_avoiding ~prefix ~taken ()
  in
  List.map sorts ~f:(fun sort -> (fresh (), sort))

let mk_fresh_sort_env_list_norm next = List.map ~f:(fun sort -> (next (), sort))

(* val sort_env_list_of_sorts: ?pre:string -> Sort.t list -> sort_env_list *)
let sort_env_list_of_sorts ?(pre = "") ?(start = 0) sorts =
  let param_ident_count = ref start in
  let mk_param_ident () =
    incr param_ident_count;
    Ident.Tvar (pre ^ "x" ^ string_of_int !param_ident_count)
  in
  List.map sorts ~f:(fun sort -> (mk_param_ident (), sort))

(* val ren_of_sort_env_list : sort_env_list -> sort_env_list -> Ident.tvar_map *)
let ren_of_sort_env_list senv1 senv2 =
  Map.Poly.of_alist_exn
  @@ List.map2_exn senv1 senv2 ~f:(fun (x1, _) (x2, _) -> (x1, x2))

(*val refresh_sort_env_list : sort_env_list -> sort_env_list * Ident.tvar_map*)
let refresh_sort_env_list ?(prefix = None) ?taken senv =
  let senv' = mk_fresh_sort_env_list ~prefix ?taken @@ List.map ~f:snd senv in
  let rename = ren_of_sort_env_list senv senv' in
  (senv', rename)

let refresh_sort_env_list_norm next senv =
  let senv' = mk_fresh_sort_env_list_norm next @@ List.map ~f:snd senv in
  let rename = ren_of_sort_env_list senv senv' in
  (senv', rename)

(*val normalize_sort_env_list : sort_env_list -> sort_env_list * Ident.tvar_map*)
let normalize_sort_env_list senv =
  let senv' = sort_env_list_of_sorts @@ List.map ~f:snd senv in
  let rename = ren_of_sort_env_list senv senv' in
  (senv', rename)

type info = ..
type info += Dummy
type fun_sym = ..
type fun_sym += FunCall of string | FVar of Ident.tvar * Sort.t list * Sort.t
type pred_sym = ..

(* Installed after [FunEnv] is defined.  Production classification then
   derives directly from the current immutable function environment, rather
   than retaining a second mutable index with a different lifetime. *)
let defined_fvar_lookup : (Ident.tvar -> bool) Atomic.t =
  Atomic.make (fun _ -> false)

(* A small explicit overlay is used by structural tests that need to classify
   a synthetic head without constructing a recursive definition.  Immutable
   snapshots keep those tests safe when domains run concurrently. *)
let defined_fvar_overrides : Ident.tvar Set.Poly.t Atomic.t =
  Atomic.make Set.Poly.empty

let defined_fvars_version = Atomic.make 0 (* global-ok: generation of the process-global immutable function environment *)

let is_defined_fvar x =
  Atomic.get defined_fvar_lookup x
  || Set.mem (Atomic.get defined_fvar_overrides) x

let defined_fvars_generation () = Atomic.get defined_fvars_version

let rec add_defined_fvar x =
  let old = Atomic.get defined_fvar_overrides in
  let updated = Set.add old x in
  if phys_equal old updated then ()
  else if Atomic.compare_and_set defined_fvar_overrides old updated then
    Atomic.incr defined_fvars_version
  else add_defined_fvar x

let rec remove_defined_fvar x =
  let old = Atomic.get defined_fvar_overrides in
  let updated = Set.remove old x in
  if phys_equal old updated then ()
  else if Atomic.compare_and_set defined_fvar_overrides old updated then
    Atomic.incr defined_fvars_version
  else remove_defined_fvar x

(* With this on, a linear template over parameters some of which are
   bit-vectors reads each bit-vector by its unsigned integer value and is
   linear over the integers: [c0 + sum ci * ubv_to_int xi >= 0] with integer
   coefficients, rather than the signed reading of a wrapping product,
   [bv_to_sint (int_to_bv ci * xi)].  Both are hypothesis spaces, so a
   candidate drawn from either is checked like any other and soundness is not
   at stake.  What differs is the synthesis query: the default encoding puts
   [int_to_bv] around every unknown coefficient, a mix of integer and
   bit-vector reasoning that Z3 5.1.0 takes seconds on per question even when
   every example is ground (7 s for a five-assertion query), while the
   unsigned reading leaves an integer-linear question once the examples'
   words are numerals.  A machine word that counts (an index, a loop bound) is
   also described by an integer-linear fact over its unsigned value, which the
   wrapping product does not state.

   It acts only on a template whose parameters already mix bit-vectors with
   integers or reals, whose numeric sort is [Int] (or [Real]) either way: the
   switch changes how each word enters that template, never the template's
   sort.  A template over bit-vector parameters alone keeps its bit-vector sort
   and is a pure bit-vector question, with no [int_to_bv] around a coefficient
   for the unsigned reading to remove.  Reading such a template over the
   integers instead turned each of its questions into a mix of [ubv_to_int]
   and bit-vector atoms: ranking functions of bit-vector transition systems
   whose guards compare words signedly, found in under a second over the
   bit-vector sort, were no longer found within ten minutes.  A configured
   solver installs the value in inherited domain-local storage; the atomic
   remains the direct-caller fallback. *)
let bv_unsigned_linear_templates = Atomic.make false
let set_bv_unsigned_linear_templates b = Atomic.set bv_unsigned_linear_templates b

let bv_unsigned_linear_templates_key : bool option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let configured_bv_unsigned_linear_templates () =
  Domain.DLS.get bv_unsigned_linear_templates_key

let bv_unsigned_linear_templates_enabled () =
  Option.value (configured_bv_unsigned_linear_templates ())
    ~default:(Atomic.get bv_unsigned_linear_templates)

let with_bv_unsigned_linear_templates enabled f =
  let saved = configured_bv_unsigned_linear_templates () in
  Domain.DLS.set bv_unsigned_linear_templates_key (Some enabled);
  Common.Timer.protect
    ~finally:(fun () -> Domain.DLS.set bv_unsigned_linear_templates_key saved)
    f

(* [sort_keys_meet k1 k2]: whether the sorts whose [Datatype.structural_sort_key]s
   are [k1] and [k2] may be one sort, i.e. are equal up to their sort variables.
   A sort variable meets every sort.  Sort variables are what the SMT-LIB reader
   leaves before its whole-formula type inference: a [let] whose definition is
   built from generic numerals ([(ite c 0 1)]) is bound at a sort variable, while
   an occurrence of the same name under an arithmetic operator has already been
   ranked [Int].  Comparing the two keys for equality took them for two
   independent names; the occurrence was left unrenamed while its binder was
   renamed, so it became a free -- universally quantified -- variable, and a
   satisfiable Horn clause set was answered [unsat].
   Guarantees: reflexive and symmetric; on two sorts without sort variables it
   is the equality of their keys.  It is not transitive, so it is a test of
   compatibility, not an equivalence to key a map by. *)
let rec sort_keys_meet k1 k2 =
  match (k1, k2) with
  | Sexp.List [ Sexp.Atom "var"; Sexp.Atom _ ], _
  | _, Sexp.List [ Sexp.Atom "var"; Sexp.Atom _ ] ->
      true
  | Sexp.Atom a1, Sexp.Atom a2 -> String.equal a1 a2
  | Sexp.List l1, Sexp.List l2 -> (
      match List.zip l1 l2 with
      | Ok pairs -> List.for_all pairs ~f:(fun (a, b) -> sort_keys_meet a b)
      | Unequal_lengths -> false)
  | _ -> false

(* Let alpha conversion tracks structural sort domains separately from a
   legacy caller's unrestricted name map.

   [typed_let_names] maps a source name to the binders of that name in scope,
   innermost first, each with the structural key of its sort and the name it is
   renamed to; an entry renaming a name to itself is a binder (a quantifier, an
   array lambda) that masks the outer ones.  An occurrence of [x] at sort key
   [d] refers to the innermost entry of [x] whose key meets [d]
   ([sort_keys_meet]): with every sort known that is the entry of exactly [d],
   so binders of one name at different sorts (an Int binder and a Boolean
   alias, a callable head) stay independent; with a sort variable on either
   side the sorts cannot be told apart yet, and the innermost binder of the
   name is the one SMT-LIB's scoping by name gives.
   Invariant: no list is empty, and no list holds two entries with equal keys
   (the inner one replaces the outer). *)
type let_alpha_context = {
  legacy_let_names : Ident.tvar_map;
  typed_let_names : (Ident.tvar, (Sexp.t * Ident.tvar) list) Map.Poly.t;
}

let empty_let_alpha_context = {
  legacy_let_names = Map.Poly.empty;
  typed_let_names = Map.Poly.empty;
}

let let_alpha_context map =
  if Map.Poly.is_empty map then empty_let_alpha_context
  else { empty_let_alpha_context with legacy_let_names = map }

(* the name the innermost typed binder of [x] whose sort meets [domain] gives
   [x], if there is one *)
let let_alpha_lookup_typed ctx x domain =
  Option.bind (Map.Poly.find ctx.typed_let_names x) ~f:(fun entries ->
      Option.map ~f:snd
      @@ List.find entries ~f:(fun (d, _) -> sort_keys_meet d domain))

let let_alpha_lookup ctx x domain =
  match let_alpha_lookup_typed ctx x domain with
  | Some renamed -> renamed
  | None -> Option.value (Map.Poly.find ctx.legacy_let_names x) ~default:x

(* [ctx] under one more binder of [x] at [domain] renaming it to [renamed] *)
let let_alpha_push ctx x domain renamed =
  let entries =
    Option.value (Map.Poly.find ctx.typed_let_names x) ~default:[]
  in
  let entries =
    (domain, renamed)
    :: List.filter entries ~f:(fun (d, _) -> not (Sexp.equal d domain))
  in
  {
    legacy_let_names = Map.Poly.remove ctx.legacy_let_names x;
    typed_let_names = Map.Poly.set ctx.typed_let_names ~key:x ~data:entries;
  }

(* [ctx] under a binder of [x] at [domain] that is not renamed: it hides the
   legacy entry of [x] and every typed entry whose sort meets [domain].  The
   context is returned unchanged when there is nothing to hide, so that the
   ordinary binder leaves the memo key of the passes alone. *)
let let_alpha_mask ctx x domain =
  let legacy = Map.Poly.mem ctx.legacy_let_names x in
  let typed = Option.is_some (let_alpha_lookup_typed ctx x domain) in
  if (not legacy) && not typed then ctx
  else if not typed then
    let legacy_let_names = Map.Poly.remove ctx.legacy_let_names x in
    if Map.Poly.is_empty legacy_let_names
       && Map.Poly.is_empty ctx.typed_let_names
    then empty_let_alpha_context
    else { ctx with legacy_let_names }
  else let_alpha_push ctx x domain x

let let_alpha_add ctx x domain renamed = let_alpha_push ctx x domain renamed

(* every name [ctx] renames from or to *)
let let_alpha_context_names ctx =
  Set.Poly.union_list
    [ Map.key_set ctx.legacy_let_names;
      Set.Poly.of_list (Map.Poly.data ctx.legacy_let_names);
      Map.key_set ctx.typed_let_names;
      Set.Poly.of_list
        (List.concat_map (Map.Poly.data ctx.typed_let_names)
           ~f:(List.map ~f:snd)) ]

(* Alpha conversion must keep clear of names already written in its input and
   of the enclosing context, as well as earlier generated names: a fresh name
   that happens to equal a source name is captured by it.

   [names] is the exact set to avoid besides the context's names (the binder
   and the names written in its definition and body); it is forced only for a
   candidate in [spelled], which must contain every name [names] and the
   context's names can hold except names drawn by this pass: the names written
   in the pass's input with the names of the context it was called with (a
   context only gains the input's binders as keys and this pass's draws as
   values). A candidate outside [spelled] is therefore free, and the draws are
   the ones the exact set gives. Computing [names] at every binder walks the
   whole body, so a chain of n [let]s costs n^2; the test against [spelled] is
   a lookup. The pass's own draws need no test: every candidate is a new value
   of the process-wide counter under the default prefix, so it differs from
   each name drawn before it. *)
let fresh_scoped_let_binder ?spelled ctx (names : Ident.tvar Set.Poly.t Lazy.t)
    =
  let exact = lazy (Set.union (Lazy.force names) (let_alpha_context_names ctx)) in
  let taken v =
    match spelled with
    | Some spelled when not (Set.mem (Lazy.force spelled) v) -> false
    | _ ->
        Common.PhaseTime.event "alpha-rename-exact-test";
        Set.mem (Lazy.force exact) v
  in
  Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix ~taken ()

(* the [spelled] of [fresh_scoped_let_binder] for an input whose written names
   are [names], renamed under [ctx] *)
let spelled_for_alpha_rename ctx names =
  Set.union names (let_alpha_context_names ctx)

module Type = struct
  module type TermType = sig
    type atom
    type formula
    type termSubst
    type predSubst
    type funcSubst
    type dtenv

    (* [private]: the constructors may be matched on anywhere but applied only
       inside [Term] itself, so every term built outside it goes through one of
       the [mk_*] functions below.  That is what makes an invariant on terms
       enforceable rather than conventional -- interning them, or giving every
       node a cached hash, is one function to change instead of a search of the
       tree for construction sites that no compiler reports. *)
    type t = private
      | Var of Ident.tvar * Sort.t * info
      | FunApp of fun_sym * t list * info
      | LetTerm of Ident.tvar * Sort.t * t * t * info

    (** Sorts *)

    val pred_to_sort_bind : pred_bind -> sort_bind
    val pred_to_sort_env : pred_sort_env_set -> sort_env_set
    val pred_to_sort_env_map : pred_sort_env_map -> sort_env_map
    val is_bool_sort : Sort.t -> bool
    val is_int_sort : Sort.t -> bool
    val is_int_ref_sort : Sort.t -> bool
    val is_real_sort : Sort.t -> bool
    val is_bv_sort : Sort.t -> bool
    val is_ir_sort : Sort.t -> bool
    val is_irb_sort : Sort.t -> bool
    val is_tuple_sort : Sort.t -> bool
    val is_dt_sort : Sort.t -> bool
    val is_array_sort : Sort.t -> bool
    val is_string_sort : Sort.t -> bool
    val is_regex_sort : Sort.t -> bool
    val occurs : Ident.svar -> Sort.t -> bool
    val occurs_cont : Ident.svar -> Sort.e -> bool
    val occurs_opsig : Ident.svar -> Sort.o -> bool
    val str_of_triple : Sort.c -> string
    val str_of_sort : Sort.t -> string
    val str_of_cont : Sort.e -> string
    val str_of_opsig : Sort.o -> string
    val short_name_of_sort : Sort.t -> string
    val sorts_of_sort : Sort.t -> Sort.t Set.Poly.t
    val svs_of_cont : Sort.e -> Ident.svar_set
    val svs_of_sort : Sort.t -> Ident.svar_set
    val svs_of_opsig : Sort.o -> Ident.svar_set
    val svs_of_triple : Sort.c -> Ident.svar_set
    val polar_svs_of_cont : pos:bool -> Sort.e -> Ident.svar_set
    val polar_svs_of_sort : pos:bool -> Sort.t -> Ident.svar_set
    val polar_svs_of_opsig : pos:bool -> Sort.o -> Ident.svar_set
    val polar_svs_of_triple : pos:bool -> Sort.c -> Ident.svar_set
    val evs_of_cont : Sort.e -> Ident.evar_set
    val evs_of_sort : Sort.t -> Ident.evar_set
    val evs_of_opsig : Sort.o -> Ident.evar_set
    val evs_of_triple : Sort.c -> Ident.evar_set
    val polar_evs_of_cont : pos:bool -> Sort.e -> Ident.evar_set
    val polar_evs_of_sort : pos:bool -> Sort.t -> Ident.evar_set
    val polar_evs_of_opsig : pos:bool -> Sort.o -> Ident.evar_set
    val polar_evs_of_triple : pos:bool -> Sort.c -> Ident.evar_set
    val rvs_of_cont : Sort.e -> Ident.rvar_set
    val rvs_of_sort : Sort.t -> Ident.rvar_set
    val rvs_of_opsig : Sort.o -> Ident.rvar_set
    val rvs_of_triple : Sort.c -> Ident.rvar_set
    val polar_rvs_of_cont : pos:bool -> Sort.e -> Ident.rvar_set
    val polar_rvs_of_sort : pos:bool -> Sort.t -> Ident.rvar_set
    val polar_rvs_of_opsig : pos:bool -> Sort.o -> Ident.rvar_set
    val polar_rvs_of_triple : pos:bool -> Sort.c -> Ident.rvar_set
    val subst_sorts_sort : sort_subst -> Sort.t -> Sort.t
    val sort_reaches_key : sort_subst -> Sort.t -> bool
    val subst_sorts_cont : sort_subst -> Sort.e -> Sort.e
    val subst_sorts_opsig : sort_subst -> Sort.o -> Sort.o
    val subst_sorts_triple : sort_subst -> Sort.c -> Sort.c
    val subst_conts_sort : eff_subst -> Sort.t -> Sort.t
    val subst_conts_cont : eff_subst -> Sort.e -> Sort.e
    val subst_conts_opsig : eff_subst -> Sort.o -> Sort.o
    val subst_opsigs_sort : opsig_subst -> Sort.t -> Sort.t
    val subst_opsigs_cont : opsig_subst -> Sort.e -> Sort.e
    val subst_opsigs_opsig : opsig_subst -> Sort.o -> Sort.o
    val subst_sort : opsig_subst * sort_subst * eff_subst -> Sort.t -> Sort.t
    val subst_cont : opsig_subst * sort_subst * eff_subst -> Sort.e -> Sort.e
    val subst_opsig : opsig_subst * sort_subst * eff_subst -> Sort.o -> Sort.o
    val subst_triple : opsig_subst * sort_subst * eff_subst -> Sort.c -> Sort.c
    val subst_all : opsig_subst * sort_subst * eff_subst -> t -> t
    val fresh_conts_sort : Sort.t -> Sort.t
    val fresh_rvs_sort : Sort.t -> Sort.t
    val fresh_rvs_cont : Sort.e -> Sort.e
    val fresh_rvs_opsig : Sort.o -> Sort.o

    val pat_match_sort :
      Sort.t -> Sort.t -> opsig_subst * sort_subst * eff_subst

    val equal_sort : Sort.t -> Sort.t -> bool

    val pat_match_cont :
      Sort.e -> Sort.e -> opsig_subst * sort_subst * eff_subst

    val pat_match_opsig :
      Sort.o -> Sort.o -> opsig_subst * sort_subst * eff_subst

    (** Construction *)

    val mk_var : ?info:info -> Ident.tvar -> Sort.t -> t
    val mk_fresh_var : Sort.t -> t
    val mk_fsym_app : ?info:info -> fun_sym -> t list -> t

    val mk_fvar_app :
      ?info:info -> Ident.tvar -> Sort.t list -> Sort.t -> t list -> t

    val fvar_app_of_senv :
      ?info:info -> Ident.tvar -> sort_env_list -> Sort.t -> t

    val mk_let_term : ?info:info -> Ident.tvar -> Sort.t -> t -> t -> t
    val mk_dummy : Sort.t -> t
    val of_value : dtenv -> Value.t -> t
    val of_sort_env : sort_env_list -> t list

    (** Destruction *)

    val let_var : t -> sort_bind * info
    val tvar_of : t -> Ident.tvar
    val let_app : t -> fun_sym * t list * info
    val let_fvar_app : t -> Ident.tvar * Sort.t list * Sort.t * t list * info
    val let_funcall : t -> string * t list * info
    val let_let_term : t -> Ident.tvar * Sort.t * t * t * info

    (** Function Symbols *)

    val is_fvar_sym : fun_sym -> bool
    val str_of_funsym : ?c_style:bool -> fun_sym -> string
    val rename_fun_sym : Ident.tvar_map -> fun_sym -> fun_sym
    val subst_fun_sym : (t -> string) -> termSubst -> fun_sym -> fun_sym
    val subst_sorts_fun_sym : sort_subst -> fun_sym -> fun_sym
    val subst_conts_fun_sym : eff_subst -> fun_sym -> fun_sym
    val subst_opsigs_fun_sym : opsig_subst -> fun_sym -> fun_sym
    val negate_fsym : fun_sym -> fun_sym

    (** Morphism *)

    val fold :
      f:
        < fvar : Ident.tvar -> Sort.t -> 'a
        ; fapp : fun_sym -> 'a list -> 'a
        ; flet : Ident.tvar -> Sort.t -> 'a -> 'a -> 'a > ->
      t ->
      'a

    val map_term : bool -> f:(t -> t) -> t -> t
    val map_term_no_binders : f:(t -> t) -> t -> t
    val iter_term : f:(t -> unit) -> t -> unit
    val map_atom : f:(atom -> formula) -> t -> t
    val map_atom_polarity : f:(bool -> atom -> formula) -> t -> bool -> t
    val iter_atom : f:(atom -> unit) -> t -> unit

    (** Printing *)

    val str_of : ?priority:Priority.t -> ?c_style:bool -> t -> string

    (** Observation *)

    val is_var : t -> bool
    val is_app : t -> bool
    val is_fvar_app : t -> bool
    val is_funcall : t -> bool
    val is_let_term : t -> bool
    val is_compound : t -> bool
    val is_pathexp : t -> bool
    val is_uninterpreted_term : t -> bool
    val is_let_free : t -> bool
    val is_quantifier_free : t -> bool
    val is_fun_quantifier_free : t -> bool
    val tvs_of : t -> Ident.tvar_set
    val pvs_of : t -> Ident.pvar_set
    val fvs_of : t -> Ident.tvar_set
    val svs_of : t -> Ident.svar_set
    val term_sort_env_of :
      ?keep:(Ident.tvar -> bool) -> ?bvs:Ident.tvar_set -> t -> sort_env_set
    val pred_sort_env_of : ?bpvs:Ident.pvar_set -> t -> pred_sort_env_set
    val sort_env_of : ?bpvs:Ident.pvar_set -> t -> sort_env_set
    val value_of : t -> Value.t
    val param_witness : (t -> Value.t) -> Sort.t -> Value.t
    val funsyms_of : t -> fun_sym Set.Poly.t
    val predsyms_of : t -> pred_sym Set.Poly.t
    val fvar_apps_of : t -> t Set.Poly.t
    val number_of_quantifiers : t -> int
    val pathexps_of : ?bvs:Ident.tvar_set -> t -> t Set.Poly.t
    val filtered_terms_of : f:(t -> bool) -> t -> t Set.Poly.t
    val atoms_of : ?pos:bool -> t -> atom Set.Poly.t * atom Set.Poly.t
    val body_of_let : t -> t

    val number_of_pvar_apps :
      ?ex:(Ident.tvar, int) Map.Poly.t -> bool -> t -> int

    val ast_size : t -> int
    val expanded_size : t -> int
    val expanded_size_under : (Ident.tvar, int * int) Map.Poly.t -> t -> int

    val expansion_sizes :
      (Ident.tvar, int * int) Map.Poly.t -> t -> int * int

    val occur_times :
      ?map:(Ident.tvar, int) Map.Poly.t -> Ident.tvar -> t -> int

    val sort_of : t -> Sort.t
    val div_rem_of : t -> (t * t) Set.Poly.t
    val div_rem_mode_of : t -> (Value.modulo * t * t) Set.Poly.t

    (** Substitution *)

    val rename : Ident.tvar_map -> t -> t
    val rename_pvars : Ident.pvar_map -> t -> t
    val sorted_pvar_renaming_for_bool_scope :
      Ident.pvar_map -> (Ident.tvar * Sort.t) list -> pred_sort_env_set ->
      (string * Sort.t list, Ident.pvar) Map.Poly.t

    val rename_sorted_pvars :
      (string * Sort.t list, Ident.pvar) Map.Poly.t -> t -> t

    val alpha_rename_let :
      ?spelled:Ident.tvar_set Lazy.t -> ?map:Ident.tvar_map -> t -> t

    val alpha_rename_let_scoped :
      ?spelled:Ident.tvar_set Lazy.t -> let_alpha_context -> t -> t
    val replace_let_formula_body : formula -> t -> t
    val replace_let_body : t -> t -> t
    val range_fvs : termSubst -> Ident.tvar_set Lazy.t
    val subst : termSubst -> t -> t
    val subst_rfvs : Ident.tvar_set Lazy.t -> termSubst -> t -> t
    val subst_preds : predSubst -> t -> t
    val subst_neg : Ident.pvar -> t -> t
    val subst_negs : Ident.pvar_set -> t -> t
    val complement_bound_nullaries : Ident.pvar_set -> sort_env_list -> Ident.pvar_set
    val subst_negs_scoped : Ident.pvar_set -> Ident.pvar_set -> t -> t
    val scope_pred_subst :
      predSubst -> (Ident.tvar * Sort.t) list -> t ->
      (Ident.tvar * Sort.t) list * t * predSubst
    val scope_func_subst :
      funcSubst -> (Ident.tvar * Sort.t) list -> t ->
      (Ident.tvar * Sort.t) list * t * funcSubst
    val subst_funcs : funcSubst -> t -> t
    val subst_sorts : sort_subst -> t -> t
    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val aconv_tvar : ?prefix:string option -> t -> t
    val aconv_tvar_norm : (unit -> Ident.tvar) -> t -> t
    val aconv_pvar : t -> t

    (** Observation *)

    val let_env_of : ?map:termSubst -> t -> termSubst
    val let_sort_env_of : ?map:sort_env_map -> t -> sort_env_map
    val has_no_let : t -> bool

    (** Construction *)

    val insert_let_term : Ident.tvar -> Sort.t -> t -> info -> t -> t

    (** Transformation *)

    val elim_neq : t -> t
    val elim_ite : t -> (formula * t) list
    val elim_min_max : int -> t -> t
    val ite_of_min_max_on : Ident.tvar_set -> t -> t
    val elim_min_max_list : t -> t list
    val elim_pvars : Ident.tvar_set -> t -> t
    val scope_let_defs :
      termSubst -> Ident.tvar * Sort.t -> t -> (Ident.tvar * Sort.t) * t * termSubst
    val elim_let_with_unknowns : ?map:termSubst -> Ident.tvar_set -> t -> t
    val elim_let : ?map:termSubst -> t -> t
    val instantiate_div0_mod0 : t -> t
    val extend_pred_params : Ident.pvar -> sort_env_list -> t -> t
    val replace_div_mod :
      (Value.modulo * t * t, Ident.tvar * Ident.tvar) Map.Poly.t -> t -> t
    val complete_psort : pred_sort_env_map -> t -> t
    val complete_tsort : termSubst -> t -> t

    (** Total syntactic equality.  Sort-bearing nodes compare their sorts by
        structural sort keys, so an [SPoly] never exposes its [Set.Poly]
        comparator closure to polymorphic equality. *)
    val equal : t -> t -> bool

    (** Unification and Pattern Matching *)

    val unify : Ident.tvar_set -> t -> t -> termSubst option
    val pattern_match : Ident.tvar_set -> t -> t -> termSubst option
  end

  module type PredicateType = sig
    (** The kind of a muCLP equation.  [MuOrNu] is not a third fixpoint: it
        marks an equation whose least and greatest readings give the same
        solution.  A producer may use it for [X_i] only when every cycle of the
        dependency graph through [X_i] passes an earlier equation of kind [Mu]
        or [Nu] (a cut point), so that [X_i] never decides the parity of an
        infinite unfolding; nothing checks this, and a consumer may read it as
        either kind (the reductions read it as [Nu]).  It has no concrete
        syntax. *)
    type fixpoint = Mu | Nu | MuOrNu
    type formula
    type formula_def
    type term
    type t = Var of pred_bind | Psym of pred_sym | Fixpoint of formula_def

    (** Construction *)

    val mk_var : Ident.pvar -> Sort.t list -> t
    val mk_psym : pred_sym -> t
    val mk_fix : fixpoint -> Ident.pvar -> sort_env_list -> formula -> t

    (** Destruction *)

    val let_var : t -> pred_bind
    val let_psym : t -> pred_sym
    val let_fix : t -> formula_def

    (** Fixpoint Operators *)

    val str_of_fop : fixpoint -> string
    val flip_fop : fixpoint -> fixpoint

    (** Predicate Symbols *)

    val is_flippable_psym : pred_sym -> bool
    val is_negatable_psym : pred_sym -> bool
    val is_included_psym : pred_sym -> pred_sym -> bool
    val flip_psym : pred_sym -> pred_sym
    val negate_psym : pred_sym -> pred_sym
    val str_of_psym : ?c_style:bool -> pred_sym -> string

    (** Total equality on predicate heads supported by matching. *)
    val equal : t -> t -> bool

    (** Printing *)

    val str_of : ?c_style:bool -> t -> string

    (** Observation *)

    val is_var : t -> bool
    val is_psym : t -> bool
    val is_fix : t -> bool
    val is_infix_psym : pred_sym -> bool
    val tvs_of : t -> Ident.tvar_set
    val pvs_of : t -> Ident.pvar_set
    val fvs_of : t -> Ident.tvar_set
    val svs_of : t -> Ident.svar_set
    val term_sort_env_of :
      ?keep:(Ident.tvar -> bool) -> ?bvs:Ident.tvar_set -> t -> sort_env_set
    val pred_sort_env_of : ?bpvs:Ident.pvar_set -> t -> pred_sort_env_set
    val sort_env_of : ?bpvs:Ident.pvar_set -> t -> sort_env_set
    val terms_of : t -> term Set.Poly.t
    val fvar_apps_of : t -> term Set.Poly.t
    val nesting_level : t -> int
    val number_of_quantifiers : t -> int
    val funsyms_of : t -> fun_sym Set.Poly.t
    val predsyms_of : t -> pred_sym Set.Poly.t

    (** Substitution *)

    val rename : Ident.tvar_map -> t -> t
    val rename_pvars : Ident.pvar_map -> t -> t

    val rename_sorted_pvars :
      (string * Sort.t list, Ident.pvar) Map.Poly.t -> t -> t

    val subst_neg : Ident.pvar -> t -> t
    val subst_negs : Ident.pvar_set -> t -> t
    val subst_sorts : sort_subst -> t -> t
    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val aconv_tvar : ?prefix:string option -> t -> t
    val aconv_tvar_norm : (unit -> Ident.tvar) -> t -> t
    val aconv_pvar : t -> t

    (** Transformation *)

    val negate : ?negate_formula:(formula -> formula) -> t -> t option
    val complete_psort : pred_sort_env_map -> t -> t
    val extend_pred_params : Ident.pvar -> sort_env_list -> t -> t
    val move_to_front : t -> t
  end

  module type AtomType = sig
    type predicate
    type term
    type termSubst
    type predSubst
    type funcSubst
    type formula

    (* [private]: matched on anywhere, applied only inside [Atom] itself, so
       every atom built elsewhere goes through one of the [mk_*] functions. *)
    type t = private
      | True of info
      | False of info
      | App of predicate * term list * info

    (** Construction *)

    val mk_true : ?info:info -> unit -> t
    val mk_false : ?info:info -> unit -> t
    val mk_bool : bool -> t
    val mk_app : ?info:info -> predicate -> term list -> t
    val mk_psym_app : ?info:info -> pred_sym -> term list -> t
    val mk_pvar_app : ?info:info -> Ident.pvar -> Sort.t list -> term list -> t
    val pvar_app_of_senv : ?info:info -> Ident.pvar -> sort_env_list -> t
    val of_bool_var : Ident.tvar -> t
    val of_neg_bool_var : Ident.tvar -> t
    val of_bool_term : term -> t
    val of_neg_bool_term : term -> t
    val insert_let_pvar_app : Ident.tvar -> Sort.t -> term -> info -> t -> t

    (** Destruction *)

    val let_app : t -> predicate * term list * info
    val let_psym_app : t -> pred_sym * term list * info
    val let_pvar_app : t -> Ident.pvar * Sort.t list * term list * info
    val info_of_true : t -> info
    val info_of_false : t -> info
    val info_of : t -> info
    val pvar_of : t -> Ident.pvar

    (** Morphism *)

    val map_term : f:(term -> term) -> t -> t
    val map_term_no_binders : f:(term -> term) -> t -> t
    val iter_term : f:(term -> unit) -> t -> unit

    (** Printing *)

    val str_of : ?priority:Priority.t -> ?c_style:bool -> t -> string

    (** Observation *)

    val is_true : t -> bool
    val is_false : t -> bool
    val is_app : t -> bool
    val is_psym_app : t -> bool
    val is_pvar_app : t -> bool
    val is_pvar_app_of : Ident.pvar -> t -> bool
    val is_let_free : t -> bool
    val is_quantifier_free : t -> bool
    val is_fun_quantifier_free : t -> bool
    val tvs_of : t -> Ident.tvar_set
    val pvs_of : t -> Ident.pvar_set
    val fvs_of : t -> Ident.tvar_set
    val svs_of : t -> Ident.svar_set
    val term_sort_env_of :
      ?keep:(Ident.tvar -> bool) -> ?bvs:Ident.tvar_set -> t -> sort_env_set
    val pred_sort_env_of : ?bpvs:Ident.pvar_set -> t -> pred_sort_env_set
    val sort_env_of : ?bpvs:Ident.pvar_set -> t -> sort_env_set
    val occur : Ident.pvar -> t -> bool
    val atoms_of : ?pos:bool -> t -> t Set.Poly.t * t Set.Poly.t
    val funsyms_of : t -> fun_sym Set.Poly.t
    val predsyms_of : t -> pred_sym Set.Poly.t
    val pathexps_of : ?bvs:Ident.tvar_set -> t -> term Set.Poly.t
    val filtered_terms_of : f:(term -> bool) -> t -> term Set.Poly.t
    val terms_of : t -> term Set.Poly.t
    val fvar_apps_of : t -> term Set.Poly.t
    val nesting_level : t -> int
    val number_of_quantifiers : t -> int

    val number_of_pvar_apps :
      ?ex:(Ident.tvar, int) Map.Poly.t -> bool -> t -> int

    val count_pvar_apps : t -> (Ident.pvar * (int * int)) list
    val ast_size : t -> int
    val expanded_size : t -> int
    val expanded_size_under : (Ident.tvar, int * int) Map.Poly.t -> t -> int

    val occur_times :
      ?map:(Ident.tvar, int) Map.Poly.t -> Ident.tvar -> t -> int

    val let_env_of : ?map:termSubst -> t -> termSubst
    val let_sort_env_of : ?map:sort_env_map -> t -> sort_env_map
    val div_rem_of : t -> (term * term) Set.Poly.t
    val div_rem_mode_of : t -> (Value.modulo * term * term) Set.Poly.t
    val has_no_let : t -> bool

    (** Substitution *)

    val rename : Ident.tvar_map -> t -> t
    val rename_pvars : Ident.pvar_map -> t -> t

    val rename_sorted_pvars :
      (string * Sort.t list, Ident.pvar) Map.Poly.t -> t -> t

    val alpha_rename_let :
      ?spelled:Ident.tvar_set Lazy.t -> ?map:Ident.tvar_map -> t -> t

    val alpha_rename_let_scoped :
      ?spelled:Ident.tvar_set Lazy.t -> let_alpha_context -> t -> t
    val refresh_tvar : sort_env_map * t -> sort_env_map * t
    val subst : termSubst -> t -> t
    val subst_rfvs : Ident.tvar_set Lazy.t -> termSubst -> t -> t
    val subst_preds : predSubst -> t -> formula
    val subst_funcs : funcSubst -> t -> t
    val subst_neg : Ident.pvar -> t -> t
    val subst_negs : Ident.pvar_set -> t -> t
    val subst_sorts : sort_subst -> t -> t
    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val aconv_tvar : ?prefix:string option -> t -> t
    val aconv_tvar_norm : (unit -> Ident.tvar) -> t -> t
    val aconv_pvar : t -> t

    (** Transformation *)

    val negate : ?negate_formula:(formula -> formula) -> t -> t option
    val complete_psort : pred_sort_env_map -> t -> t
    val elim_neq : t -> formula
    val elim_ite : t -> formula
    val elim_ite_quant : bool -> (formula -> formula) -> t -> formula Set.Poly.t
    val elim_min_max : int -> t -> t
    val elim_min_max_list : t -> t list
    val elim_true : formula -> formula
    val elim_false : formula -> formula
    val instantiate_div0_mod0 : t -> t

    val replace_div_mod :
      (Value.modulo * term * term, Ident.tvar * Ident.tvar) Map.Poly.t -> t -> t

    val extend_pred_params : Ident.pvar -> sort_env_list -> t -> t
    val instantiate : t -> t
    val move_to_front : t -> t

    (** Unification and Pattern Matching *)

    val unify : Ident.tvar_set -> t -> t -> termSubst option
    val pattern_match : Ident.tvar_set -> t -> t -> termSubst option
  end

  module type FormulaType = sig
    type term
    type atom
    type rand
    type predicate_fixpoint
    type termSubst
    type predSubst
    type funcSubst
    type unop = Not
    type binop = And | Or | Imply | Iff | Xor
    type binder = Forall | Exists | Random of rand

    (* [private]: matched on anywhere, applied only inside [Formula] itself, so
       every formula built elsewhere goes through one of the [mk_*] functions. *)
    type t = private
      | Atom of atom * info
      | UnaryOp of unop * t * info
      | BinaryOp of binop * t * t * info
      | Bind of binder * sort_env_list * t * info
      | LetRec of t def list * t * info
      | LetFormula of Ident.tvar * Sort.t * term * t * info

    and 'a def = {
      kind : predicate_fixpoint;
      name : Ident.pvar;
      args : sort_env_list;
      body : 'a;
    }

    (** Sorts *)

    val subst_sorts_bounds : sort_subst -> sort_env_list -> sort_env_list
    val subst_conts_bounds : eff_subst -> sort_env_list -> sort_env_list
    val subst_opsigs_bounds : opsig_subst -> sort_env_list -> sort_env_list

    (** Binders *)

    val flip_quantifier : binder -> binder
    val str_of_binder : binder -> string
    val flip_binop : binop -> binop
    val str_of_unop : unop -> string
    val str_of_binop : binop -> string

    (** Construction *)

    val mk_atom : ?info:info -> atom -> t
    val mk_unop : ?info:info -> unop -> t -> t
    val mk_neg : ?info:info -> t -> t
    val mk_binop : ?info:info -> binop -> t -> t -> t
    val mk_and : ?info:info -> t -> t -> t
    val mk_or : ?info:info -> t -> t -> t
    val mk_imply : ?info:info -> t -> t -> t
    val mk_iff : ?info:info -> t -> t -> t
    val mk_xor : ?info:info -> t -> t -> t
    val mk_bind : ?info:info -> binder -> sort_env_list -> t -> t
    val mk_binds : (binder * sort_env_list) list -> t -> t
    val mk_bind_if_bounded : ?info:info -> binder -> sort_env_list -> t -> t
    val mk_forall : ?info:info -> sort_env_list -> t -> t
    val mk_exists : ?info:info -> sort_env_list -> t -> t
    val mk_forall_if_bounded : ?info:info -> sort_env_list -> t -> t
    val mk_exists_if_bounded : ?info:info -> sort_env_list -> t -> t
    val mk_random : ?info:info -> rand -> sort_env_list -> t -> t
    val mk_randoms : (Ident.tvar * rand) list -> t -> t
    val mk_let_formula : ?info:info -> Ident.tvar -> Sort.t -> term -> t -> t
    val mk_letrec : ?info:info -> t def list -> t -> t
    val mk_false : ?info:info -> unit -> t
    val mk_true : ?info:info -> unit -> t
    val mk_bool : bool -> t
    val negate : t -> t
    val of_bool_var : Ident.tvar -> t
    val of_neg_bool_var : Ident.tvar -> t
    val of_bool_term : term -> t
    val of_neg_bool_term : term -> t
    val and_of : t list -> t
    val or_of : t list -> t
    val xor_of : t list -> t
    val geq : term -> term -> t
    val gt : term -> term -> t
    val leq : term -> term -> t
    val lt : term -> term -> t
    val eq : term -> term -> t
    val eqs : term list -> t list
    val neq : term -> term -> t
    val mk_range : term -> Z.t -> Z.t -> t list
    val mk_range_opt : term -> Z.t option -> Z.t option -> t list
    val mk_range_real : term -> Q.t -> Q.t -> t list
    val mk_range_real_opt : term -> Q.t option -> Q.t option -> t list

    val mk_range_bv :
      size:int option -> signed:bool option -> term -> Z.t -> Z.t -> t list

    val mk_range_bv_opt :
      size:int option ->
      signed:bool option ->
      term ->
      Z.t option ->
      Z.t option ->
      t list

    (** Destruction *)

    val let_atom : t -> atom * info
    val let_eq : t -> term * term * info
    val let_unop : t -> unop * t * info
    val let_neg : t -> t * info
    val let_binop : t -> binop * t * t * info
    val let_and : t -> t * t * info
    val let_or : t -> t * t * info
    val let_imply : t -> t * t * info
    val let_iff : t -> t * t * info
    val let_xor : t -> t * t * info
    val let_bind : t -> binder * sort_env_list * t * info
    val let_forall : t -> sort_env_list * t * info
    val let_exists : t -> sort_env_list * t * info
    val let_forall_or_formula : t -> sort_env_list * t * info
    val let_exists_or_formula : t -> sort_env_list * t * info
    val let_letrec : t -> t def list * t * info
    val body_of_let : t -> t

    (** Morphism *)

    val map_funcs : f:('a -> 'b) -> 'a def list -> 'b def list

    val fold :
      f:
        < fatom : atom -> 'a
        ; fbind : binder -> sort_env_list -> 'a -> 'a
        ; fletrec : 'a def list -> 'a -> 'a
        ; fnot : 'a -> 'a
        ; fand : 'a -> 'a -> 'a
        ; for_ : 'a -> 'a -> 'a
        ; fimply : 'a -> 'a -> 'a
        ; fiff : 'a -> 'a -> 'a
        ; fxor : 'a -> 'a -> 'a
        ; flet : Ident.tvar -> Sort.t -> term -> 'a -> 'a > ->
      t ->
      'a

    val quantified_sort_env_of : t -> sort_env_set
    val predicate_signatures_of_term : term -> pred_sort_env_set

    val names_spelled_in : t -> Ident.tvar Set.Poly.t
    val alpha_rename_term_vars :
      ?raw_sorts:sort_env_map -> Ident.tvar_map -> Ident.tvar_map ->
      (Ident.tvar * Sort.t, Ident.tvar) Map.Poly.t -> term -> term

    val alpha_rename_vars :
      ?raw_sorts:sort_env_map -> Ident.tvar_map -> Ident.tvar_map ->
      (Ident.tvar * Sort.t, Ident.tvar) Map.Poly.t -> t -> t

    val renames_by_names_only : t -> bool
    val exists_quantified_sort : f:(Sort.t -> bool) -> t -> bool
    val map_term : f:(term -> term) -> t -> t
    val map_term_no_binders : f:(term -> term) -> t -> t
    val iter_term : f:(term -> unit) -> t -> unit
    val map_atom : f:(atom -> t) -> t -> t
    val map_atom_shared : ?tbl:PhysMemo.t -> f:(atom -> t) -> t -> t
    val map_atom_polarity : f:(bool -> atom -> t) -> t -> bool -> t
    val iter_atom : f:(atom -> unit) -> t -> unit

    (** Printing *)

    val str_of : ?priority:Priority.t -> ?c_style:bool -> t -> string
    val str_of_prefix : ?max_chars:int -> ?max_atom_nodes:int -> t -> string

    (** Observation *)

    val is_atom : t -> bool
    val is_true : t -> bool
    val is_false : t -> bool
    val is_eq : t -> bool
    val is_unop : t -> bool
    val is_neg : t -> bool
    val is_binop : t -> bool
    val is_and : t -> bool
    val is_or : t -> bool
    val is_imply : t -> bool
    val is_iff : t -> bool
    val is_xor : t -> bool
    val is_bind : t -> bool
    val is_forall : t -> bool
    val is_exists : t -> bool
    val is_random : binder -> bool
    val is_letrec : t -> bool
    val is_let_formula : t -> bool
    val is_let_free : t -> bool
    val is_quantifier_free : t -> bool
    val is_fun_quantifier_free : t -> bool
    val is_ground : t -> bool
    val tvs_of : t -> Ident.tvar_set
    val pvs_of : t -> Ident.pvar_set
    val fvs_of : t -> Ident.tvar_set
    val svs_of : t -> Ident.svar_set
    val term_sort_env_of :
      ?keep:(Ident.tvar -> bool) -> ?bvs:Ident.tvar_set -> t -> sort_env_set
    val pred_sort_env_of : ?bpvs:Ident.pvar_set -> t -> pred_sort_env_set
    val sort_env_of : ?bpvs:Ident.pvar_set -> t -> sort_env_set
    val implies_of : t -> (t Set.Poly.t * t) Set.Poly.t
    val conjuncts_of : t -> t Set.Poly.t
    val conjuncts_list_of : t -> t list
    val disjuncts_of : t -> t Set.Poly.t
    val disjuncts_list_of : t -> t list
    val funsyms_of : t -> fun_sym Set.Poly.t
    val predsyms_of : t -> pred_sym Set.Poly.t
    val pathexps_of : ?bvs:Ident.tvar_set -> t -> term Set.Poly.t
    val terms_of : t -> term Set.Poly.t
    val fvar_apps_of : t -> term Set.Poly.t
    val filtered_terms_of : f:(term -> bool) -> t -> term Set.Poly.t

    val atoms_of :
      ?nrec:bool -> ?pos:bool -> t -> atom Set.Poly.t * atom Set.Poly.t

    val let_env_of : ?map:termSubst -> t -> termSubst
    val let_sort_env_of : ?map:sort_env_map -> t -> sort_env_map
    val div_rem_of : t -> (term * term) Set.Poly.t
    val div_rem_mode_of : t -> (Value.modulo * term * term) Set.Poly.t
    val nesting_level : t -> int
    val number_of_quantifiers : t -> int

    val number_of_pvar_apps :
      ?ex:(Ident.tvar, int) Map.Poly.t -> bool -> t -> int

    val count_pvar_apps : t -> (Ident.pvar * (int * int)) list
    val ast_size : t -> int
    val expanded_size : t -> int
    val expanded_size_under : (Ident.tvar, int * int) Map.Poly.t -> t -> int

    val occur_times :
      ?map:(Ident.tvar, int) Map.Poly.t -> Ident.tvar -> t -> int

    val has_no_let : t -> bool

    (** Construction *)

    val bind : ?info:info -> binder -> sort_env_list -> t -> t
    val forall : ?info:info -> sort_env_list -> t -> t
    val exists : ?info:info -> sort_env_list -> t -> t
    val bind_fvs : binder -> t -> t
    val bind_fvs_with_forall : t -> t
    val bind_fvs_with_exists : t -> t
    val quantify_except : ?exists:bool -> Ident.tvar_set -> t -> int * t

    (** Substitution *)

    val rename : Ident.tvar_map -> t -> t
    val rename_pvars : Ident.pvar_map -> t -> t
    val rename_pvars_in_scope : Ident.pvar_map -> sort_env_list -> t -> t
    val rename_sorted_pvars_in_scope :
      (string * Sort.t list, Ident.pvar) Map.Poly.t -> sort_env_list -> t -> t

    val rename_sorted_pvars :
      (string * Sort.t list, Ident.pvar) Map.Poly.t -> t -> t

    val alpha_rename_let :
      ?spelled:Ident.tvar_set Lazy.t -> ?map:Ident.tvar_map -> t -> t

    val alpha_rename_let_scoped :
      ?spelled:Ident.tvar_set Lazy.t -> let_alpha_context -> t -> t
    val refresh_tvar : sort_env_map * t -> sort_env_map * t
    val refresh_except : Ident.tvar_set -> t -> sort_env_map * t
    val replace_let_body : t -> t -> t
    val replace_let_term_body : term -> t -> t
    val subst : termSubst -> t -> t
    val subst_rfvs : Ident.tvar_set Lazy.t -> termSubst -> t -> t
    val psub_of_sub : termSubst -> predSubst
    val subst_preds : predSubst -> t -> t
    val pred_subst_pred_renaming :
      predSubst -> Ident.pvar list -> t list -> Ident.pvar_map
    val func_subst_pred_renaming :
      funcSubst -> Ident.pvar list -> t list -> Ident.pvar_map
    val term_subst_pred_renaming :
      termSubst -> Ident.pvar list -> t list -> Ident.pvar_map
    val subst_funcs : funcSubst -> t -> t
    val subst_neg : Ident.pvar -> t -> t
    val subst_negs : Ident.pvar_set -> t -> t
    val subst_negs_scoped : Ident.pvar_set -> Ident.pvar_set -> t -> t
    val aconv_tvar : ?prefix:string option -> t -> t
    val aconv_tvar_shared : t -> t
    val aconv_tvar_norm : (unit -> Ident.tvar) -> t -> t
    val aconv_tvar_norm_scoped : (unit -> Ident.tvar) -> t -> t
    val aconv_pvar : t -> t
    val subst_sorts : sort_subst -> t -> t
    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val subst_sorts_pred : sort_subst -> Ident.tvar * t -> Ident.tvar * t
    val apply_pred : Ident.tvar * t -> term -> t

    (** Construction *)

    val insert_let_formula : Ident.tvar -> Sort.t -> term -> info -> t -> t

    (** Transformation *)

    val reduce_sort_map : sort_env_map * t -> sort_env_map * t
    val complete_psort : pred_sort_env_map -> t -> t
    val complete_tsort : termSubst -> t -> t
    val rm_quant : ?forall:bool -> t -> sort_env_set * t
    val rm_quant_shared :
      ?tbl:PhysMemo.t -> ?forall:bool -> t -> sort_env_set * t
    val move_to_front : t -> t * (binder * sort_env_list) list
    val move_quantifiers_to_front : t -> t
    val elim_neq : t -> t
    val elim_ite : t -> t
    val elim_min_max : int -> t -> t
    val elim_min_max_list_at : pos:bool -> neg:bool -> t -> t list
    val elim_min_max_list : t -> t list
    val elim_pvars : Ident.tvar_set -> t -> t
    val elim_redundant_quantifiers : t -> t
    val elim_redundant_quantifiers_in : PhysMemo.t -> t -> t
    val elim_let_with_unknowns : ?map:termSubst -> Ident.tvar_set -> t -> t
    val elim_let : ?map:termSubst -> t -> t
    val elim_let_equisat : t -> sort_env_map * t
    val elim_let_equivalid : t -> sort_env_map * t
    val elim_let_equi : bool -> t -> t
    val extend_pred_params : Ident.pvar -> sort_env_list -> t -> t
    val instantiate_div0_mod0 : t -> t

    val replace_div_mod :
      (Value.modulo * term * term, Ident.tvar * Ident.tvar) Map.Poly.t -> t -> t

    val div_mod_axioms :
      Value.modulo -> term -> term -> term -> term -> t

    val rm_div_mod : ?universal_under_forall:bool -> t -> t

    val rm_div_mod_defs :
      ?universal_under_forall:bool ->
      ?drop_implied_pairs:bool ->
      t ->
      t * (Ident.tvar, Ident.tvar Set.Poly.t) Map.Poly.t
    val rm_atom : ?polarity:bool -> ?is_and:bool -> f:(atom -> bool) -> t -> t
    val to_atom : t -> atom
    val univ_clos : t -> t
    val split_exists : t -> sort_env_list * t
    val split_quantifiers : t -> (binder * sort_env_list) list * t
    val nnf_of : t -> t
    val nnf_of_shared : t -> t

    val dnf_of :
      ?process_pure:bool ->
      sort_env_map ->
      t ->
      (atom Set.Poly.t * atom Set.Poly.t * t) Set.Poly.t

    val cnf_of :
      ?process_pure:bool ->
      sort_env_map ->
      t ->
      (atom Set.Poly.t * atom Set.Poly.t * t) Set.Poly.t

    val cnf_of_clause_tree :
      sort_env_map -> t -> (atom Set.Poly.t * atom Set.Poly.t * t) Set.Poly.t

    (* the clauses of [cnf_of] before each pure part is made one formula;
       [~by_parts:false] is the conjunction case's definition (tests compare
       the two) *)
    val cnf_of_aux :
      ?process_pure:bool ->
      ?by_parts:bool ->
      sort_env_map ->
      Ident.tvar Set.Poly.t ->
      sort_env_map ->
      t ->
      (atom Set.Poly.t * atom Set.Poly.t * t Set.Poly.t) Set.Poly.t

    (* [cnf_of_aux]'s clauses with a single side of a disjunction (a pure
       clause, or a clause with an application) carried across it instead of
       formed into products: the same set once each pure part is read by its
       elements, with the same atom-set values (tests compare the two) *)
    val cnf_deferred_set :
      process_pure:bool ->
      sort_env_map ->
      Ident.tvar Set.Poly.t ->
      sort_env_map ->
      t ->
      (atom Set.Poly.t * atom Set.Poly.t * t Set.Poly.t) Set.Poly.t

    val mentions_none_of : Ident.tvar Set.Poly.t -> t -> bool

    val to_cnf : ?process_pure:bool -> t -> t Set.Poly.t
    val pnf_of : t -> t

    (* [uni_senv] is the universal context the argument sits in and is *not*
       optional, because the function cannot see it: it collects a Skolem
       function's arguments by descending through the argument's own
       [Bind (Forall, ...)] nodes, so a variable universally quantified outside
       the argument -- which is every variable of an implicitly closed SMT-LIB
       assertion -- is invisible to it and the witness is then denied exactly
       the arguments the input says it may depend on.  Pass [Map.Poly.empty]
       only where the argument really carries all of its own binders.  The
       binders are *stripped*: the returned formula is open, the first
       component is the context it must be read in, and the second is what the
       Skolemisation introduced. *)
    val skolemize :
      ?dep_filter:(Ident.pvar Set.Poly.t -> sort_env_list -> sort_env_list) ->
      ?body_variables_only:bool ->
      ?always_visible:(Ident.tvar -> bool) ->
      uni_senv:sort_env_map ->
      use_fn_pred:bool ->
      only_impure:bool ->
      t ->
      sort_env_map * sort_env_map * t

    (** Observation *)

    val psym_pvar_apps_of :
      ?simplifier:(t -> t) -> t -> atom list * atom list * atom list

    val pvar_apps_of :
      ?simplifier:(t -> t) -> t -> atom list * atom list
  end

  module type T_boolType = sig
    type formula
    type atom
    type term
    type fun_sym += Formula of formula | IfThenElse
    type pred_sym += Eq | Neq
    type Sort.t += SBool

    (** Construction *)

    val of_atom : ?info:info -> atom -> term
    val of_formula : ?info:info -> formula -> term
    val mk_true : ?info:info -> unit -> term
    val mk_false : ?info:info -> unit -> term
    val make : ?info:info -> bool -> term
    val mk_eq : ?info:info -> term -> term -> atom
    val mk_neq : ?info:info -> term -> term -> atom
    val mk_eqs : term list -> atom list
    val mk_if_then_else : ?info:info -> term -> term -> term -> term
    val ifte : ?info:info -> formula -> term -> term -> term
    val negate : term -> term

    (** Destruction *)

    val let_bool : term -> bool
    val let_formula : term -> formula

    (** Observation *)

    val is_atom : term -> bool
    val is_true : term -> bool
    val is_false : term -> bool
    val is_formula : term -> bool
    val is_sbool : term -> bool
  end

  module type T_intType = sig
    type iterm
    type iatom

    type fun_sym +=
      | Int of Z.t
      | Neg
      | Nop
      | Abs
      | Add
      | Sub
      | Mul
      | Div of Value.modulo
      | Rem of Value.modulo
      | Power
      | Case of int

    type pred_sym += Leq | Geq | Lt | Gt | PDiv | NotPDiv
    type Sort.t += SInt | SRefInt | SUnrefInt

    (** Construction *)

    val mk_int : ?info:info -> Z.t -> iterm
    val from_int : ?info:info -> int -> iterm
    val zero : ?info:info -> unit -> iterm
    val one : ?info:info -> unit -> iterm
    val minus_one : ?info:info -> unit -> iterm
    val hundred : ?info:info -> unit -> iterm
    val mk_neg : ?info:info -> iterm -> iterm
    val mk_abs : ?info:info -> iterm -> iterm
    val mk_add : ?info:info -> iterm -> iterm -> iterm
    val mk_sub : ?info:info -> iterm -> iterm -> iterm
    val mk_mul : ?info:info -> iterm -> iterm -> iterm
    val mk_div : ?info:info -> Value.modulo -> iterm -> iterm -> iterm
    val mk_rem : ?info:info -> Value.modulo -> iterm -> iterm -> iterm
    val mk_power : ?info:info -> iterm -> iterm -> iterm
    val mk_case : ?info:info -> int -> iterm -> iterm list -> iterm
    val mk_min : ?info:info -> iterm -> iterm -> iterm
    val mk_max : ?info:info -> iterm -> iterm -> iterm
    val mk_sum : ?info:info -> iterm -> iterm list -> iterm
    val mk_prod : ?info:info -> iterm -> iterm list -> iterm
    val mk_leq : ?info:info -> iterm -> iterm -> iatom
    val mk_geq : ?info:info -> iterm -> iterm -> iatom
    val mk_lt : ?info:info -> iterm -> iterm -> iatom
    val mk_gt : ?info:info -> iterm -> iterm -> iatom
    val mk_pdiv : ?info:info -> iterm -> iterm -> iatom
    val mk_not_pdiv : ?info:info -> iterm -> iterm -> iatom
    val l1_norm : iterm list -> iterm
    val l2_norm_sq : iterm list -> iterm

    (** Destruction *)

    val let_int : iterm -> Z.t
    val let_neg : iterm -> iterm * info
    val let_abs : iterm -> iterm * info
    val let_add : iterm -> iterm * iterm * info
    val let_sub : iterm -> iterm * iterm * info
    val let_mul : iterm -> iterm * iterm * info
    val let_div : iterm -> Value.modulo * iterm * iterm * info
    val let_rem : iterm -> Value.modulo * iterm * iterm * info
    val let_power : iterm -> iterm * iterm * info
    val let_leq : iatom -> iterm * iterm * info
    val let_geq : iatom -> iterm * iterm * info
    val let_lt : iatom -> iterm * iterm * info
    val let_gt : iatom -> iterm * iterm * info
    val let_pdiv : iatom -> iterm * iterm * info
    val let_not_pdiv : iatom -> iterm * iterm * info

    (** Observation *)

    val is_sint : iterm -> bool
    val is_int : iterm -> bool
    val is_zero : iterm -> bool
    val is_unit : iterm -> bool
    val is_minus_one : iterm -> bool
    val is_neg : iterm -> bool
    val is_abs : iterm -> bool
    val is_add : iterm -> bool
    val is_sub : iterm -> bool
    val is_mul : iterm -> bool
    val is_div : iterm -> bool
    val is_rem : iterm -> bool
    val is_power : iterm -> bool
    val is_leq : iatom -> bool
    val is_geq : iatom -> bool
    val is_lt : iatom -> bool
    val is_gt : iatom -> bool
    val is_pdiv : iatom -> bool
    val is_not_pdiv : iatom -> bool
  end

  module type T_realType = sig
    type rterm
    type ratom

    type fun_sym +=
      | Real of Q.t
      | Alge of rterm * int
          (** [Alge (poly, n)]: the [n]-th real root, counted from 1 in
              increasing order, of the univariate polynomial [poly] in the
              variable [x] (Z3's [root-obj]).  A constant: the polynomial is
              data of the symbol, never an argument, so [x] is not a variable
              of any term that holds the number. *)
      | RNeg
      | RAbs
      | RAdd
      | RSub
      | RMul
      | RDiv
      | RPower

    type pred_sym += RLeq | RGeq | RLt | RGt
    type Sort.t += SReal

    (** Construction *)

    val mk_real : ?info:info -> Q.t -> rterm
    val mk_alge : ?info:info -> rterm -> int -> rterm
    (** [mk_alge poly n]: the constant [Alge (poly, n)], applied to nothing *)
    val rzero : ?info:info -> unit -> rterm
    val rone : ?info:info -> unit -> rterm
    val rminus_one : ?info:info -> unit -> rterm
    val mk_rneg : ?info:info -> rterm -> rterm
    val mk_rabs : ?info:info -> rterm -> rterm
    val mk_radd : ?info:info -> rterm -> rterm -> rterm
    val mk_rsub : ?info:info -> rterm -> rterm -> rterm
    val mk_rmul : ?info:info -> rterm -> rterm -> rterm
    val mk_rdiv : ?info:info -> rterm -> rterm -> rterm
    val mk_rpower : ?info:info -> rterm -> rterm -> rterm
    val mk_rmin : ?info:info -> rterm -> rterm -> rterm
    val mk_rmax : ?info:info -> rterm -> rterm -> rterm
    val mk_rsum : ?info:info -> rterm -> rterm list -> rterm
    val mk_rprod : ?info:info -> rterm -> rterm list -> rterm
    val mk_rleq : ?info:info -> rterm -> rterm -> ratom
    val mk_rgeq : ?info:info -> rterm -> rterm -> ratom
    val mk_rlt : ?info:info -> rterm -> rterm -> ratom
    val mk_rgt : ?info:info -> rterm -> rterm -> ratom
    val l1_norm : rterm list -> rterm
    val l2_norm_sq : rterm list -> rterm

    (** Destruction *)

    val let_real : rterm -> Q.t
    val let_alge : rterm -> rterm * int
    val let_rneg : rterm -> rterm * info
    val let_rabs : rterm -> rterm * info
    val let_radd : rterm -> rterm * rterm * info
    val let_rsub : rterm -> rterm * rterm * info
    val let_rmul : rterm -> rterm * rterm * info
    val let_rdiv : rterm -> rterm * rterm * info
    val let_rpower : rterm -> rterm * rterm * info
    val let_rleq : ratom -> rterm * rterm * info
    val let_rgeq : ratom -> rterm * rterm * info
    val let_rlt : ratom -> rterm * rterm * info
    val let_rgt : ratom -> rterm * rterm * info

    (** Observation *)

    val is_sreal : rterm -> bool
    val is_real : rterm -> bool
    val is_alge : rterm -> bool
    val is_rzero : rterm -> bool
    val is_runit : rterm -> bool
    val is_rminus_one : rterm -> bool
    val is_rneg : rterm -> bool
    val is_rabs : rterm -> bool
    val is_radd : rterm -> bool
    val is_rsub : rterm -> bool
    val is_rmul : rterm -> bool
    val is_rdiv : rterm -> bool
    val is_rpower : rterm -> bool
    val is_rleq : ratom -> bool
    val is_rgeq : ratom -> bool
    val is_rlt : ratom -> bool
    val is_rgt : ratom -> bool
  end

  module type T_bvType = sig
    type bvterm
    type bvatom
    type size = int (* bits *) option
    type signed = bool (* signed/unsigned *) option

    type fun_sym +=
      | BVNum of size * Z.t
      | BVNot of size
      | BVAnd of size
      | BVOr of size
      | BVXor of size
      | BVNand of size
      | BVNor of size
      | BVXnor of size
      | BVNeg of size
      | BVAdd of size
      | BVSub of size
      | BVMul of size
      | BVDiv of size * signed
      | BVRem of size * signed
      | BVSMod of size
      | BVSHL of size
      | BVLSHR of size
      | BVASHR of size
      | BVEXTRACT of size * int * int
      | BVSEXT of size * int
      | BVZEXT of size * int
      | BVCONCAT of size * size

    type pred_sym +=
      | BVLeq of size * signed
      | BVGeq of size * signed
      | BVLt of size * signed
      | BVGt of size * signed

    type Sort.t += SBV of size

    (** Construction *)

    val mk_bvnum : ?info:info -> size:size -> Z.t -> bvterm
    val mk_bvnot : ?info:info -> size:size -> bvterm -> bvterm
    val mk_bvand : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvor : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvxor : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvnand : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvnor : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvxnor : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvneg : ?info:info -> size:size -> bvterm -> bvterm
    val mk_bvadd : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvsub : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvmul : ?info:info -> size:size -> bvterm -> bvterm -> bvterm

    val mk_bvdiv :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvterm

    val mk_bvrem :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvterm

    val mk_bvsmod : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvshl : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvlshr : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvashr : ?info:info -> size:size -> bvterm -> bvterm -> bvterm
    val mk_bvextract : ?info:info -> size:size -> int -> int -> bvterm -> bvterm
    val mk_bvsext : ?info:info -> size:size -> int -> bvterm -> bvterm
    val mk_bvzext : ?info:info -> size:size -> int -> bvterm -> bvterm

    val mk_bvconcat :
      ?info:info -> size1:size -> size2:size -> bvterm -> bvterm -> bvterm

    val mk_bvleq :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvatom

    val mk_bvgeq :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvatom

    val mk_bvlt :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvatom

    val mk_bvgt :
      ?info:info -> size:size -> signed:signed -> bvterm -> bvterm -> bvatom

    val bvzero : ?info:info -> size:size -> unit -> bvterm
    val bvone : ?info:info -> size:size -> unit -> bvterm
    val bvminus_one : ?info:info -> size:size -> unit -> bvterm
    val bvmin : ?info:info -> size:size -> signed:signed -> unit -> bvterm
    val bvmax : ?info:info -> size:size -> signed:signed -> unit -> bvterm
    val mk_bvsum : ?info:info -> size:size -> bvterm -> bvterm list -> bvterm

    (** Destruction *)

    val let_bv : bvterm -> size * Z.t
    val let_bvnot : bvterm -> size * bvterm * info
    val let_bvand : bvterm -> size * bvterm * bvterm * info
    val let_bvor : bvterm -> size * bvterm * bvterm * info
    val let_bvxor : bvterm -> size * bvterm * bvterm * info
    val let_bvnand : bvterm -> size * bvterm * bvterm * info
    val let_bvnor : bvterm -> size * bvterm * bvterm * info
    val let_bvxnor : bvterm -> size * bvterm * bvterm * info
    val let_bvneg : bvterm -> size * bvterm * info
    val let_bvadd : bvterm -> size * bvterm * bvterm * info
    val let_bvsub : bvterm -> size * bvterm * bvterm * info
    val let_bvmul : bvterm -> size * bvterm * bvterm * info
    val let_bvdiv : bvterm -> size * signed * bvterm * bvterm * info
    val let_bvrem : bvterm -> size * signed * bvterm * bvterm * info
    val let_bvsmod : bvterm -> size * bvterm * bvterm * info
    val let_bvshl : bvterm -> size * bvterm * bvterm * info
    val let_bvlshr : bvterm -> size * bvterm * bvterm * info
    val let_bvashr : bvterm -> size * bvterm * bvterm * info
    val let_bvextract : bvterm -> size * int * int * bvterm * info
    val let_bvsext : bvterm -> size * int * bvterm * info
    val let_bvzext : bvterm -> size * int * bvterm * info
    val let_bvconcat : bvterm -> size * size * bvterm * bvterm * info
    val let_bvleq : bvatom -> size * signed * bvterm * bvterm * info
    val let_bvgeq : bvatom -> size * signed * bvterm * bvterm * info
    val let_bvlt : bvatom -> size * signed * bvterm * bvterm * info
    val let_bvgt : bvatom -> size * signed * bvterm * bvterm * info

    (** Observation *)

    val default_bits : int ref
    val default_signed : bool ref
    val bits_of : size -> int
    val is_signed : signed -> bool
    val is_bv_fsym : fun_sym -> bool
    val is_bv_psym : pred_sym -> bool
    val is_sbv : bvterm -> bool
    val is_bvnum : bvterm -> bool
    val is_bvzero : bvterm -> bool
    val is_bvunit : bvterm -> bool
    val is_bvnot : bvterm -> bool
    val is_bvand : bvterm -> bool
    val is_bvor : bvterm -> bool
    val is_bvxor : bvterm -> bool
    val is_bvnand : bvterm -> bool
    val is_bvnor : bvterm -> bool
    val is_bvxnor : bvterm -> bool
    val is_bvneg : bvterm -> bool
    val is_bvadd : bvterm -> bool
    val is_bvsub : bvterm -> bool
    val is_bvmul : bvterm -> bool
    val is_bvdiv : bvterm -> bool
    val is_bvrem : bvterm -> bool
    val is_bvsmod : bvterm -> bool
    val is_bvshl : bvterm -> bool
    val is_bvlshr : bvterm -> bool
    val is_bvashr : bvterm -> bool
    val is_bvextract : bvterm -> bool
    val is_bvsext : bvterm -> bool
    val is_bvzext : bvterm -> bool
    val is_bvconcat : bvterm -> bool
    val is_bvleq : bvatom -> bool
    val is_bvgeq : bvatom -> bool
    val is_bvlt : bvatom -> bool
    val is_bvgt : bvatom -> bool
    val str_of_size : size -> string
    val str_of_signed : signed -> string

    (** Size manipulation *)

    val eq_size : size -> size -> bool
    val merge_size : size -> size -> size
    val geq_size : size -> size -> bool
    val ext_size : size -> int -> size
    val add_size : size -> size -> size
    val max_size : size -> size -> size
    val max_size_list : size list -> size
  end

  (** IEEE 754 floating point as the SMT-LIB FloatingPoint theory has it.  A
      value of format [f] is a term of sort [SFP f]; the data of each symbol
      (format, rounding mode, operation) is [IeeeFloat]'s.  A float is never a
      number in the sense of [T_num]/[T_irb]: no rewrite for Int, Real or BV
      arithmetic applies to it (rounding makes [+] non-associative, and NaN
      makes [x = x] and [fp.eq x x] differ). *)
  module type T_fpType = sig
    type fpterm
    type fpatom

    type fun_sym +=
      | FPNum of IeeeFloat.fmt * Z.t
            (** a literal by its bit pattern, kept normalised
                ([IeeeFloat.normalize]: the one NaN has one pattern) *)
      | FPOp of IeeeFloat.op * IeeeFloat.fmt
            (** an operation over one format; arity [IeeeFloat.arity_of_op] *)
      | FPConv of IeeeFloat.conv  (** a unary conversion; sorts [conv_sorts] *)

    type pred_sym +=
      | FPCmp of IeeeFloat.cmp * IeeeFloat.fmt
            (** binary, IEEE: false when an argument is NaN.  Its negation is
                NOT another comparison ([not (x <= y)] differs from [x > y] at
                NaN), so these are not negatable symbols *)
      | FPClass of IeeeFloat.cls * IeeeFloat.fmt  (** unary classification *)

    type Sort.t += SFP of IeeeFloat.fmt

    (** Construction.  Each assumes its arguments have the sorts [sorts_of_fsym]
        names; none checks it. *)

    val mk_fpnum : ?info:info -> IeeeFloat.fmt -> Z.t -> fpterm

    val mk_fp_of_rational :
      ?info:info -> IeeeFloat.fmt -> IeeeFloat.rm -> Q.t -> fpterm
    (** the literal of [q] rounded exactly by [rm] *)

    val mk_fpop :
      ?info:info -> IeeeFloat.op -> IeeeFloat.fmt -> fpterm list -> fpterm

    val mk_fpconv : ?info:info -> IeeeFloat.conv -> fpterm -> fpterm

    val mk_fpcmp :
      ?info:info -> IeeeFloat.cmp -> IeeeFloat.fmt -> fpterm -> fpterm -> fpatom

    val mk_fpclass :
      ?info:info -> IeeeFloat.cls -> IeeeFloat.fmt -> fpterm -> fpatom

    (** Destruction and observation *)

    val let_fpnum : fpterm -> IeeeFloat.fmt * Z.t
    val is_fpnum : fpterm -> bool
    val is_fp_fsym : fun_sym -> bool
    val is_fp_psym : pred_sym -> bool

    val is_rounded_fsym : fun_sym -> bool
    (** [true] for a rounded arithmetic operation ([+ - * /], [fma], [sqrt]),
        whose bit-precise questions are the costly ones *)

    val sorts_of_fsym : fun_sym -> (Sort.t list * Sort.t) option
    (** the argument sorts and the result sort of an FP function symbol;
        [None] for a symbol of another theory *)

    val sorts_of_psym : pred_sym -> Sort.t list option
    (** the argument sorts of an FP predicate symbol; [None] otherwise *)

    val underspecified_fsym : fun_sym -> bool
    (** [true] for a symbol whose value SMT-LIB leaves open on some arguments
        ([fp.min]/[fp.max] of two zeros, [fp.to_real] of an infinity or NaN,
        [fp.to_sbv]/[fp.to_ubv] out of range): a formula mentioning one is
        interpretation-dependent *)

    val str_of_fsym : fun_sym -> string
    (** the spelling of an FP function symbol in the term printer: the
        operation, its rounding mode and its format(s), so that no two symbols
        print alike; fails on a symbol of another theory *)

    val str_of_psym : pred_sym -> string
  end

  module type T_irbType = sig
    include T_intType
    include T_realType
    include T_bvType

    type term
    type atom
    type formula

    type fun_sym +=
      | IntToReal
      | RealToInt
      | IntToBV of size
      | BVToInt of size * signed

    type pred_sym += IsInt

    (** Construction *)

    val mk_int_to_real : ?info:info -> term -> term
    val mk_real_to_int : ?info:info -> term -> term
    val mk_int_to_bv : ?info:info -> size:size -> term -> term
    val mk_bv_to_int : ?info:info -> size:size -> signed:signed -> term -> term
    val mk_is_int : ?info:info -> term -> atom
    val to_int_if_rb : term -> term
    val to_real_if_int : term -> term

    (** [mk_neg_of_sort s t] negates [t], whose sort is [s], choosing the
        operator that sort's theory spells it with -- the three differ
        ([mk_neg], [mk_rneg], [mk_bvneg ~size]) and the bit-vector one needs a
        width that only the sort carries.  [None] for a sort with no negation.
        A caller that matches on the sort itself instead gets no compiler error
        when a numeric sort is added, and silently stops negating. *)
    val mk_neg_of_sort : ?info:info -> Sort.t -> term -> term option

    (** Destruction *)

    val is_sint_sreal : term -> bool
    val is_sirb : term -> bool
    val is_int_to_real : term -> bool
    val is_real_to_int : term -> bool
    val is_int_to_bv : term -> bool
    val is_bv_to_int : term -> bool
    val is_is_int : atom -> bool

    (** Observation *)

    val let_int_to_real : term -> term * info
    val let_real_to_int : term -> term * info
    val let_int_to_bv : term -> size * term * info
    val let_bv_to_int : term -> size * signed * term * info
    val let_is_int : atom -> term * info
    val origin_of : Sort.t list -> term list
    val zero_of : Sort.t -> term
    val one_of : Sort.t -> term
    val add_of : Sort.t -> ?info:info -> term -> term -> term
    val sub_of : Sort.t -> ?info:info -> term -> term -> term
    val mul_of : Sort.t -> ?info:info -> term -> term -> term
    val cast : Sort.t * Sort.t -> term -> term

    (* Auxliary functions for templates *)
    val affine_exp_of :
      ?single_term:bool -> Sort.t -> term array -> (term * Sort.t) list -> term

    val eq_of :
      ?real_coeff:bool ->
      ?single_term:bool ->
      Sort.t ->
      (term * Sort.t) list ->
      sort_env_set * (term list * term) list * formula

    val geq_of : ?signed:bool -> Sort.t -> ?info:info -> term -> term -> atom
    val gt_of : ?signed:bool -> Sort.t -> ?info:info -> term -> term -> formula

    val ineq_of :
      ?real_coeff:bool ->
      ?single_term:bool ->
      Sort.t ->
      (term * Sort.t) list ->
      sort_env_set * (term list * term) list * formula

    val bool_terms_of : (term * Sort.t) list -> (term * Sort.t) list
    val num_terms_of : (term * Sort.t) list -> (term * Sort.t) list
    val num_sort_of : (term * Sort.t) list -> Sort.t

    val br_bools_of :
      ((term * Sort.t) list -> sort_env_set * (term list * term) list * formula) ->
      (term * Sort.t) list ->
      sort_env_set * (term list * term) list * formula
  end

  module type T_numType = sig
    type term
    type atom

    type fun_sym +=
      | Value of string * Ident.svar
      | NNeg of Ident.svar
      | NAdd of Ident.svar
      | NSub of Ident.svar
      | NMul of Ident.svar
      | NDiv of Ident.svar * Value.modulo
      | NRem of Ident.svar * Value.modulo
      | NPower of Ident.svar

    type pred_sym +=
      | NLeq of Ident.svar
      | NGeq of Ident.svar
      | NLt of Ident.svar
      | NGt of Ident.svar

    exception NotValue

    (** Construction *)

    val mk_value : ?info:info -> string -> term
    val mk_neg_value : ?info:info -> string -> term
    val mk_nneg : ?info:info -> term -> term
    val mk_nadd : ?info:info -> term -> term -> term
    val mk_nsub : ?info:info -> term -> term -> term
    val mk_nmul : ?info:info -> term -> term -> term
    val mk_ndiv : ?info:info -> Value.modulo -> term -> term -> term
    val mk_nrem : ?info:info -> Value.modulo -> term -> term -> term
    val mk_npower : ?info:info -> term -> term -> term
    val mk_ngeq : ?info:info -> term -> term -> atom
    val mk_nleq : ?info:info -> term -> term -> atom
    val mk_ngt : ?info:info -> term -> term -> atom
    val mk_nlt : ?info:info -> term -> term -> atom

    (** Destruction *)

    val let_value : term -> string * info
    val let_nneg : term -> term * info
    val let_nadd : term -> term * term * info
    val let_nsub : term -> term * term * info
    val let_nmul : term -> term * term * info
    val let_ndiv : term -> term * term * info
    val let_nrem : term -> term * term * info
    val let_npower : term -> term * term * info
    val let_ngeq : atom -> term * term * info
    val let_nleq : atom -> term * term * info
    val let_ngt : atom -> term * term * info
    val let_nlt : atom -> term * term * info

    (** Observation *)

    val is_nneg : term -> bool
    val is_nadd : term -> bool
    val is_nsub : term -> bool
    val is_nmul : term -> bool
    val is_ndiv : term -> bool
    val is_nrem : term -> bool
    val is_npower : term -> bool
    val is_ngeq : atom -> bool
    val is_nleq : atom -> bool
    val is_ngt : atom -> bool
    val is_nlt : atom -> bool
    val is_value : term -> bool

    (** Function Symbols *)

    val fsym_of_num_fsym : fun_sym -> Sort.t -> fun_sym
    val psym_of_num_psym : pred_sym -> Sort.t -> pred_sym
  end

  module type T_refType = sig
    type term
    type Sort.t += SRef of Sort.t
    type fun_sym += Ref of Sort.t | Deref of Sort.t | Update of Sort.t

    (** Construction *)

    val mk_ref : Sort.t -> term -> term
    val mk_deref : Sort.t -> term -> term
    val mk_update : Sort.t -> term -> term -> term

    (** Observation *)

    val is_ref_sort : Sort.t -> bool
    val eval_select : term -> term option
  end

  module type T_arrayType = sig
    type term
    type atom

    type fun_sym +=
      | AConst of Sort.t * Sort.t
      | AStore of Sort.t * Sort.t
      | ASelect of Sort.t * Sort.t
      | ALambda of sort_bind * Sort.t

    type Sort.t += SArray of Sort.t * Sort.t

    (** Sorts *)

    val is_sarray : Sort.t -> bool
    val mk_array_sort : Sort.t -> Sort.t -> Sort.t
    val of_arrow : Sort.t -> Sort.t
    val index_sort_of : Sort.t -> Sort.t
    val elem_sort_of : Sort.t -> Sort.t

    (** Construction *)

    val mk_const_array : Sort.t -> Sort.t -> term -> term
    val mk_store : Sort.t -> Sort.t -> term -> term -> term -> term
    val mk_select : Sort.t -> Sort.t -> term -> term -> term
    val mk_lambda : sort_bind -> Sort.t -> term -> term

    (* The array-lambda interface an abandoned branch built its quantified
       array work on, kept so that work can be picked up again.  It names the
       binder with a string and hands the binder back as a term, where the
       representation carries it in the symbol; these three are that interface
       expressed on today's representation and nothing more. *)
    val mk_lambda_array : Sort.t -> Sort.t -> string -> term -> term
    val let_lambda_array : term -> Sort.t * Sort.t * term * term * info
    val is_lambda_array : term -> bool
    val mk_select_app : term -> term list -> term
    val of_fvar_app : term -> term

    (** Destruction *)

    val let_store : term -> Sort.t * Sort.t * term * term * term * info
    val let_select : term -> Sort.t * Sort.t * term * term * info
    val let_lambda : term -> sort_bind * Sort.t * term * info

    (** Observation *)

    val is_store : term -> bool
    val is_select : term -> bool
    val is_lambda : term -> bool
    val eval_select : term -> term -> term option
    val non_stored : term -> term -> bool
  end

  (* SMT-LIB's parametric sequences: [(Seq s)] with [seq.len], [seq.nth],
     [seq.extract], [seq.++] and [seq.unit], which is what Z3's sequence solver
     decides and what a front end that models a Rust slice emits.

     This is NOT [T_trace], which shares almost every word of its name and is
     a different theory: there a sequence is a word over abstract string symbols
     with concatenation, quotients, prefix tests and regular-expression
     membership, it has no element sort and no length, indexing or subsequence,
     and it reaches Z3 as an UNINTERPRETED sort.  The two do not meet; check
     which one a function is about before extending it. *)
  module type T_seqType = sig
    type term
    type atom
    type Sort.t += SSeq of Sort.t

    type fun_sym +=
      | SqEmpty of Sort.t
      | SqUnit of Sort.t
      | SqConcat of Sort.t
      | SqLen of Sort.t
      | SqNth of Sort.t
      | SqExtract of Sort.t
      | SqStore of Sort.t

    (** Sorts *)

    val is_sseq : Sort.t -> bool
    val mk_seq_sort : Sort.t -> Sort.t
    val elem_sort_of : Sort.t -> Sort.t

    (** Construction *)

    val mk_empty : Sort.t -> term
    val mk_unit : Sort.t -> term -> term
    val mk_concat : Sort.t -> term -> term -> term
    val mk_len : Sort.t -> term -> term
    val mk_nth : Sort.t -> term -> term -> term
    val mk_extract : Sort.t -> term -> term -> term -> term
    val mk_store : Sort.t -> term -> term -> term -> term
    val store_expansion_of : Sort.t -> term -> term -> term -> term

    (** Observation *)

    val is_empty : term -> bool
    val is_unit : term -> bool
    val is_concat : term -> bool
    val is_len : term -> bool
    val is_nth : term -> bool
    val is_extract : term -> bool
    val is_store : term -> bool
  end

  module type T_tupleType = sig
    type term
    type atom
    type Sort.t += STuple of Sort.t list
    type fun_sym += TupleCons of Sort.t list | TupleSel of Sort.t list * int
    type pred_sym += IsTuple of Sort.t list | NotIsTuple of Sort.t list

    (** Sorts *)

    val let_stuple : Sort.t -> Sort.t list

    (** Construction *)

    val mk_tuple_cons : Sort.t list -> term list -> term
    val mk_tuple_sel : Sort.t list -> term -> int -> term
    val mk_is_tuple : Sort.t list -> term -> atom
    val mk_is_not_tuple : Sort.t list -> term -> atom

    (** Destruction *)

    val let_tuple_cons : term -> Sort.t list * term list * info
    val let_tuple_sel : term -> Sort.t list * int * term * info

    (** Observation *)

    val is_stuple : term -> bool
    val is_tuple_cons : term -> bool
    val is_tuple_sel : term -> bool
    val eval_select : term -> int -> term option
  end

  module type T_dtType = sig
    type term
    type atom
    type formula
    type dtenv
    type dt
    type dtcons
    type dtsel
    type flag

    type fun_sym +=
      | DTSel of string * dt * Sort.t
      | DTCons of string * Sort.t list * dt

    type pred_sym += IsCons of string * dt | NotIsCons of string * dt
    type Sort.t += SDT of dt | SUS of string * Sort.t list

    val params_of : Sort.t -> Sort.t list
    val is_sdt : Sort.t -> bool
    val is_sus : Sort.t -> bool
    val is_dt : Sort.t -> bool
    val is_codt : Sort.t -> bool
    val is_undef : Sort.t -> bool
    val is_finite_dt : ?his:Sort.t list -> Sort.t -> bool

    (** Construction *)

    val mk_cons : ?info:info -> dt -> string -> term list -> term
    val mk_sel : ?info:info -> dt -> string -> term -> term
    val mk_sel_by_cons : ?info:info -> dt -> string -> int -> term -> term
    val mk_is_cons : ?info:info -> dt -> string -> term -> atom
    val mk_is_not_cons : ?info:info -> dt -> string -> term -> atom
    val mk_dummy : Sort.t -> term
    val mk_dummy_for : Ident.tvar -> Sort.t -> term
    val dummy_name_for : Ident.tvar -> Sort.t -> Ident.tvar option

    (** Observation *)

    val is_cons : term -> bool
    val is_sel : term -> bool
    val is_is_cons : atom -> bool
    val is_is_not_cons : atom -> bool
    val sels_of_cons : fun_sym -> dtsel list
    val base_terms_of : dt -> term list
    val size_of_cons : term -> int
    val inst_unknown_sel_term : (term -> term) -> formula -> formula
    val eval_select : string -> dt -> term -> term option
  end

  module type DatatypeType = sig
    type term
    type formula
    type sel = Sel of string * Sort.t | InSel of string * string * Sort.t list
    type cons = { name : string; sels : sel list }
    type func = FCons of cons | FSel of sel
    type flag = FDt | FCodt | Undef | Alias of Sort.t
    type dt = { name : string; params : Sort.t list; conses : cons list }
    type t = { name : string; dts : dt list; flag : flag }

    (** Construction *)

    val mk_cons : ?sels:sel list -> string -> cons
    val mk_sel : string -> Sort.t -> sel
    val mk_insel : string -> string -> Sort.t list -> sel
    val mk_dt : string -> Sort.t list -> dt
    val make : string -> dt list -> flag -> t
    val mk_uninterpreted_datatype : ?numeral:int -> string -> t
    val mk_alias : ?params:Sort.t list -> string -> Sort.t -> t
    val enum_cons_terms : int -> Sort.t -> term Set.Poly.t -> term Set.Poly.t

    (** Observation *)

    val name_of_sel : sel -> string
    val sels_of_cons : cons -> sel list
    val name_of_cons : cons -> string
    val look_up_sel_of_cons : cons -> string -> sel option
    val name_of_dt : dt -> string
    val params_of_dt : dt -> Sort.t list
    val conses_of_dt : dt -> cons list
    val full_name_of_dt : dt -> string
    val name_of : t -> string
    val flag_of : t -> flag
    val dts_of : t -> dt list
    val look_up_dt : t -> string -> dt option
    val dt_of : t -> dt
    val conses_of : t -> cons list
    val base_conses_of : t -> cons list
    val sels_of : t -> sel list
    val params_of : t -> Sort.t list
    val look_up_cons : t -> string -> cons option
    val look_up_sel : t -> string -> sel option
    val look_up_cons_of_sel : t -> string -> cons option
    val look_up_func : t -> string -> func option
    val look_up_base_cons : t -> cons option
    val full_name_of : t -> string
    val structural_sort_key : Sort.t -> Sexp.t
    val instance_key : t -> string
    val instance_name : t -> string
    val short_name_of : t -> string
    val sort_of : t -> Sort.t
    val svs_of : t -> Ident.svar_set
    val evs_of : t -> Ident.evar_set
    val rvs_of : t -> Ident.rvar_set
    val pat_match_sort : t -> t -> opsig_subst * sort_subst * eff_subst
    val is_dt : t -> bool
    val is_codt : t -> bool
    val is_undef : t -> bool
    val is_alias : t -> bool
    val is_poly : t -> bool
    val is_base : t -> string -> bool
    val is_sel : sel -> bool
    val is_insel : sel -> bool
    val is_fcons : func -> bool
    val is_fsel : func -> bool

    (** Printing *)

    val str_of_sel : sel -> string
    val str_of_cons : cons -> string
    val str_of_flag : flag -> string
    val str_of : t -> string
    val full_str_of_sel : t -> sel -> string
    val full_str_of_cons : t -> cons -> string

    (** Transformation *)

    val update_name : t -> string -> t
    val update_dts : t -> dt list -> t
    val update_dt : t -> dt -> t
    val add_cons : t -> cons -> t
    val add_sel : cons -> sel -> cons
    val update_conses : t -> cons list -> t
    val update_params : t -> Sort.t list -> t

    (** Substitution *)

    val subst_sorts_dt : sort_subst -> dt -> dt
    val subst_conts_dt : eff_subst -> dt -> dt
    val subst_opsigs_dt : opsig_subst -> dt -> dt
    val subst_dt : opsig_subst * sort_subst * eff_subst -> dt -> dt
    val subst_sorts : sort_subst -> t -> t

    val with_changed_members_renamed : (string -> string) -> (unit -> 'a) -> 'a
    (** [with_changed_members_renamed f k] runs [k] with [subst_sorts]
        renaming every zero-arity member whose definition the substitution
        changes to [f name] (the datatype's own name too when it is that
        member's), and the [InSel] references to such a member with it; on
        return, on an exception included, [subst_sorts] answers to the
        original names again.  Scoped to the calling domain. *)

    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val subst : opsig_subst * sort_subst * eff_subst -> t -> t
    val fresh_conts_sort_dt : dt -> dt
    val fresh_rvs_sort_dt : dt -> dt
    val fresh_conts_sort : t -> t
    val fresh_rvs_sort : t -> t
    val fresh_of : t -> t
    (** [t] with its sort parameters renamed apart; [t] itself when no member
        of its group has a parameter *)

    val fresh_of_poly : t -> t
    (** the rebuild [fresh_of] performs when some member has a parameter,
        exposed so that a test can compare the two on a group with none *)

    (** Observation *)

    (* A nested field ([Tree]'s field of sort [(Lst Tree)]) holds a member of
       its own group by a reference variable, [member_ref_sort "Tree"], in
       place of the member's sort; [sort_of_sel] and [sorts_of_cons] give the
       field's sort with each reference replaced by the member's instance in
       the group asked, which is how every consumer should read a field. *)
    val member_ref_sort : string -> Sort.t
    val member_of_ref_sort : Sort.t -> string option
    val mentions_member_ref : Sort.t -> bool
    val sort_of_sel : t -> sel -> Sort.t
    val sorts_of_cons : t -> cons -> Sort.t list
    val sorts_of_cons_name : t -> string -> Sort.t list
    val full_dts_of : t -> dt list
    val is_finite : t -> bool
    val is_singleton : Sort.t -> bool
    val fsym_of_cons : t -> cons -> fun_sym
    val fsym_of_sel : t -> sel -> fun_sym
    val fsym_of_func : t -> func -> fun_sym
    val used_dt_and_sorts_of : t -> t Set.Poly.t * Sort.t Set.Poly.t

    val size_fun_of :
      t -> Ident.tvar * (sort_env_list * Sort.t * term * bool * formula)

    val with_reached_instances : t list -> t list

    val app_size_fun : t -> term -> term

    val is_structurally_comparable_sort : Sort.t -> bool
    (** whether OCaml's polymorphic comparison at this sort is [cmp_term]'s
        (see [cmp_fun_of]) *)

    val cmp_fun_var_of : t -> Ident.tvar

    val cmp_fun_of :
      t -> Ident.tvar * (sort_env_list * Sort.t * term * bool * formula)

    val cmp_term : Sort.t -> term -> term -> term
    val is_peano : t -> bool

    (** Datatypes *)

    val mk_name_of_sel : string -> int -> string
    val mk_unit_dt : unit -> t
    val mk_option_dt : unit -> t
    val mk_list_dt : unit -> t
    val mk_exn_dt : unit -> t
    val mk_unit : unit -> term
    val mk_unit_sort : unit -> Sort.t
    val is_unit_sort : Sort.t -> bool
    val is_option_sort : Sort.t -> bool
    val is_list_sort : Sort.t -> bool
    val is_exn_sort : Sort.t -> bool
  end

  module type T_stringType = sig
    type term
    type Sort.t += SString
    type fun_sym += StrConst of string

    val make : string -> term
    val let_string_const : term -> string * info
  end

  (* Finite and infinite TRACES: words over abstract event symbols, with
     concatenation, left and right quotients, prefix tests and
     regular-expression membership.  The theory of Nanjo, Unno, Koskinen and
     Terauchi, "A Fixpoint Logic and Dependent Effects for Temporal Property
     Verification", LICS 2018, pp. 759-768, which is where the [bool] comes
     from: it says whether the trace is finite.

     This is NOT [T_seq], SMT-LIB's parametric [(Seq s)].  A trace has no
     element sort, no length, no indexing and no subsequence; it is unreachable
     from SMT-LIB input, and it reaches Z3 as an UNINTERPRETED sort rather than
     through Z3's sequence solver.  The name is [T_trace], not one a few
     characters from [T_seq], because the two theories have nothing in
     common and their symbols must not collide on one name. *)
  module type T_traceType = sig
    type term
    type atom
    type Sort.t += STrace of bool

    type fun_sym +=
      | TrEpsilon
      | TrSymbol of string
      | TrConcat of bool
      | TrLeftQuotient of bool
      | TrRightQuotient of bool

    type pred_sym +=
      | IsPrefix of bool
      | NotIsPrefix of bool
      | TrInRegExp of bool * string Grammar.RegWordExp.t
      | NotTrInRegExp of bool * string Grammar.RegWordExp.t

    val mk_eps : unit -> term
    val mk_symbol : string -> term
    val mk_concat : fin:bool -> term -> term -> term
    val mk_is_prefix : bool -> term -> term -> atom
    val mk_is_not_prefix : bool -> term -> term -> atom
    val mk_is_in_regexp : bool -> string Grammar.RegWordExp.t -> term -> atom

    val mk_is_not_in_regexp :
      bool -> string Grammar.RegWordExp.t -> term -> atom
  end

  module type T_regexType = sig
    type term
    type atom
    type Sort.t += SRegEx

    type fun_sym +=
      | RegEmpty
      | RegFull
      | RegAllChar
      | RegEpsilon
      | RegStr
      | RegComplement
      | RegStar
      | RegPlus
      | RegOpt
      | RegConcat
      | RegUnion
      | RegInter

    type pred_sym += StrInRegExp | NotStrInRegExp

    val mk_empty : ?info:info -> unit -> term
    val mk_full : ?info:info -> unit -> term
    val mk_allchar : ?info:info -> unit -> term
    val mk_eps : ?info:info -> unit -> term
    val mk_str_to_re : ?info:info -> term -> term
    val mk_complement : ?info:info -> term -> term
    val mk_star : ?info:info -> term -> term
    val mk_plus : ?info:info -> term -> term
    val mk_opt : ?info:info -> term -> term
    val mk_concat : ?info:info -> term -> term -> term
    val mk_union : ?info:info -> term -> term -> term
    val mk_inter : ?info:info -> term -> term -> term
    val mk_str_in_regexp : ?info:info -> term -> term -> atom
    val mk_not_str_in_regexp : ?info:info -> term -> term -> atom
  end

  module type TermSubstType = sig
    type term
    type t = (Ident.tvar, term) Map.Poly.t

    val str_of : t -> string
    val make : name:string -> sort_env_list -> term list -> t
  end

  module type PredSubstType = sig
    type formula
    type t = (Ident.pvar, sort_env_list * formula) Map.Poly.t
  end

  module type FuncSubstType = sig
    type term
    type t = (Ident.tvar, sort_env_list * term) Map.Poly.t
  end

  module type FunEnvType = sig
    type term
    type formula

    type t =
      (Ident.tvar, sort_env_list * Sort.t * term * bool * formula) Map.Poly.t

    val mk_empty : unit -> t
    val defined_formula_of : t -> formula -> formula
    val str_of : t -> string
  end

  module type DTEnvType = sig
    type flag
    type datatype
    type dtfunc
    type formula
    type t = (string, datatype) Map.Poly.t

    val normalize_keys : t -> t
    val mk_empty : unit -> t
    val look_up_dt : t -> string -> datatype option
    val look_up_func : t -> string -> (datatype * dtfunc) option
    val look_up_dt_by_cons_name : t -> string -> datatype option
    val name_is_cons : t -> string -> bool
    val name_is_sel : t -> string -> bool
    val name_is_func : t -> string -> bool
    val str_of : t -> string
    val update_dt : t -> datatype -> t
    val update_dts : t -> datatype -> t
    val hide : t -> string Set.Poly.t -> t
    val force_merge : t -> t -> t
    val of_formula : formula -> t
    val of_formula_by_merges : formula -> t
    val of_formulas : formula list -> t
  end

  module type RandType = sig
    type term
    type formula
    type termSubst

    type t =
      | Uniform of term * term
      | Gauss of term * term
      | IntUniform of term * term

    val terms_of : t -> term list
    val mk_uniform : term -> term -> t
    val mk_gauss : term -> term -> t
    val mk_int_uniform : term -> term -> t
    val let_uniform : t -> term * term
    val let_gauss : t -> term * term
    val let_int_uniform : t -> term * term
    val subst : termSubst -> t -> t
    val subst_sorts : sort_subst -> t -> t
    val subst_conts : eff_subst -> t -> t
    val subst_opsigs : opsig_subst -> t -> t
    val sort_of : t -> Sort.t
    val str_of : t -> string
    val rename : Ident.tvar_map -> t -> t
    val mk_uniform_bounds : Ident.tvar list -> t -> formula
  end
end

(* stored newest-first so that a registration is an O(1) prepend inside the
   compare-and-set loop below (an append re-copied the whole list on every
   contended attempt); [get] restores registration order *)
let dummy_term_senv = Atomic.make []
let get_dummy_term_senv () = List.rev (Atomic.get dummy_term_senv)
(* [dummy_term_generation] counts the replacements of the list: an entry
   [add_dummy_term] made stays in the list until the next replacement, so a
   caller that recorded the generation it read before adding may skip adding
   again while the generation is unchanged ([LogicOld]'s default dummies of
   sort variables and uninterpreted sorts do).  The list is replaced before the
   count moves, so a generation read before an add never outlives the list the
   add went into. *)
let dummy_term_generation = Atomic.make 0 (* global-ok: counts replacements of the process-wide [dummy_term_senv] beside it, so it has that list's scope *)

let set_dummy_term_senv senv =
  Atomic.set dummy_term_senv (List.rev senv);
  Atomic.incr dummy_term_generation
let init_dummy_term_senv () = set_dummy_term_senv []

(* names are compared with [Ident.tvar_equal], the same equality as the
   polymorphic one on a [Tvar] but without its generic traversal: the list is
   scanned at every dummy an evaluation makes (a sequence literal's element
   sort, a constant array's index sort), and the scan was measured at a few
   percent of a whole run on an input whose sequences range over a sort
   variable *)
let is_dummy_term tvar sort =
  List.exists (get_dummy_term_senv ()) ~f:(fun (tvar1, sort1) ->
      Ident.tvar_equal tvar tvar1
      && match sort with Some sort -> Stdlib.(sort = sort1) | _ -> true)

(* compare-and-set with retry: this is written from Z3 model decoding in every
   solver domain, and [set (get () @ [x])] lost entries under contention.
   Membership is re-checked on
   every attempt so two domains adding the same dummy keep one entry. *)
let rec add_dummy_term tvar sort =
  let old = Atomic.get dummy_term_senv in
  if
    List.exists old ~f:(fun (tvar1, sort1) ->
        Ident.tvar_equal tvar tvar1 && Stdlib.(sort = sort1))
    (*&& (Sort.is_svar sort || Sort.is_arrow sort || T_dt.is_sus sort)*)
  then ()
  else if not (Atomic.compare_and_set dummy_term_senv old ((tvar, sort) :: old))
  then add_dummy_term tvar sort

(* Whether [Term.unify] solves a negated linear term ([-(x)], [-(x + c)],
   [-(c + x)], [-(x - c)], [-(c - x)]) for its variable.  Off by default, so
   such a term matches only itself, as before.  On, the unifier is more
   complete and still sound: each case binds [x] to the term that makes the
   two sides equal in every model.  Process-wide; the PCSat preprocessor sets
   it from its configuration when a solve starts, and a writer that runs
   later in the same process overrides it. *)
let unify_negated_linear = ref false

let unify_negated_linear_key : bool option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_unify_negated_linear_policy enabled f =
  let previous = Domain.DLS.get unify_negated_linear_key in
  Domain.DLS.set unify_negated_linear_key (Some enabled);
  Exn.protect ~f ~finally:(fun () ->
      Domain.DLS.set unify_negated_linear_key previous)

let unify_negated_linear_policy () =
  Option.value (Domain.DLS.get unify_negated_linear_key)
    ~default:!unify_negated_linear

(* With [share_let_passes] set, a scope of [with_shared_let_passes] makes
   [Term.alpha_rename_let], [Formula.alpha_rename_let],
   [Term.elim_let_with_unknowns], [Formula.elim_let_with_unknowns] and
   [Normalizer.normalize_let] remember, for every node they rebuild, the result under the renaming (or
   definition) map and the set of unknowns it was asked with, by physical
   identity of node and map ([PhysMemo]); a result is remembered only when
   computing it drew no fresh name.  So the passes return what they return
   without the scope, value for value and draw for draw, and a node shared by
   many formulas, or many times in one, is rebuilt once and stays shared:
   without the scope each pass turns a shared formula into a tree.  The
   tables live for the scope, in the domain that opened it; an inner scope
   uses the outer one; unset, the scope only runs its body. *)
let share_let_passes = Atomic.make false

let let_pass_policy_key : bool option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_let_pass_policy enabled f =
  let previous = Domain.DLS.get let_pass_policy_key in
  Domain.DLS.set let_pass_policy_key (Some enabled);
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set let_pass_policy_key previous)

let let_pass_policy () =
  Option.value (Domain.DLS.get let_pass_policy_key)
    ~default:(Atomic.get share_let_passes)

type let_pass_tables = {
  alpha_terms : PhysMemo.t;
  alpha_fmls : PhysMemo.t;
  elu_terms : PhysMemo.t;
  elu_fmls : PhysMemo.t;
  nl_terms : PhysMemo.t;
  nl_atoms : PhysMemo.t;
  nl_fmls : PhysMemo.t;
  el_terms : PhysMemo.t;  (* [Term.elim_let], under [share_elim_let] *)
  el_fmls : PhysMemo.t;  (* [Formula.elim_let], under [share_elim_let] *)
}

(* With [share_elim_let] set (off by default), a scope of the let passes
   (from [with_shared_let_passes] or [with_let_pass_scope]) also makes
   [Term.elim_let] and [Formula.elim_let] remember each node's result under
   the definition map it was asked with, both compared by physical identity,
   when computing it drew no fresh name -- the discipline of the other let
   passes, with the same consequence: the same values and draws, more shared.
   Why: inlining every [let] places a definition physically at each use, and
   a node below a shared definition was rebuilt once per path to it, so a
   problem whose lets nest (a helper inlined at every memory access, its
   arguments shared) became a tree that filled the memory.  Process-wide once
   set. *)
let share_elim_let = Atomic.make false (* global-ok: a configuration switch set once before solving (MuVal optimizer_shared_simplify), like share_let_passes *)

let let_pass_scope : let_pass_tables option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

(* [with_let_pass_scope f]: [with_shared_let_passes f] whatever
   [share_let_passes] says, for a caller whose own configuration asks for the
   scope; the same contract *)
let with_let_pass_scope f =
  match Stdlib.Domain.DLS.get let_pass_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set let_pass_scope
        (Some
           {
             alpha_terms = PhysMemo.create ();
             alpha_fmls = PhysMemo.create ();
             elu_terms = PhysMemo.create ();
             elu_fmls = PhysMemo.create ();
             nl_terms = PhysMemo.create ();
             nl_atoms = PhysMemo.create ();
             nl_fmls = PhysMemo.create ();
             el_terms = PhysMemo.create ();
             el_fmls = PhysMemo.create ();
           });
      Exn.protect ~f ~finally:(fun () ->
          Stdlib.Domain.DLS.set let_pass_scope None)

let with_shared_let_passes f =
  if not (let_pass_policy ()) then f () else with_let_pass_scope f

(* [clear_let_pass_tables ()]: empty the tables of this domain's scope of
   [with_shared_let_passes] (nothing when no scope is open), the scope staying
   open.  Exact between two passes ([PhysMemo.clear]): every later pass returns
   the same values with the same draws.  Why: the tables keep every node they
   were asked about, and its image, alive until the scope closes, so a scope
   that spans a pipeline of passes (the muCLP optimizer) holds each pass's
   input and intermediate results after the pass has returned, though a later
   pass is asked about the earlier one's output, not its input. *)
let clear_let_pass_tables () =
  match Stdlib.Domain.DLS.get let_pass_scope with
  | None -> ()
  | Some tb ->
      List.iter ~f:PhysMemo.clear
        [ tb.alpha_terms; tb.alpha_fmls; tb.elu_terms; tb.elu_fmls;
          tb.nl_terms; tb.nl_atoms; tb.nl_fmls; tb.el_terms; tb.el_fmls ]

(* [shared_memo_hits]: how many times a memo keyed by physical identity -- the
   simplifier's (formulas and terms) and the exact term conversion's, both
   directions -- served a stored image instead of computing one.  A count for
   tracing only (whether a scope of those memos changed any computation); no
   pass reads it, so it bears on no result.  Counted only in a scope, so a run
   that opens none never touches it. *)
let shared_memo_hits : int Atomic.t = Atomic.make 0 (* global-ok: a trace counter read only by a trace line *)

(* [without_shared_let_passes f]: [f ()] with this domain's scope of
   [with_shared_let_passes] closed during [f] and reopened, its tables as
   they were, afterwards; the let passes return the same values with the same
   draws as in the scope (their memo changes only sharing), and nothing they
   rebuild during [f] is kept alive by the tables. *)
let without_shared_let_passes f =
  match Stdlib.Domain.DLS.get let_pass_scope with
  | None -> f ()
  | Some _ as scope ->
      Stdlib.Domain.DLS.set let_pass_scope None;
      Exn.protect ~f ~finally:(fun () ->
          Stdlib.Domain.DLS.set let_pass_scope scope)

(* [with_shared_subst f]: [f ()] in a scope where [Term.subst_rfvs],
   [Atom.subst_rfvs] and [Formula.subst_rfvs] remember, for every node they
   rebuild, its image under the substitution map and the free variables of
   the map's range, by physical identity of node, map and range ([PhysMemo]);
   an image is remembered only when computing it drew no fresh name.  An
   image is a function of the node, the map and the range (a substitution
   reads nothing else), so a substitution in the scope returns what it
   returns without it, value for value and draw for draw; only the sharing
   differs.  Why: a substitution walks its input as a tree, so a node it
   meets on several paths -- an argument term an earlier substitution placed
   at every occurrence of a parameter -- was rebuilt once per path, and
   substituting again into the result (inlining a predicate whose body
   already holds its callees' inlined bodies) multiplied the copies by the
   occurrence counts along the chain.  The tables live for the scope, in the
   domain that opened it; an inner scope uses the outer one.

   The scope also keeps, for every term node a substitution meets, a summary
   of the names spelled in it ([Term.subst_summary]: one bit per name of a
   variable or a function variable, one per name a binder binds, a node
   holding a formula marked as holding every name), and a term substitution
   returns a node whose summary shows no key of the map and no binder the
   range's free variables could clash with as the node itself, without
   walking it.  Exact: such a node has no free occurrence of a key and no
   binder the walk would rename, so the walk would rebuild an equal value and
   draw no fresh name.  Why: the existential encoding of the muCLP quantifier
   elimination renames each eliminated binder in its body under a new map,
   so the memo above (keyed by the map) never hits from one existential to
   the next, and the walk of the body's large terms that mention none of the
   renamed binders took 96 % of a run (SV-COMP uthash_SAX_test3-2,
   unreach-call). *)
type subst_tables = {
  st_terms : PhysMemo.t;
  st_atoms : PhysMemo.t;
  st_fmls : PhysMemo.t;
  st_tsort : PhysMemo.t;  (* [Formula.complete_tsort], keyed by node and map *)
  st_sum : PhysMemo.t;
      (* [Term.subst_summary] of each term node asked about, for the scope *)
  mutable st_keys : (Stdlib.Obj.t * int) option;
      (* the last map asked about (physically) and its keys' name bits *)
  mutable st_rfvs : (Stdlib.Obj.t * int) option;
      (* the last range-variable set asked about (the lazy value,
         physically) and its name bits *)
}

let subst_scope : subst_tables option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

(* [with_shared_negs f]: [f ()] with this domain's [Term.subst_negs_scoped]
   and [Formula.subst_negs_scoped] remembering each node's result for the
   predicate set and the blocked set it was computed under (all three compared
   by physical identity), so that a node met again on another path is not
   rebuilt and its result stays one block.  Exact: both functions are pure
   (they draw no name and read no mutable state), so a remembered result is
   the value a recomputation would build; only the sharing differs.  A scope
   inside a scope uses the outer one; the tables are dropped when [f] ends.
   Why: the dual of a muCLP whose bodies share large parts (the optimizer's
   pass-through inlining output) was built as a tree, gigabytes on SV-COMP
   memory-safety inputs. *)
(* A CHECK, NOT A PASS: with COAR_SHARE_CHECK set, [share_checked what
   ~plain ~shared] computes [plain ()] and then, from the same state of the
   fresh-name counters, [shared ()], and prints one stderr line
   "[share-check] WHAT same" or "... DIFF" comparing the two values and the
   counters after them; it returns [shared ()]'s value.  Unset (or while
   fresh names are replayed) it only runs [shared ()].  For measuring that a
   sharing-keeping rewrite of a pass returns what the pass returned.
   The rewind is process-wide, so the window (both runs and the reading of
   the counters) is one [Ident.with_exclusive_draws]: without it the other
   solver domain (MuVal's primal against its dual) drew names inside the
   window, so the two runs drew different names with the counters after
   them sometimes equal by coincidence, and the rewind handed a name out
   twice, which gave two binders of one returned formula one name. *)
let share_check = Option.is_some (Stdlib.Sys.getenv_opt "COAR_SHARE_CHECK")
let () = if share_check then Ident.enable_draw_gate ()

let share_checked ?show what ~plain ~shared =
  if (not share_check) || Ident.replaying_fresh_names () then shared ()
  else
    Ident.with_exclusive_draws @@ fun () ->
    let counters =
      Ident.
        [ tvar_count; dontcare_count; dummy_tvar_count; svar_count;
          evar_count; rvar_count; pvar_count; parameter_cout;
          head_arg_count ]
    in
    let before = List.map counters ~f:Atomic.get in
    let r_old = plain () in
    let after_old = List.map counters ~f:Atomic.get in
    List.iter2_exn counters before ~f:Atomic.set;
    let r_new = shared () in
    let after_new = List.map counters ~f:Atomic.get in
    let same =
      List.equal Int.equal after_old after_new
      && (try Stdlib.compare r_old r_new = 0 with Invalid_argument _ -> false)
    in
    Stdlib.Printf.eprintf "[share-check] %s %s\n%!" what
      (if same then "same" else "DIFF");
    (if not same then
       let counters_same = List.equal Int.equal after_old after_new in
       Stdlib.Printf.eprintf "[share-check-detail] %s counters=%s\n%!" what
         (if counters_same then "same" else
            String.concat ~sep:","
              (List.map2_exn after_old after_new ~f:(fun a b ->
                   Stdlib.Printf.sprintf "%d/%d" a b)));
       match show with
       | None -> ()
       | Some show ->
           let a = show r_old and b = show r_new in
           let n = Int.min (String.length a) (String.length b) in
           let rec first i = if i < n && Char.equal a.[i] b.[i] then first (i + 1) else i in
           let i = first 0 in
           let cut x = String.sub x ~pos:(Int.max 0 (i - 300))
               ~len:(Int.min (String.length x - Int.max 0 (i - 300)) 900) in
           Stdlib.Printf.eprintf "[share-check-detail] %s strings %s at %d\nOLD: %s\nNEW: %s\n%!"
             what (if String.equal a b then "equal" else "differ") i (cut a) (cut b));
    r_new

(* [with_shared_subst_preds f]: [f ()] with this domain's [Term.subst_preds]
   and [Formula.subst_preds] remembering each node's result for the predicate
   substitution it was computed under (both compared by physical identity),
   stored only when computing it drew no fresh name ([PhysMemo.memo]).
   Exact: the result is a function of the node, the substitution and state
   these functions do not change (a cache of each substitution's free
   variables, itself exact), so a remembered result is the value a
   recomputation would build, and a skipped computation drew no name.  Only
   the sharing differs.  A scope inside a scope uses the outer one.  Why: the
   muCLP reduction substitutes every predicate in bodies the optimizer's
   inlining shares on many paths, and built a tree (gigabytes on SV-COMP
   memory-safety inputs). *)
let preds_scope : (PhysMemo.t * PhysMemo.t) option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let with_shared_subst_preds f =
  match Stdlib.Domain.DLS.get preds_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set preds_scope
        (Some (PhysMemo.create (), PhysMemo.create ()));
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set preds_scope None)

(* [with_shared_rename f]: [f ()] with this domain's [Term.rename] and
   [Formula.rename] remembering each node's result for the renaming map it
   was computed under (both compared by physical identity, [PhysMemo]).
   Exact: a renaming is a pure function of the node and the map (it draws no
   name and reads no mutable state), so a remembered result is the value a
   recomputation would build; only the sharing differs.  A scope inside a
   scope uses the outer one.  Why: the muCLP reduction renames a predicate's
   arguments in a body the optimizer's inlining shares on many paths, and
   built a tree of it (gigabytes on an SV-COMP termination input). *)
let rename_scope : (PhysMemo.t * PhysMemo.t) option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let with_shared_rename f =
  match Stdlib.Domain.DLS.get rename_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set rename_scope
        (Some (PhysMemo.create (), PhysMemo.create ()));
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set rename_scope None)

(* [with_stepwise_subst_rename f]: [f clear] inside one scope of
   [with_shared_subst_preds] and of [with_shared_rename], where [clear ()]
   empties the tables of each of the two scopes this call opened itself and
   leaves alone a scope that was already open around it (an outer owner's
   entries are its own).  [clear] may be called only between two steps of
   [f]'s computation, when no substitution or renaming is in flight; there it
   is exact ([PhysMemo.clear]): every later step returns the same values with
   the same draws.  Why: a pipeline of steps each of which builds new
   substitution and renaming maps (the muCLP reduction's elimination of one
   least fixpoint after another) can never hit an entry of an earlier step,
   since entries are keyed by the map's physical identity, yet the tables keep
   every step's input and output alive until the scope closes -- gigabytes
   over a few hundred steps -- so emptying them per step loses no sharing. *)
let stepwise_clear_trace =
  Option.is_some (Stdlib.Sys.getenv_opt "COAR_STEPWISE_CLEAR_TRACE")

let with_stepwise_subst_rename f =
  let own_preds = Option.is_none (Stdlib.Domain.DLS.get preds_scope) in
  let own_rename = Option.is_none (Stdlib.Domain.DLS.get rename_scope) in
  (* a trace only (COAR_STEPWISE_CLEAR_TRACE): how many steps emptied how
     many entries; no computation reads them *)
  let steps = ref 0 and dropped = ref 0 in
  let r =
    with_shared_subst_preds @@ fun () ->
    with_shared_rename @@ fun () ->
    let clear_scope own key =
      if own then
        match Stdlib.Domain.DLS.get key with
        | None -> ()
        | Some (terms, fmls) ->
            if stepwise_clear_trace then
              dropped := !dropped + PhysMemo.length terms + PhysMemo.length fmls;
            PhysMemo.clear terms;
            PhysMemo.clear fmls
    in
    f (fun () ->
        incr steps;
        clear_scope own_preds preds_scope;
        clear_scope own_rename rename_scope)
  in
  if stepwise_clear_trace then
    Stdlib.Printf.eprintf
      "[stepwise-clear] owned=%b,%b steps=%d dropped=%d\n%!" own_preds
      own_rename !steps !dropped;
  r

(* [with_shared_tvs f]: [f ()] with this domain's [Term.tvs_of] and
   [Formula.tvs_of] reading each physically shared node of their argument
   once (a table that lives for that one call, so nothing is kept alive past
   it).  Exact: the free
   variables of a node are a function of the node alone (the bound ones are
   removed on the way up), and the per-node computation is the one the walk
   without the table makes, so the result is the same set.  Only inside a
   scope, because a table costs more than a tree walk on the small formulas
   most callers ask about.  Why: the muCLP optimizer asks for the free
   variables of every quantifier's body in a problem its inlining shares on
   many paths, and those walks took most of a 900 s SV-COMP run
   (uthash_SAX_test3-2, valid-memsafety). *)
let tvs_shared : bool Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> false)

let with_shared_tvs f =
  if Stdlib.Domain.DLS.get tvs_shared then f ()
  else (
    Stdlib.Domain.DLS.set tvs_shared true;
    Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set tvs_shared false))

(* [with_shared_pvs f]: [f ()] with this domain's [Formula.pvs_of]
   remembering its answer per formula it was asked about (by physical
   identity, [PhysMemo]) for the scope.  Exact: the predicate variables of a
   formula are a function of the formula alone (no name drawn, no mutable
   state read), so a remembered answer is the one a recomputation gives.  Only
   the formula asked about is remembered, not its subformulas, so the scope
   keeps one small set per question alive.  Why: the muCLP reduction asks it
   of every predicate body once per fixpoint block it eliminates, on bodies
   that stay physically the same from one block to the next. *)
let pvs_scope : PhysMemo.t option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let with_shared_pvs f =
  match Stdlib.Domain.DLS.get pvs_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set pvs_scope (Some (PhysMemo.create ()));
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set pvs_scope None)

(* [with_shared_quantifier_free f]: [f ()] with this domain's
   [Term.is_quantifier_free] and [Formula.is_quantifier_free] remembering
   each node's answer for the scope (both by physical identity,
   [PhysMemo]).  Exact: the answer is a function of the node alone (no name
   is drawn, no mutable state read), so a remembered answer is the one a
   recomputation gives.  Why: the existential encoding of a fixpoint problem
   asks it of every subformula on its way down a body the optimizer's
   inlining shares, which read the shared terms as trees once per level
   (most of a 900 s SV-COMP run, uthash_SAX_test3-2, unreach-call). *)
let qf_scope : (PhysMemo.t * PhysMemo.t) option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let with_shared_quantifier_free f =
  match Stdlib.Domain.DLS.get qf_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set qf_scope
        (Some (PhysMemo.create (), PhysMemo.create ()));
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set qf_scope None)

(* [mentions_scope]: while [Formula.cnf_of] runs, a table remembering
   [Formula.mentions_none_of]'s answer per formula node and unknown set (both
   by physical identity).  See [Formula.cnf_of]. *)
let mentions_scope : PhysMemo.t option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let negs_scope : (PhysMemo.t * PhysMemo.t) option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let with_shared_negs f =
  match Stdlib.Domain.DLS.get negs_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set negs_scope
        (Some (PhysMemo.create (), PhysMemo.create ()));
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set negs_scope None)

let with_shared_subst f =
  match Stdlib.Domain.DLS.get subst_scope with
  | Some _ -> f ()
  | None ->
      Stdlib.Domain.DLS.set subst_scope
        (Some
           {
             st_terms = PhysMemo.create_small ();
             st_atoms = PhysMemo.create_small ();
             st_fmls = PhysMemo.create_small ();
             st_tsort = PhysMemo.create_small ();
             st_sum = PhysMemo.create ();
             st_keys = None;
             st_rfvs = None;
           });
      Exn.protect ~f ~finally:(fun () -> Stdlib.Domain.DLS.set subst_scope None)

(* [size_add a b] and [size_sum]: [a + b] and a list's sum for the
   non-negative node counts of [expanded_size], saturating at [max_int].  The
   expansion of a chain of [let]s each used twice doubles per link, so its
   size can pass [max_int] while the value as written is small (a
   chc-comp 2019 lra-ts input of 48,192 written nodes): an ordinary sum then
   wraps to a negative number, which a size bound reads as "small". *)
let size_add a b = if a > Int.max_value - b then Int.max_value else a + b
let size_sum l ~f = List.fold l ~init:0 ~f:(fun acc x -> size_add acc (f x))

(* A COUNT, NOT A PASS: with [COAR_AST_SIZE_CENSUS] set, every outermost call
   of [Term/Atom/Formula.ast_size] also computes [expanded_size] and, where the
   two differ, prints one stderr line [ast-size-census] with the value's kind,
   both counts and the two innermost callers outside the size functions (from
   the call stack, so a binary built with debug information names file:line).
   Nested calls (one size function calling another) are not reported on their
   own.  A positive integer as the variable's value prints that many callers
   instead of two, for a caller reached through a [Lazy] or a closure.  Unset, the only cost is one test of a boolean read at start-up; set or
   not, the value returned is the legacy count, so no decision changes. *)
module AstSizeCensus = struct
  let setting = Stdlib.Sys.getenv_opt "COAR_AST_SIZE_CENSUS"
  let enabled = Option.is_some setting

  let n_callers =
    match Option.bind setting ~f:Stdlib.int_of_string_opt with
    | Some n when n > 0 -> n
    | _ -> 2
  let depth = Stdlib.Domain.DLS.new_key (fun () -> ref 0)

  let callers () =
    let skip name =
      String.is_substring name ~substring:"ast_size"
      || String.is_substring name ~substring:"AstSizeCensus"
    in
    match
      Stdlib.Printexc.backtrace_slots (Stdlib.Printexc.get_callstack (24 + n_callers))
    with
    | None -> "?"
    | Some slots ->
        Array.to_list slots
        |> List.filter_map ~f:(fun slot ->
               match
                 ( Stdlib.Printexc.Slot.name slot,
                   Stdlib.Printexc.Slot.location slot )
               with
               | Some name, Some loc when not (skip name) ->
                   Some
                     (Printf.sprintf "%s:%d" loc.Stdlib.Printexc.filename
                        loc.Stdlib.Printexc.line_number)
               | None, Some loc ->
                   Some
                     (Printf.sprintf "%s:%d" loc.Stdlib.Printexc.filename
                        loc.Stdlib.Printexc.line_number)
               | _ -> None)
        |> (fun l -> List.take l n_callers)
        |> String.concat ~sep:" <- "

  let wrap kind raw expanded x =
    if not enabled then raw x
    else
      let d = Stdlib.Domain.DLS.get depth in
      if !d > 0 then raw x
      else (
        incr d;
        let n, e =
          Exn.protect
            ~f:(fun () -> (raw x, expanded x))
            ~finally:(fun () -> decr d)
        in
        if n <> e then
          Stdlib.prerr_string
            (Printf.sprintf "[ast-size-census] %s legacy=%d expanded=%d at %s\n"
               kind n e (callers ()));
        n)
end

(* [Term.pred_subst_free_vars]'s per-domain memo; off only for the property
   check comparing the memo with recomputation *)
let pred_subst_free_memo_on = Atomic.make true

module rec Term :
  (Type.TermType
    with type atom := Atom.t
     and type formula := Formula.t
     and type termSubst := TermSubst.t
     and type predSubst := PredSubst.t
     and type funcSubst := FuncSubst.t
     and type dtenv := DTEnv.t) = struct
  type t =
    | Var of Ident.tvar * Sort.t * info
    | FunApp of fun_sym * t list * info
    | LetTerm of Ident.tvar * Sort.t * t * t * info

  (** Sorts *)

  let pred_to_sort_bind (pvar, sorts) =
    (Ident.pvar_to_tvar pvar (*ToDo*), Sort.mk_fun (sorts @ [ T_bool.SBool ]))

  let pred_to_sort_env = Set.Poly.map ~f:pred_to_sort_bind

  let pred_to_sort_env_map map =
    Map.rename_keys_and_drop_unused ~f:(fun p -> Some (Ident.pvar_to_tvar p))
    @@ Map.Poly.map map ~f:(fun sorts ->
        Sort.mk_fun @@ sorts @ [ T_bool.SBool ])

  let is_bool_sort = Stdlib.( = ) T_bool.SBool
  let is_int_sort = Stdlib.( = ) T_int.SInt
  let is_int_ref_sort = Stdlib.( = ) T_int.SRefInt
  let is_real_sort = Stdlib.( = ) T_real.SReal
  let is_bv_sort = function T_bv.SBV _ -> true | _ -> false
  let is_ir_sort s = is_int_sort s || is_real_sort s
  let is_irb_sort s = is_int_sort s || is_real_sort s || is_bv_sort s
  let is_tuple_sort s = match s with T_tuple.STuple _ -> true | _ -> false
  let is_dt_sort s = match s with T_dt.SDT _ -> true | _ -> false
  let is_array_sort = function T_array.SArray _ -> true | _ -> false
  let is_string_sort = Stdlib.( = ) T_string.SString
  let is_regex_sort = Stdlib.( = ) T_regex.SRegEx

  let rec occurs sv = function
    | Sort.SVar svar -> Ident.svar_equal sv svar
    | Sort.SArrow (s, c) -> occurs sv s || occurs_triple sv c
    | Sort.SPoly (svs, s) -> (not (Set.mem svs sv)) && occurs sv s
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        false
    | T_array.SArray (s1, s2) -> occurs sv s1 || occurs sv s2
    | T_seq.SSeq se -> occurs sv se
    | T_tuple.STuple sorts -> List.exists sorts ~f:(occurs sv)
    | T_dt.SDT dt -> List.exists (Datatype.params_of dt (*ToDo*)) ~f:(occurs sv)
    | T_dt.SUS (_, sorts) -> List.exists sorts ~f:(occurs sv)
    | T_int.SRefInt -> false
    | T_ref.SRef sort -> occurs sv sort
    | _ -> failwith "[occurs] unknown sort"

  and occurs_cont sv = function
    | Sort.(EVar _ | Pure) -> false
    | Sort.Eff (c1, c2) -> occurs_triple sv c1 || occurs_triple sv c2
    | _ -> failwith "occurs_cont"

  and occurs_opsig sv = function
    | Sort.OpSig (opmap, _) -> List.exists (ALMap.data opmap) ~f:(occurs sv)
    | _ -> failwith "occurs_opsig"

  and occurs_triple sv c =
    occurs_opsig sv c.op_sig || occurs sv c.val_type
    || occurs_cont sv c.cont_eff

  let rec str_of_triple c =
    let open Sort in
    if Sort.is_pure c.cont_eff then
      if Sort.is_empty_closed_opsig c.op_sig then str_of_sort c.val_type
      else sprintf "(%s |> %s)" (str_of_opsig c.op_sig) (str_of_sort c.val_type)
    else if Sort.is_empty_closed_opsig c.op_sig then
      sprintf "(%s / %s)" (str_of_sort c.val_type) (str_of_cont c.cont_eff)
    else
      sprintf "(%s |> %s / %s)" (str_of_opsig c.op_sig) (str_of_sort c.val_type)
        (str_of_cont c.cont_eff)

  and str_of_sort = function
    | Sort.SVar svar -> Ident.name_of_svar svar
    | Sort.SArrow (s, c) ->
        sprintf "%s -> %s"
          ((if Sort.is_arrow s || Term.is_array_sort s then String.paren
            else Fn.id)
          @@ str_of_sort s)
          (str_of_triple c)
    | Sort.SPoly (svs, s) ->
        if Set.is_empty svs then
          failwith "[str_of_sort.SPoly]" (*str_of_sort s*)
        else if Set.is_singleton svs then
          sprintf "forall %s. %s"
            (Ident.name_of_svar @@ Set.choose_exn svs)
            (str_of_sort s)
        else
          sprintf "forall (%s). %s"
            (String.concat_map_set ~sep:"," ~f:Ident.name_of_svar svs)
            (str_of_sort s)
    | T_bool.SBool -> "bool"
    | T_int.SInt -> "int"
    | T_real.SReal -> "real"
    | T_bv.SBV size -> sprintf "bv%s" (T_bv.str_of_size size)
    | T_fp.SFP f -> IeeeFloat.str_of_fmt f
    | T_string.SString -> "string"
    | T_trace.STrace true -> "fin_trace"
    | T_trace.STrace false -> "inf_trace"
    | T_regex.SRegEx -> "regex"
    | T_seq.SSeq se -> sprintf "seq(%s)" (str_of_sort se)
    | T_array.SArray (s1, s2) ->
        sprintf "%s ->> %s"
          ((if Sort.is_arrow s1 || Term.is_array_sort s1 then String.paren
            else Fn.id)
          @@ str_of_sort s1)
          (str_of_sort s2)
    | T_tuple.STuple sorts ->
        String.paren @@ String.concat_map_list ~sep:" * " sorts ~f:str_of_sort
    | T_dt.SDT t -> (*Datatype.str_of t*) Datatype.full_name_of t
    | T_dt.SUS (name, args) ->
        if List.is_empty args then name
        else
          sprintf "%s %s"
            (String.paren
            @@ String.concat_map_list ~sep:", " args ~f:Term.str_of_sort)
            name
    | T_int.SRefInt -> "int*"
    | T_ref.SRef s -> String.paren (str_of_sort s) ^ " ref"
    | _ -> failwith "[str_of_sort] unknown sort"

  and str_of_cont = function
    | Sort.EVar evar -> Ident.name_of_evar evar
    | Sort.Pure -> "_"
    | Sort.Eff (c1, c2) ->
        sprintf "%s => %s" (str_of_triple c1) (str_of_triple c2)
    | _ -> failwith "[str_of_cont] unknown control effect"

  and str_of_opsig = function
    | Sort.OpSig (map, rho_opt) ->
        let str_map =
          String.concat_map_list (ALMap.to_alist map) ~sep:", "
            ~f:(fun (op, sort) -> sprintf "%s: %s" op (str_of_sort sort))
        in
        let str_rho =
          match rho_opt with
          | Some rvar -> " | " ^ Ident.name_of_rvar rvar
          | None -> ""
        in
        sprintf "{%s%s}" str_map str_rho
    | _ -> failwith "[str_of_opsig]"

  let rec short_name_of_sort = function
    | Sort.SVar svar -> "'" ^ Ident.name_of_svar svar
    | Sort.SArrow (s, c) ->
        sprintf "%s>%s%s%s"
          (if Sort.is_arrow s then String.paren @@ short_name_of_sort s
           else short_name_of_sort s)
          (if Sort.is_empty_opsig c.op_sig then "" else "_|>")
          (short_name_of_sort c.val_type)
          (if Sort.is_pure c.cont_eff then "" else "/_")
    | Sort.SPoly (svs, s) ->
        if Set.is_empty svs then
          failwith "[short_name_of_sort.SPoly]" (*short_name_of_sort s*)
        else
          sprintf "forall %s. %s"
            (if Set.is_singleton svs then
               Ident.name_of_svar @@ Set.choose_exn svs
             else
               String.paren
               @@ String.concat_map_set ~sep:"," ~f:Ident.name_of_svar svs)
            (short_name_of_sort s)
    | T_bool.SBool -> "b"
    | T_int.SInt -> "i"
    | T_real.SReal -> "r"
    | T_bv.SBV _ -> "bv"
    | T_fp.SFP _ -> "fp"
    | T_string.SString -> "s"
    | T_trace.STrace true -> "ftr"
    | T_trace.STrace false -> "itr"
    | T_regex.SRegEx -> "re"
    | T_seq.SSeq se -> sprintf "sq%s" (short_name_of_sort se)
    | T_array.SArray (s1, s2) ->
        sprintf "%s>>%s"
          (if Term.is_array_sort s1 then String.paren @@ short_name_of_sort s1
           else short_name_of_sort s1)
          (str_of_sort s2)
    | T_tuple.STuple sorts -> String.concat_map_list sorts ~f:short_name_of_sort
    | T_dt.SDT dt -> Datatype.short_name_of dt
    | T_dt.SUS (name, _) -> "us_" ^ name
    | T_int.SRefInt -> "i*"
    | T_ref.SRef sort -> "&" ^ short_name_of_sort sort
    | _ -> failwith "[short_name_of_sort] unknown sort"

  (* The sorts [sort] is built from, itself included -- EXCEPT an array sort:
     the [SArray] arm adds its index and element sorts but not the array sort
     itself, so [Set.exists (sorts_of_sort s) ~f:T_array.is_sarray] is false
     for [s = SArray (Int, Int)].  A test for "contains an array" must match
     [SArray] itself rather than ask this set.  Sequence, tuple, datatype and
     reference sorts are included along with their parts. *)
  let sorts_of_sort sort =
    let rec inner visited sort =
      if Set.mem visited sort then visited
      else
        let visited' = Set.add visited sort in
        match sort with
        | T_array.SArray (s1, s2) -> inner (inner visited s1) s2
        | T_seq.SSeq se -> inner visited' se
        | T_tuple.STuple sorts -> List.fold sorts ~init:visited' ~f:inner
        | T_dt.SDT dt ->
            Datatype.conses_of dt
            |> List.concat_map ~f:(Datatype.sorts_of_cons dt)
            |> List.fold ~init:visited' ~f:inner
        | T_ref.SRef sort -> inner visited' sort
        | _ -> visited'
    in
    inner Set.Poly.empty sort

  let rec svs_of_cont = function
    | Sort.(EVar _ | Pure) -> Set.Poly.empty
    | Sort.Eff (c1, c2) -> Set.union (svs_of_triple c1) (svs_of_triple c2)
    | _ -> failwith "[svs_of_cont]"

  and svs_of_sort = function
    | Sort.SVar svar -> Set.Poly.singleton svar
    | Sort.SArrow (s, c) -> Set.union (svs_of_sort s) (svs_of_triple c)
    | Sort.SPoly (svs, s) -> Set.diff (svs_of_sort s) svs
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) -> Set.union (svs_of_sort s1) (svs_of_sort s2)
    | T_seq.SSeq se -> svs_of_sort se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:svs_of_sort sorts)
    | T_dt.SDT dt -> Datatype.svs_of dt
    | T_dt.SUS (_, sorts) -> Set.Poly.union_list (List.map ~f:svs_of_sort sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> svs_of_sort sort
    | _ -> failwith "[svs_of_sort] unknown sort"

  and svs_of_opsig = function
    | Sort.OpSig (map, _) ->
        Set.Poly.union_list @@ List.map (ALMap.data map) ~f:svs_of_sort
    | _ -> failwith "[svs_of_opsig]"

  and svs_of_triple c =
    Set.Poly.union_list
      [ svs_of_opsig c.op_sig; svs_of_sort c.val_type; svs_of_cont c.cont_eff ]

  let rec polar_svs_of_cont ~pos = function
    | Sort.(EVar _ | Pure) -> Set.Poly.empty
    | Sort.Eff (c1, c2) ->
        Set.union
          (polar_svs_of_triple ~pos:(not pos) c1)
          (polar_svs_of_triple ~pos c2)
    | _ -> failwith "[polar_svs_of_cont]"

  and polar_svs_of_sort ~pos = function
    | Sort.SVar svar -> if pos then Set.Poly.singleton svar else Set.Poly.empty
    | Sort.SArrow (s, c) ->
        Set.union
          (polar_svs_of_sort ~pos:(not pos) s)
          (polar_svs_of_triple ~pos c)
    | Sort.SPoly (svs, s) -> Set.diff (polar_svs_of_sort ~pos s) svs
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) ->
        Set.union
          (polar_svs_of_sort ~pos:(not pos) s1)
          (polar_svs_of_sort ~pos s2)
    | T_seq.SSeq se ->
        (* A sequence's element sort occurs positively: reading an element is
           the only way the sort is used, so unlike an array's index there is no
           argument position to flip the polarity at. *)
        polar_svs_of_sort ~pos se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:(polar_svs_of_sort ~pos) sorts)
    | T_dt.SDT dt -> Datatype.svs_of (*ToDo*) dt
    | T_dt.SUS (_, sorts) ->
        Set.Poly.union_list (List.map ~f:svs_of_sort (*ToDo*) sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> svs_of_sort (*ToDo*) sort
    | _ -> failwith "[polar_svs_of_sort] unknown sort"

  and polar_svs_of_opsig ~pos = function
    | Sort.OpSig (map, _) ->
        Set.Poly.union_list
        @@ List.map (ALMap.data map) ~f:(polar_svs_of_sort ~pos)
    | _ -> failwith "[polar_svs_of_opsig]"

  and polar_svs_of_triple ~pos c =
    Set.Poly.union_list
      [
        polar_svs_of_opsig ~pos:(not pos) c.op_sig;
        polar_svs_of_sort ~pos c.val_type;
        polar_svs_of_cont ~pos c.cont_eff;
      ]

  let rec evs_of_cont = function
    | Sort.EVar evar -> Set.Poly.singleton evar
    | Sort.Pure -> Set.Poly.empty
    | Sort.Eff (c1, c2) -> Set.union (evs_of_triple c1) (evs_of_triple c2)
    | _ -> failwith "[evs_of_cont]"

  and evs_of_sort = function
    | Sort.SVar _ -> Set.Poly.empty
    | Sort.SArrow (s, c) -> Set.union (evs_of_sort s) (evs_of_triple c)
    | Sort.SPoly (_, s) -> evs_of_sort s
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) -> Set.union (evs_of_sort s1) (evs_of_sort s2)
    | T_seq.SSeq se -> evs_of_sort se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:evs_of_sort sorts)
    | T_dt.SDT dt -> Datatype.evs_of dt
    | T_dt.SUS (_, sorts) -> Set.Poly.union_list (List.map ~f:evs_of_sort sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> evs_of_sort sort
    | _ -> failwith "[evs_of_sort] unknown sort"

  and evs_of_opsig = function
    | Sort.OpSig (map, _) ->
        Set.Poly.union_list @@ List.map (ALMap.data map) ~f:evs_of_sort
    | _ -> failwith "[evs_of_opsig]"

  and evs_of_triple c =
    Set.Poly.union_list
      [ evs_of_opsig c.op_sig; evs_of_sort c.val_type; evs_of_cont c.cont_eff ]

  let rec polar_evs_of_cont ~pos = function
    | Sort.EVar evar -> if pos then Set.Poly.singleton evar else Set.Poly.empty
    | Sort.Pure -> Set.Poly.empty
    | Sort.Eff (c1, c2) ->
        Set.union
          (polar_evs_of_triple ~pos:(not pos) c1)
          (polar_evs_of_triple ~pos c2)
    | _ -> failwith "[polar_evs_of_cont]"

  and polar_evs_of_sort ~pos = function
    | Sort.SVar _ -> Set.Poly.empty
    | Sort.SArrow (s, c) ->
        Set.union
          (polar_evs_of_sort ~pos:(not pos) s)
          (polar_evs_of_triple ~pos c)
    | Sort.SPoly (_, s) -> polar_evs_of_sort ~pos s
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) ->
        Set.union
          (polar_evs_of_sort ~pos:(not pos) s1)
          (polar_evs_of_sort ~pos s2)
    | T_seq.SSeq se ->
        (* A sequence's element sort occurs positively: reading an element is
           the only way the sort is used, so unlike an array's index there is no
           argument position to flip the polarity at. *)
        polar_evs_of_sort ~pos se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:(polar_evs_of_sort ~pos) sorts)
    | T_dt.SDT dt -> Datatype.evs_of (*ToDo*) dt
    | T_dt.SUS (_, sorts) ->
        Set.Poly.union_list (List.map ~f:evs_of_sort (*ToDo*) sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> evs_of_sort (*ToDo*) sort
    | _ -> failwith "[polar_evs_of_sort] unknown sort"

  and polar_evs_of_opsig ~pos = function
    | Sort.OpSig (map, _) ->
        Set.Poly.union_list
        @@ List.map (ALMap.data map) ~f:(polar_evs_of_sort ~pos)
    | _ -> failwith "[polar_evs_of_opsig]"

  and polar_evs_of_triple ~pos c =
    Set.Poly.union_list
      [
        polar_evs_of_opsig ~pos:(not pos) c.op_sig;
        polar_evs_of_sort ~pos c.val_type;
        polar_evs_of_cont ~pos c.cont_eff;
      ]

  let rec rvs_of_cont = function
    | Sort.(EVar _ | Pure) -> Set.Poly.empty
    | Sort.Eff (c1, c2) -> Set.union (rvs_of_triple c1) (rvs_of_triple c2)
    | _ -> failwith "[rvs_of_cont]"

  and rvs_of_sort = function
    | Sort.SVar _ -> Set.Poly.empty
    | Sort.SArrow (s, c) -> Set.union (rvs_of_sort s) (rvs_of_triple c)
    | Sort.SPoly (_, s) -> rvs_of_sort s
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) -> Set.union (rvs_of_sort s1) (rvs_of_sort s2)
    | T_seq.SSeq se -> rvs_of_sort se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:rvs_of_sort sorts)
    | T_dt.SDT dt -> Datatype.rvs_of dt
    | T_dt.SUS (_, sorts) -> Set.Poly.union_list (List.map ~f:rvs_of_sort sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> rvs_of_sort sort
    | _ -> failwith "[rvs_of_sort] unknown sort"

  and rvs_of_opsig = function
    | Sort.OpSig (map, rv_opt) ->
        Set.Poly.union_list
        @@ (match rv_opt with
           | Some rv -> Set.Poly.singleton rv
           | None -> Set.Poly.empty)
           :: List.map (ALMap.data map) ~f:rvs_of_sort
    | _ -> failwith "[rvs_of_opsig]"

  and rvs_of_triple c =
    Set.Poly.union_list
      [ rvs_of_opsig c.op_sig; rvs_of_sort c.val_type; rvs_of_cont c.cont_eff ]

  let rec polar_rvs_of_cont ~pos = function
    | Sort.(EVar _ | Pure) -> Set.Poly.empty
    | Sort.Eff (c1, c2) ->
        Set.union
          (polar_rvs_of_triple ~pos:(not pos) c1)
          (polar_rvs_of_triple ~pos c2)
    | _ -> failwith "[polar_rvs_of_cont]"

  and polar_rvs_of_sort ~pos = function
    | Sort.SVar _ -> Set.Poly.empty
    | Sort.SArrow (s, c) ->
        Set.union
          (polar_rvs_of_sort ~pos:(not pos) s)
          (polar_rvs_of_triple ~pos c)
    | Sort.SPoly (_, s) -> polar_rvs_of_sort ~pos s
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx ->
        Set.Poly.empty
    | T_array.SArray (s1, s2) ->
        Set.union
          (polar_rvs_of_sort ~pos:(not pos) s1)
          (polar_rvs_of_sort ~pos s2)
    | T_seq.SSeq se ->
        (* A sequence's element sort occurs positively: reading an element is
           the only way the sort is used, so unlike an array's index there is no
           argument position to flip the polarity at. *)
        polar_rvs_of_sort ~pos se
    | T_tuple.STuple sorts ->
        Set.Poly.union_list (List.map ~f:(polar_rvs_of_sort ~pos) sorts)
    | T_dt.SDT dt -> Datatype.rvs_of (*ToDo*) dt
    | T_dt.SUS (_, sorts) ->
        Set.Poly.union_list (List.map ~f:rvs_of_sort (*ToDo*) sorts)
    | T_int.SRefInt -> Set.Poly.empty
    | T_ref.SRef sort -> rvs_of_sort (*ToDo*) sort
    | _ -> failwith "[polar_rvs_of_sort] unknown sort"

  and polar_rvs_of_opsig ~pos = function
    | Sort.OpSig (map, rv_opt) ->
        Set.Poly.union_list
        @@ (match rv_opt with
           | Some rv -> if pos then Set.Poly.singleton rv else Set.Poly.empty
           | None -> Set.Poly.empty)
           :: List.map (ALMap.data map) ~f:(polar_rvs_of_sort ~pos)
    | _ -> failwith "[polar_rvs_of_opsig]"

  and polar_rvs_of_triple ~pos c =
    Set.Poly.union_list
      [
        polar_rvs_of_opsig ~pos:(not pos) c.op_sig;
        polar_rvs_of_sort ~pos c.val_type;
        polar_rvs_of_cont ~pos c.cont_eff;
      ]

  (* Datatype values compared by physical identity, so that a walk over a
     datatype's selector graph visits each shared value once.  Two values of
     one name that are not physically equal are different entries (they may
     differ after a substitution), so the name serves only as the hash. *)
  module DtPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = Datatype.t

    let equal = phys_equal
    let hash (t : Datatype.t) = String.hash t.name
  end)

  (** [dt_reaches_key map dt] is [true] iff some key of [map] occurs as a sort
      variable anywhere in the datatype value [dt]: in the parameters or in a
      selector's sort (a [Sel]'s return sort, an [InSel]'s arguments) of any
      member of its declaration group, in an alias's sort, and recursively in
      every datatype those sorts contain.  It over-approximates what a sort
      substitution can change -- a variable bound by an [SPoly] counts as an
      occurrence -- so [false] licenses returning [dt] unsubstituted.  Each
      datatype value is visited once per call (by physical identity), so the
      cost is linear in the size of the shared graph rather than in the tree
      it unfolds to; the table is local to the call, so the function is safe
      to run in several domains at once. *)
  let reaches_key map root =
    let visited = DtPhysTbl.create 16 in
    let exception Found in
    let rec sort = function
      | Sort.SVar svar -> if Map.Poly.mem map svar then raise Found
      | Sort.SArrow (s, c) ->
          sort s;
          triple c
      | Sort.SPoly (_, s) -> sort s
      | T_array.SArray (s1, s2) ->
          sort s1;
          sort s2
      | T_seq.SSeq se -> sort se
      | T_tuple.STuple sorts -> List.iter sorts ~f:sort
      | T_dt.SDT dt -> datatype dt
      | T_dt.SUS (_, args) -> List.iter args ~f:sort
      | T_ref.SRef s -> sort s
      | _ -> ()
    and triple (c : Sort.c) =
      (match c.op_sig with
      | Sort.OpSig (opmap, _) -> List.iter opmap ~f:(fun (_, s) -> sort s)
      | _ -> ());
      sort c.val_type;
      match c.cont_eff with
      | Sort.Eff (c1, c2) ->
          triple c1;
          triple c2
      | _ -> ()
    and datatype (t : Datatype.t) =
      if not (DtPhysTbl.mem visited t) then (
        DtPhysTbl.add visited t ();
        (match t.flag with Datatype.Alias s -> sort s | _ -> ());
        List.iter t.dts ~f:(fun (d : Datatype.dt) ->
            List.iter d.params ~f:sort;
            List.iter d.conses ~f:(fun (cons : Datatype.cons) ->
                List.iter cons.sels ~f:(function
                  | Datatype.Sel (_, s) -> sort s
                  | Datatype.InSel (_, _, args) -> List.iter args ~f:sort))))
    in
    try
      (match root with `Dt dt -> datatype dt | `Sort s -> sort s);
      false
    with Found -> true

  let dt_reaches_key map dt = reaches_key map (`Dt dt)

  (* [sort_reaches_key map s] is [dt_reaches_key] for any sort: [false]
     licenses reading [subst_sorts_sort map s] as [s] up to structural
     equality, since every variable that substitution can replace is one the
     walk visits *)
  let sort_reaches_key map s = reaches_key map (`Sort s)

  let rec subst_sorts_sort map = function
    | Sort.SVar svar -> (
        match Map.Poly.find map svar with Some s -> s | None -> Sort.SVar svar)
    | Sort.SArrow (s, c) ->
        Sort.SArrow (subst_sorts_sort map s, subst_sorts_triple map c)
    | Sort.SPoly (svs, s) ->
        Sort.SPoly (svs, subst_sorts_sort (Map.remove_keys_set map svs) s)
    (* | T_string.SString ->
       T_string.SString (*T_dt.SUS ("string", [])*)
       | T_trace.STrace true ->
       T_trace.STrace true(*T_dt.SUS ("fin_trace", [])*)
       | T_trace.STrace false ->
       T_trace.STrace false(*T_dt.SUS ("inf_trace", [])*) *)
    | T_array.SArray (s1, s2) ->
        T_array.SArray (subst_sorts_sort map s1, subst_sorts_sort map s2)
    | T_seq.SSeq se -> T_seq.SSeq (subst_sorts_sort map se)
    | T_tuple.STuple sorts ->
        T_tuple.STuple (List.map sorts ~f:(subst_sorts_sort map))
    (* An empty map is the identity, and it is checked here rather than left
       to the recursion because a datatype sort is not a tree of bounded size:
       each datatype value carries its whole declaration group, and every
       selector's sort carries the datatype it returns in the same way, so
       rebuilding one walks the selector chain.  [Datatype.subst_sorts] walks it
       twice per level (once through [update_params], whose maps are empty for
       a datatype without parameters, and once over the group's members), and
       [subst_sort] runs three such walks in sequence, so a chain of k datatypes
       each holding the next -- a tuple wrapped k times -- cost time exponential
       in k although nothing in it changes.  With the empty maps cut off the
       remaining walk is linear in the chain. *)
    (* A non-empty map that names no sort variable the datatype reaches is the
       identity too, and it is the common case: type inference applies its
       final substitution, whose keys are variables it created for terms, to
       every clause, and a declared datatype never mentions one.  Without this
       check each occurrence of a datatype sort was rebuilt as a tree although
       its selector graph is shared, and on an input with a few hundred
       datatypes referring to each other with fan-out the rebuilt copies
       exhausted memory.  The check walks the shared graph once
       ([dt_reaches_key]); when it fails, the rebuild below would have returned
       a structurally equal value, because every variable the rebuild can
       replace is one the walk visits (the parameters, and every selector's
       sort in every member of the group, nested datatypes included), and the
       parameter update then matches each parameter against itself, which
       yields empty maps. *)
    | T_dt.SDT dt as sort ->
        if Map.is_empty map || not (dt_reaches_key map dt) then sort
        else T_dt.SDT (Datatype.subst_sorts map dt)
    | T_dt.SUS (name, args) ->
        T_dt.SUS (name, List.map args ~f:(subst_sorts_sort map))
    | T_ref.SRef sort -> T_ref.SRef (subst_sorts_sort map sort)
    | sort (*ToDo*) -> sort (*failwith "subst_sorts_sort"*)

  and subst_sorts_cont map = function
    | Sort.(EVar _ | Pure) as e -> e
    | Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff (subst_sorts_triple map c1) (subst_sorts_triple map c2)
    | _ -> failwith "subst_sorts_cont"

  and subst_sorts_opsig map = function
    | Sort.OpSig (opmap, r) ->
        Sort.OpSig (ALMap.map opmap ~f:(subst_sorts_sort map), r)
    | _ -> failwith "subst_sorts_opsig"

  and subst_sorts_triple map c =
    {
      op_sig = subst_sorts_opsig map c.op_sig;
      val_type = subst_sorts_sort map c.val_type;
      cont_eff = subst_sorts_cont map c.cont_eff;
    }

  let rec subst_conts_sort map = function
    | Sort.SVar svar -> Sort.SVar svar
    | Sort.SArrow (s, c) ->
        Sort.SArrow (subst_conts_sort map s, subst_conts_triple map c)
    | T_array.SArray (s1, s2) ->
        T_array.SArray (subst_conts_sort map s1, subst_conts_sort map s2)
    | T_seq.SSeq se -> T_seq.SSeq (subst_conts_sort map se)
    | T_tuple.STuple sorts ->
        T_tuple.STuple (List.map sorts ~f:(subst_conts_sort map))
    | T_dt.SDT dt as sort ->
        if Map.is_empty map then sort
        else T_dt.SDT (Datatype.subst_conts map dt)
    | T_ref.SRef sort -> T_ref.SRef (subst_conts_sort map sort)
    | sort -> sort (*failwith "subst_conts_sort"*)

  and subst_conts_cont map = function
    | Sort.EVar evar -> (
        match Map.Poly.find map evar with Some e -> e | None -> Sort.EVar evar)
    | Sort.Pure -> Sort.Pure
    | Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff (subst_conts_triple map c1) (subst_conts_triple map c2)
    | _ -> failwith "subst_conts_cont"

  and subst_conts_opsig map = function
    | Sort.OpSig (opmap, r) ->
        Sort.OpSig (ALMap.map opmap ~f:(subst_conts_sort map), r)
    | _ -> failwith "subst_conts_opsig"

  and subst_conts_triple map c =
    {
      op_sig = subst_conts_opsig map c.op_sig;
      val_type = subst_conts_sort map c.val_type;
      cont_eff = subst_conts_cont map c.cont_eff;
    }

  let rec subst_opsigs_sort map = function
    | Sort.SVar svar -> Sort.SVar svar
    | Sort.SArrow (s, c) ->
        Sort.SArrow (subst_opsigs_sort map s, subst_opsigs_triple map c)
    | T_array.SArray (s1, s2) ->
        T_array.SArray (subst_opsigs_sort map s1, subst_opsigs_sort map s2)
    | T_seq.SSeq se -> T_seq.SSeq (subst_opsigs_sort map se)
    | T_tuple.STuple sorts ->
        T_tuple.STuple (List.map sorts ~f:(subst_opsigs_sort map))
    | T_dt.SDT dt as sort ->
        if Map.is_empty map then sort
        else T_dt.SDT (Datatype.subst_opsigs map dt)
    | T_ref.SRef sort -> T_ref.SRef (subst_opsigs_sort map sort)
    | sort -> sort (*failwith "subst_opsigs_sort"*)

  and subst_opsigs_cont map = function
    | Sort.(EVar _ | Pure) as e -> e
    | Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff
          (subst_opsigs_triple map c1)
          (subst_opsigs_triple map c2)
    | _ -> failwith "subst_opsigs_cont"

  (* Substituting [{m2 | r'}] for the row variable of [{m | r}] gives
     [{m U m2 | r'}], where [U] is the union of two finite maps defined only
     where they agree (their join): an operation listed on both sides with the
     same signature is kept once.  This is not disjoint extension, which would
     refuse every shared operation and would need the solver to record that
     [r] lacks the operations of [m]; under the join no such record is
     needed.  An operation listed on both sides with two different signatures
     has no union: this raises [Failure] with a message starting with
     [row_conflict_prefix] that names the row, the operation and both
     signatures, so that a caller can tell this failure from others and
     report it as a refusal. *)
  and subst_opsigs_opsig map = function
    | Sort.OpSig (opmap, None) ->
        Sort.OpSig (ALMap.map opmap ~f:(subst_opsigs_sort map), None)
    | Sort.OpSig (opmap, Some rvar) -> (
        match Map.Poly.find map rvar with
        | Some (Sort.OpSig (opmap2, r_opt)) -> (
            let opmap1 = ALMap.map opmap ~f:(subst_opsigs_sort map) in
            match
              List.find_map opmap1 ~f:(fun (op, s1) ->
                  match List.Assoc.find opmap2 ~equal:String.equal op with
                  | Some s2 when Stdlib.(s1 <> s2) -> Some (op, s1, s2)
                  | _ -> None)
            with
            | Some (op, s1, s2) ->
                failwith
                @@ sprintf
                     "%srow %s would contain %s with two different \
                      signatures, %s and %s"
                     row_conflict_prefix (Ident.name_of_rvar rvar) op
                     (str_of_sort s1) (str_of_sort s2)
            | None -> Sort.OpSig (ALMap.force_merge opmap1 opmap2, r_opt))
        | None ->
            Sort.OpSig (ALMap.map opmap ~f:(subst_opsigs_sort map), Some rvar)
        | _ -> failwith "subst_opsigs_opsig")
    | _ -> failwith "subst_opsigs_opsig"

  and subst_opsigs_triple map c =
    {
      op_sig = subst_opsigs_opsig map c.op_sig;
      val_type = subst_opsigs_sort map c.val_type;
      cont_eff = subst_opsigs_cont map c.cont_eff;
    }

  let subst_sort (omap, smap, emap) sort =
    subst_opsigs_sort omap @@ subst_conts_sort emap
    @@ subst_sorts_sort smap sort

  let subst_cont (omap, smap, emap) eff =
    subst_opsigs_cont omap @@ subst_conts_cont emap @@ subst_sorts_cont smap eff

  let subst_opsig (omap, smap, emap) opsig =
    subst_opsigs_opsig omap @@ subst_conts_opsig emap
    @@ subst_sorts_opsig smap opsig

  let subst_triple maps c =
    Sort.
      {
        op_sig = subst_opsig maps c.op_sig;
        val_type = subst_sort maps c.val_type;
        cont_eff = subst_cont maps c.cont_eff;
      }

  let subst_all (omap, smap, emap) term =
    Term.subst_opsigs omap @@ Term.subst_conts emap
    @@ Term.subst_sorts smap term

  let rec fresh_conts_sort = function
    | Sort.SVar svar -> Sort.SVar svar
    | Sort.SArrow (s, c) ->
        Sort.SArrow
          (fresh_conts_sort s, Sort.mk_fresh_triple_from_sort c.val_type)
    | Sort.SPoly (svs, s) -> Sort.SPoly (svs, s)
    | ( T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
      | T_trace.STrace _ | T_regex.SRegEx ) as s ->
        s
    | T_array.SArray (s1, s2) ->
        T_array.SArray (fresh_conts_sort s1, fresh_conts_sort s2)
    | T_seq.SSeq se -> T_seq.SSeq (fresh_conts_sort se)
    | T_tuple.STuple sorts ->
        T_tuple.STuple (List.map ~f:fresh_conts_sort sorts)
    | T_dt.SDT dt -> T_dt.SDT (Datatype.fresh_conts_sort dt)
    | T_dt.SUS (name, sorts) ->
        T_dt.SUS (name, List.map ~f:fresh_conts_sort sorts)
    | T_int.SRefInt -> T_int.SRefInt
    | T_ref.SRef sort -> T_ref.SRef (fresh_conts_sort sort)
    | _ -> failwith "[fresh_conts_sort] unknown sort"

  let rec fresh_rvs_cont = function
    | Sort.(EVar _ | Pure) as e -> e
    | Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff (fresh_rvs_triple c1) (fresh_rvs_triple c2)
    | _ -> failwith "fresh_rvs_cont"

  and fresh_rvs_sort = function
    | Sort.SVar _ as s -> s
    | Sort.SArrow (s, c) -> Sort.SArrow (fresh_rvs_sort s, fresh_rvs_triple c)
    | Sort.SPoly (svs, s) -> Sort.SPoly (svs, fresh_rvs_sort s)
    | ( T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _ | T_fp.SFP _ | T_string.SString
      | T_trace.STrace _ | T_regex.SRegEx ) as s ->
        s
    | T_array.SArray (s1, s2) ->
        T_array.SArray (fresh_rvs_sort s1, fresh_rvs_sort s2)
    | T_seq.SSeq se -> T_seq.SSeq (fresh_rvs_sort se)
    | T_tuple.STuple sorts -> T_tuple.STuple (List.map ~f:fresh_rvs_sort sorts)
    | T_dt.SDT dt -> T_dt.SDT (Datatype.fresh_rvs_sort dt)
    | T_dt.SUS (name, sorts) -> T_dt.SUS (name, List.map ~f:fresh_rvs_sort sorts)
    | T_int.SRefInt -> T_int.SRefInt
    | T_ref.SRef sort -> T_ref.SRef (fresh_rvs_sort sort)
    | _ -> failwith "[fresh_rvs_sort] unknown sort"

  and fresh_rvs_opsig = function
    | Sort.OpSig (map, _) ->
        Sort.OpSig
          (ALMap.map map ~f:fresh_rvs_sort, Some (Ident.mk_fresh_rvar ()))
    | _ -> failwith "fresh_rvs_opsig"

  and fresh_rvs_triple c =
    {
      op_sig = fresh_rvs_opsig c.op_sig;
      val_type = fresh_rvs_sort c.val_type;
      cont_eff = fresh_rvs_cont c.cont_eff;
    }

  (* Exact equality for supported sorts without following comparator closures
     embedded in [SPoly].  An unknown extensible sort is equal when it is the
     same value; otherwise declining lets the caller's ordinary mismatch path
     handle it.  Asynchronous control exceptions must retain their meaning. *)
  let equal_sort sort1 sort2 =
    phys_equal sort1 sort2
    || try
         Sexp.equal
           (Datatype.structural_sort_key sort1)
           (Datatype.structural_sort_key sort2)
       with exn when not (Common.Timer.is_async exn) -> false

  let rec pat_match_sort sort1 sort2 =
    if equal_sort sort1 sort2 then
      (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
    else
      match (sort1, sort2) with
      | Sort.SVar svar, sort | sort, Sort.SVar svar (*ToDo*) ->
          (Map.Poly.empty, Map.Poly.singleton svar sort, Map.Poly.empty)
      | Sort.SArrow (s1, c1), Sort.SArrow (s2, c2) ->
          let omap1, smap1, emap1 = pat_match_sort s1 s2 in
          let omap2, smap2, emap2 = pat_match_triple c1 c2 in
          ( Map.force_merge omap1 omap2,
            Map.force_merge smap1 smap2,
            Map.force_merge emap1 emap2 )
      | Sort.SPoly (svs1, s1), Sort.SPoly (svs2, s2) when Set.equal svs1 svs2 ->
          pat_match_sort s1 s2
      | T_seq.SSeq se1, T_seq.SSeq se2 -> pat_match_sort se1 se2
      | T_array.SArray (s11, s12), T_array.SArray (s21, s22) ->
          let omaps, smaps, emaps =
            List.unzip3
            @@ List.map2_exn [ s11; s12 ] [ s21; s22 ] ~f:pat_match_sort
          in
          ( Map.force_merge_list omaps,
            Map.force_merge_list smaps,
            Map.force_merge_list emaps )
      | T_tuple.STuple sorts1, T_tuple.STuple sorts2 ->
          let omaps, smaps, emaps =
            List.unzip3 @@ List.map2_exn sorts1 sorts2 ~f:pat_match_sort
          in
          ( Map.force_merge_list omaps,
            Map.force_merge_list smaps,
            Map.force_merge_list emaps )
      | T_dt.SDT dt1, T_dt.SDT dt2 -> Datatype.pat_match_sort dt1 dt2
      | T_dt.SUS (name1, sorts1), T_dt.SUS (name2, sorts2)
        when String.(name1 = name2) ->
          let omaps, smaps, emaps =
            List.unzip3 @@ List.map2_exn sorts1 sorts2 ~f:pat_match_sort
          in
          ( Map.force_merge_list omaps,
            Map.force_merge_list smaps,
            Map.force_merge_list emaps )
      | T_dt.SDT dt1, T_dt.SUS (name2, sorts2) when String.(dt1.name = name2) ->
          let omaps, smaps, emaps =
            List.unzip3
            @@ List.map2_exn (Datatype.params_of dt1) sorts2 ~f:pat_match_sort
          in
          ( Map.force_merge_list omaps,
            Map.force_merge_list smaps,
            Map.force_merge_list emaps )
      | T_dt.SUS (name1, sorts1), T_dt.SDT dt2 when String.(name1 = dt2.name) ->
          let omaps, smaps, emaps =
            List.unzip3
            @@ List.map2_exn sorts1 (Datatype.params_of dt2) ~f:pat_match_sort
          in
          ( Map.force_merge_list omaps,
            Map.force_merge_list smaps,
            Map.force_merge_list emaps )
      | T_ref.SRef sort1, T_ref.SRef sort2 -> pat_match_sort sort1 sort2
      | _ ->
          failwith
            (sprintf "[pat_match_sort] %s and %s does not match"
               (str_of_sort sort1) (str_of_sort sort2))

  and pat_match_cont e1 e2 =
    if Stdlib.(e1 = e2) then (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
    else
      match (e1, e2) with
      | Sort.EVar evar, _ ->
          (Map.Poly.empty, Map.Poly.empty, Map.Poly.singleton evar e2)
      | Sort.Eff (c11, c12), Sort.Eff (c21, c22) ->
          let omap1, smap1, emap1 = pat_match_triple c11 c21 in
          let omap2, smap2, emap2 = pat_match_triple c12 c22 in
          ( Map.force_merge omap1 omap2,
            Map.force_merge smap1 smap2,
            Map.force_merge emap1 emap2 )
      | _ -> failwith "pat_match_cont"

  and pat_match_opsig o1 o2 =
    if Stdlib.(o1 = o2) then (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
    else
      match (o1, o2) with
      | Sort.OpSig (map1, r1), Sort.OpSig (map2, r2) ->
          let lefts, boths, rights = ALMap.split_lbr map1 map2 in
          if List.is_empty lefts && List.is_empty rights then
            (*ToDo*)
            let omap =
              match (r1, r2) with
              | None, None -> Map.Poly.empty
              | Some r1, Some r2 ->
                  if Stdlib.(r1 = r2) (*ToDo*) then Map.Poly.empty
                  else
                    Map.Poly.singleton r1
                      (Sort.mk_empty_open_opsig_from_rvar r2) (*ToDo*)
              (*failwith @@ sprintf "[pat_match_opsig @ 1] %s and %s"
                (Ident.name_of_rvar r1) (Ident.name_of_rvar r2)*)
              | Some r, None ->
                  Map.Poly.singleton r Sort.empty_closed_opsig (*ToDo*)
              (*failwith @@ sprintf "[pat_match_opsig @ 2] %s" (Ident.name_of_rvar r)*)
              | None, Some r ->
                  failwith
                  @@ sprintf "[pat_match_opsig @ 3] %s" (Ident.name_of_rvar r)
            in
            let omaps, smaps, emaps =
              List.unzip3
              @@ List.map boths ~f:(snd >> Tuple2.uncurry pat_match_sort)
            in
            ( Map.force_merge_list (omap :: omaps),
              Map.force_merge_list smaps,
              Map.force_merge_list emaps )
          else failwith "[pat_match_opsig @ 4]"
      | _ -> failwith "[pat_match_opsig @ 5]"

  and pat_match_triple c1 c2 =
    let omap1, smap1, emap1 =
      pat_match_opsig c1.op_sig c2.op_sig
      (*ToDo*)
    in
    let omap2, smap2, emap2 = pat_match_sort c1.val_type c2.val_type in
    let omap3, smap3, emap3 = pat_match_cont c1.cont_eff c2.cont_eff in
    ( Map.force_merge_list [ omap1; omap2; omap3 ],
      Map.force_merge_list [ smap1; smap2; smap3 ],
      Map.force_merge_list [ emap1; emap2; emap3 ] )

  (** Construction *)

  let mk_var ?(info = Dummy) var sort = Var (var, sort, info)
  let mk_fresh_var s = mk_var (Ident.mk_fresh_tvar ()) s
  let mk_fsym_app ?(info = Dummy) sym ts = FunApp (sym, ts, info)

  let mk_fvar_app ?(info = Dummy) tvar sargs sret ts =
    FunApp (FVar (tvar, sargs, sret), ts, info)

  let fvar_app_of_senv ?(info = Dummy) tvar senv sort =
    mk_fvar_app ~info tvar (List.map ~f:snd senv) sort (Term.of_sort_env senv)

  let mk_let_term ?(info = Dummy) tvar sort def body =
    LetTerm (tvar, sort, def, body, info)

  let rec mk_dummy = function
    | (Sort.SVar _ | Sort.SArrow _) as sort -> T_dt.mk_dummy sort
    | T_bool.SBool -> T_bool.mk_false ()
    | T_int.SInt -> T_int.zero ()
    | T_real.SReal -> T_real.rzero ()
    | T_bv.SBV size -> T_bv.bvzero ~size ()
    | T_fp.SFP f -> T_fp.mk_fpnum f (IeeeFloat.zero f ~neg:false)
    | T_string.SString -> mk_fsym_app (T_string.StrConst "") []
    | T_trace.STrace true -> T_trace.mk_eps ()
    | T_trace.STrace false as sort ->
        (* no constant denotes an infinite trace (concatenation only prefixes
           one), so the default instance is a registered dummy constant, as
           for an uninterpreted sort: the sort is not empty, which is all a
           default instance is asked to witness *)
        let tvar = Ident.Tvar "dummy_default_inf_trace" in
        add_dummy_term tvar sort;
        mk_var tvar sort
    | T_regex.SRegEx -> T_regex.mk_empty ()
    | T_array.SArray (s1, s2) -> T_array.mk_const_array s1 s2 @@ mk_dummy s2
    | T_seq.SSeq se -> T_seq.mk_empty se
    | T_tuple.STuple sorts ->
        T_tuple.mk_tuple_cons sorts @@ List.map ~f:mk_dummy sorts
    | (T_dt.SDT _ | T_dt.SUS (_, _)) as sort -> T_dt.mk_dummy sort
    | T_int.SRefInt -> failwith "[mk_dummy] 'SRefInt' not supported"
    | T_ref.SRef sort -> T_ref.mk_ref sort @@ mk_dummy sort
    | s -> failwith @@ "[mk_dummy] not supported: " ^ str_of_sort s

  let rec of_value dtenv = function
    | Value.Bool b -> T_bool.of_atom @@ Atom.mk_bool b
    | Value.Int i -> T_int.mk_int i
    | Value.Real r -> T_real.mk_real r
    | Value.BV (size, bits) -> T_bv.mk_bvnum ~size bits
    | Value.Arr (dummy, v, m) ->
        let default = of_value dtenv v in
        let elem_sort = Term.sort_of default in
        let index_sort =
          match Map.Poly.keys m with
          | [] -> Term.sort_of @@ of_value dtenv dummy
          | v :: _ -> Term.sort_of @@ of_value dtenv v
        in
        Map.Poly.fold m
          ~init:(T_array.mk_const_array index_sort elem_sort default)
          ~f:(fun ~key ~data acc ->
            let key = of_value dtenv key in
            let data = of_value dtenv data in
            T_array.mk_store index_sort elem_sort acc key data)
    | Value.TupleCons vs ->
        let ts = List.map vs ~f:(of_value dtenv) in
        T_tuple.mk_tuple_cons (List.map ts ~f:Term.sort_of) ts
    | Value.DTCons (name, pvs, vs) ->
        (* Postcondition: the constructor term built here has exactly the
           parameter sorts [pvs] denote.  The environment holds, beside each
           declaration, the INSTANCES met so far (a list at one element sort,
           a list at another), and a lookup by constructor name returns
           whichever comes first -- possibly an instance at other, closed
           parameters.  Instantiating that instance cannot reach [pvs]: its
           parameters have no variables left to bind, and matching two
           distinct closed datatypes binds nothing without failing, so the
           term came back at the instance's parameters.  A nil at one element
           sort then became a nil at another, and the solver rejected the
           predicate application it stood in.  So the instantiation starts
           from the declaration, whose parameters are the formal variables,
           and a result whose parameters still differ from [pvs] is refused
           rather than returned at the wrong sort. *)
        let found =
          Option.value_exn (DTEnv.look_up_dt_by_cons_name dtenv name)
        in
        let decl =
          Option.value ~default:found
            (DTEnv.look_up_dt dtenv (Datatype.name_of found))
        in
        let params = List.map pvs ~f:(of_value dtenv >> Term.sort_of) in
        let t = Datatype.update_params decl params in
        let same_sort s1 s2 =
          Sexp.equal
            (Datatype.structural_sort_key s1)
            (Datatype.structural_sort_key s2)
        in
        if not (List.equal same_sort (Datatype.params_of t) params) then
          failwith
          @@ sprintf "[of_value] %s: no instance of %s at {%s}" name
               (Datatype.name_of t)
               (String.concat_map_list ~sep:" " ~f:Term.str_of_sort params);
        T_dt.mk_cons t name (List.map vs ~f:(of_value dtenv))
    | Value.Seq (dummy, vs) -> (
        (* left-nested, the shape the Z3 model reader builds a literal in, so
           a folded value and a decoded model value are one term *)
        match List.map vs ~f:(of_value dtenv) with
        | [] -> T_seq.mk_empty (Term.sort_of @@ of_value dtenv dummy)
        | t :: ts ->
            let se = Term.sort_of t in
            List.fold ts ~init:(T_seq.mk_unit se t) ~f:(fun acc t ->
                T_seq.mk_concat se acc (T_seq.mk_unit se t)))

  let of_sort_env = List.map ~f:(Tuple2.uncurry mk_var)

  (** Destruction *)

  let let_var = function
    | Var (var, sort, info) -> ((var, sort), info)
    | FunApp
        ( T_bool.Formula
            (Formula.Atom
               (Atom.App (Predicate.Var (Ident.Pvar var, []), [], _), _)),
          _,
          info ) ->
        ((Ident.Tvar var, T_bool.SBool), info)
    | _ -> assert false

  let tvar_of = let_var >> fst >> fst

  let let_app = function
    | FunApp (sym, ts, info) -> (sym, ts, info)
    | _ -> assert false

  let let_fvar_app = function
    | FunApp (FVar (var, sargs, sret), ts, info) -> (var, sargs, sret, ts, info)
    | _ -> assert false

  let let_funcall = function
    | FunApp (FunCall funname, ts, info) -> (funname, ts, info)
    | _ -> assert false

  let let_let_term = function
    | LetTerm (var, sort, def, body, info) -> (var, sort, def, body, info)
    | _ -> assert false

  (** Function Symbols *)

  let is_fvar_sym = function FVar (_, _, _) -> true | _ -> false

  (* For reading, not for deciding equality: this is **not** injective.  It
     prints a function variable without its argument and result sorts and an
     integer case without its payload, so two different symbols can print the
     same.  Using the printed form as a key interned two distinct terms as one
     and killed a solve within a second.  A sound key has to be built from the
     constructor's arguments, and where they cannot be reached -- [fun_sym] is
     an extensible variant, so no match over it is exhaustive -- it has to
     refuse the symbol rather than guess. *)
  let str_of_div_modulo = function
    | Value.Euclidean -> "ediv"
    | Value.Truncated -> "tdiv"
    | Value.Flooring -> "fdiv"
    | Value.Ceiling -> "cdiv"

  let str_of_rem_modulo = function
    | Value.Euclidean -> "erem"
    | Value.Truncated -> "rem"
    | Value.Flooring -> "frem"
    | Value.Ceiling -> "crem"

  let str_of_funsym ?(c_style = false) = function
    | FVar (x, _, _) -> "\\" ^ Ident.name_of_tvar x
    | T_bool.Formula phi -> sprintf "Formula(%s)" @@ Formula.str_of phi
    | T_bool.IfThenElse -> "ite"
    | T_int.Int n -> Z.to_string n
    | T_int.Neg -> "-"
    | T_int.Nop -> "nop"
    | T_int.Abs -> "abs"
    | T_int.Add -> "+"
    | T_int.Sub -> "-"
    | T_int.Mul -> "*"
    (* One spelling per rounding mode, so that a printed division names its
       mode: the [.hes] reader takes each of these back as the same operation
       (and reads the bare [/], [div], [%], [mod] as the Euclidean pair, as
       SMT-LIB does).  A printer that wrote one spelling for several modes
       would make the reader choose, and it would choose wrongly for all but
       one. *)
    | T_int.Div m -> if c_style then "/" else str_of_div_modulo m
    | T_int.Rem m -> if c_style then "%%" else str_of_rem_modulo m
    | T_int.Power -> "^"
    | T_int.Case _ -> "case"
    | T_real.Real r -> Q.to_string r
    | T_real.Alge (_, n) -> "alge@" ^ string_of_int n
    | T_real.RNeg -> "-."
    | T_real.RAbs -> "abs."
    | T_real.RAdd -> "+."
    | T_real.RSub -> "-."
    | T_real.RMul -> "*."
    | T_real.RDiv -> "/."
    | T_real.RPower -> "^."
    | T_bv.BVNum (_size, n) -> Z.to_string n
    | T_fp.(FPNum _ | FPOp _ | FPConv _) as fsym -> T_fp.str_of_fsym fsym
    | T_bv.BVNot size -> sprintf "not%s" (T_bv.str_of_size size)
    | T_bv.BVAnd size -> sprintf "and%s" (T_bv.str_of_size size)
    | T_bv.BVOr size -> sprintf "or%s" (T_bv.str_of_size size)
    | T_bv.BVXor size -> sprintf "xor%s" (T_bv.str_of_size size)
    | T_bv.BVNand size -> sprintf "nand%s" (T_bv.str_of_size size)
    | T_bv.BVNor size -> sprintf "nor%s" (T_bv.str_of_size size)
    | T_bv.BVXnor size -> sprintf "xnor%s" (T_bv.str_of_size size)
    | T_bv.BVNeg size -> sprintf "neg%s" (T_bv.str_of_size size)
    | T_bv.BVAdd size -> sprintf "add%s" (T_bv.str_of_size size)
    | T_bv.BVSub size -> sprintf "sub%s" (T_bv.str_of_size size)
    | T_bv.BVMul size -> sprintf "mul%s" (T_bv.str_of_size size)
    | T_bv.BVDiv (size, signed) ->
        sprintf "%sdiv%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_bv.BVRem (size, signed) ->
        sprintf "%srem%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_bv.BVSMod size -> sprintf "smod%s" (T_bv.str_of_size size)
    | T_bv.BVSHL size -> sprintf "shl%s" (T_bv.str_of_size size)
    | T_bv.BVLSHR size -> sprintf "lshr%s" (T_bv.str_of_size size)
    | T_bv.BVASHR size -> sprintf "ashr%s" (T_bv.str_of_size size)
    | T_bv.BVEXTRACT (size, h, l) ->
        sprintf "extract%s[%d:%d]" (T_bv.str_of_size size) h l
    | T_bv.BVSEXT (size, ext) -> sprintf "sext%s+%d" (T_bv.str_of_size size) ext
    | T_bv.BVZEXT (size, ext) -> sprintf "zext%s+%d" (T_bv.str_of_size size) ext
    | T_bv.BVCONCAT (size1, size2) ->
        sprintf "concat%s,%s" (T_bv.str_of_size size1) (T_bv.str_of_size size2)
    | T_irb.IntToReal -> "int_to_real"
    | T_irb.RealToInt -> "real_to_int"
    | T_irb.IntToBV size -> sprintf "int_to_bv%s" (T_bv.str_of_size size)
    | T_irb.BVToInt (size, signed) ->
        sprintf "bv_to_%sint%s"
          (T_bv.str_of_signed signed)
          (T_bv.str_of_size size)
    | T_num.Value (v, svar) ->
        sprintf "value(%s:%s)" v (Ident.name_of_svar svar)
    | T_num.NNeg svar ->
        if true then "'-" else sprintf "-_%s" (Ident.name_of_svar svar)
    | T_num.NAdd svar ->
        if true then "'+" else sprintf "+_%s" (Ident.name_of_svar svar)
    | T_num.NSub svar ->
        if true then "'-" else sprintf "-_%s" (Ident.name_of_svar svar)
    | T_num.NMul svar ->
        if true then "'*" else sprintf "*_%s" (Ident.name_of_svar svar)
    | T_num.NDiv (svar, _m) ->
        if true then "'/" else sprintf "/_%s" (Ident.name_of_svar svar)
    | T_num.NRem (svar, _m) ->
        if true then "'rem" else sprintf "rem_%s" (Ident.name_of_svar svar)
    | T_num.NPower svar ->
        if true then "'^" else sprintf "^_%s" (Ident.name_of_svar svar)
    | T_string.StrConst str ->
        (* a quotation mark inside a string literal is written twice, which is
           SMT-LIB's only escape there; printing it once would read back as the
           end of the literal *)
        sprintf "\"%s\""
        @@ String.substr_replace_all str ~pattern:"\"" ~with_:"\"\""
    | T_trace.TrEpsilon -> "eps"
    | T_trace.TrSymbol ev -> ev
    | T_trace.TrConcat fin -> sprintf "concat_%s" (if fin then "fin" else "inf")
    | T_trace.TrLeftQuotient fin ->
        sprintf "left_quot_%s" (if fin then "fin" else "inf")
    | T_trace.TrRightQuotient fin ->
        sprintf "right_quot_%s" (if fin then "fin" else "inf")
    | T_regex.RegEmpty -> "empty"
    | T_regex.RegFull -> "full"
    | T_regex.RegAllChar -> "allchar"
    | T_regex.RegEpsilon -> "eps"
    | T_regex.RegStr -> "str_to_re"
    | T_regex.RegComplement -> "complement"
    | T_regex.RegStar -> "star"
    | T_regex.RegPlus -> "plus"
    | T_regex.RegOpt -> "opt"
    | T_regex.RegConcat -> "concat"
    | T_regex.RegUnion -> "union"
    | T_regex.RegInter -> "inter"
    | T_array.AConst (s1, s2) ->
        if true then "const"
        else sprintf "const_array[%s>>%s]" (str_of_sort s1) (str_of_sort s2)
    | T_array.AStore _ -> "store"
    | T_array.ASelect _ -> "select"
    | T_seq.SqEmpty _ -> "seq.empty"
    | T_seq.SqUnit _ -> "seq.unit"
    | T_seq.SqConcat _ -> "seq.++"
    | T_seq.SqLen _ -> "seq.len"
    | T_seq.SqNth _ -> "seq.nth"
    | T_seq.SqExtract _ -> "seq.extract"
    | T_seq.SqStore _ -> "seq.store"
    | T_array.ALambda ((x, _), _) -> sprintf "lam %s." (Ident.name_of_tvar x)
    | T_tuple.TupleCons _ -> "t_cons"
    | T_tuple.TupleSel (_, i) -> sprintf "t_sel.%d" i
    | T_dt.DTCons (name, args, dt) ->
        if true then sprintf "%s" name
        else
          sprintf "[%s:%s]" name
            (List.fold_left args ~init:(short_name_of_sort @@ T_dt.SDT dt)
               ~f:(fun ret arg -> short_name_of_sort arg ^ "->" ^ ret))
    | T_dt.DTSel (name, dt, ret_sort) ->
        if true then sprintf "%s" name
        else
          sprintf "[%s:%s -> %s]" name
            (short_name_of_sort @@ T_dt.SDT dt)
            (short_name_of_sort ret_sort)
    (* a call to a function the input defined; the environment that gives it a
       sort is not available here, but its name is what a reader of the output
       needs *)
    | FunCall name -> name
    | T_ref.Ref sort -> sprintf "ref(%s)" (short_name_of_sort sort)
    | T_ref.Deref sort -> sprintf "deref(%s)" (short_name_of_sort sort)
    | T_ref.Update sort -> sprintf "update(%s)" (short_name_of_sort sort)
    | sym ->
        (* An unprintable symbol is usually met while *reporting* something
           else -- [sort_of]'s fallback prints the term it could not type -- and
           a failure here replaces that report with this one, so the original
           question is lost.  The constructor's own name needs no printer and
           says which symbol it was. *)
        failwith
        @@ sprintf "[str_of_funsym] unknown function symbol: %s"
             Stdlib.Obj.Extension_constructor.(name (of_val sym))

  let rename_fun_sym map = function
    | FVar (var', sargs, sret) as fsym -> (
        match Map.Poly.find map var' with
        | None -> fsym
        | Some var -> FVar (var, sargs, sret))
    | T_bool.Formula phi -> T_bool.Formula (Formula.rename map phi)
    | T_array.ALambda ((x, s1), s2) as fsym -> (
        match Map.Poly.find map x with
        | None -> fsym
        | Some x' -> T_array.ALambda ((x', s1), s2))
    | fsym -> fsym

  let rename_pvars_fun_sym map = function
    | T_bool.Formula phi -> T_bool.Formula (Formula.rename_pvars map phi)
    | fsym -> fsym

  let rename_sorted_pvars_fun_sym map = function
    | T_bool.Formula phi -> T_bool.Formula (Formula.rename_sorted_pvars map phi)
    | fsym -> fsym

  let alpha_rename_let_fun_sym ~spelled ctx = function
    | T_bool.Formula phi ->
        T_bool.Formula (Formula.alpha_rename_let_scoped ~spelled ctx phi)
    | FVar (var, sargs, sret) ->
        let renamed = if List.is_empty sargs then
            Option.value (Map.Poly.find ctx.legacy_let_names var) ~default:var
          else let_alpha_lookup ctx var
            (Datatype.structural_sort_key (Sort.mk_fun (sargs @ [sret]))) in
        FVar (renamed, sargs, sret)
    | fsym -> fsym

  let subst_fun_sym str_of map = function
    | FVar (var', sargs, sret) as fsym -> (
        match Map.Poly.find map var' with
        | None -> fsym
        | Some t -> (
            try FVar (tvar_of t, sargs, sret)
            with exn_ when not (Common.Timer.is_async exn_) ->
              failwith
              @@ sprintf "[subst_fun_sym] %s |-> %s" (Ident.name_of_tvar var')
                   (str_of t)))
    | T_bool.Formula phi -> T_bool.Formula (Formula.subst map phi)
    | fsym -> fsym

  let subst_sorts_fun_sym map = function
    | FVar (var, sargs, sret) ->
        FVar
          ( var,
            List.map ~f:(Term.subst_sorts_sort map) sargs,
            Term.subst_sorts_sort map sret )
    | T_num.(
        ( Value (_, svar)
        | NNeg svar
        | NAdd svar
        | NSub svar
        | NMul svar
        | NDiv (svar, _)
        | NRem (svar, _)
        | NPower svar )) as fsym ->
        T_num.fsym_of_num_fsym fsym (Term.subst_sorts_sort map @@ Sort.SVar svar)
    | T_bool.Formula phi -> T_bool.Formula (Formula.subst_sorts map phi)
    | T_array.AConst (s1, s2) ->
        T_array.AConst
          (Term.subst_sorts_sort map s1, Term.subst_sorts_sort map s2)
    | T_array.AStore (s1, s2) ->
        T_array.AStore
          (Term.subst_sorts_sort map s1, Term.subst_sorts_sort map s2)
    | T_array.ASelect (s1, s2) ->
        T_array.ASelect
          (Term.subst_sorts_sort map s1, Term.subst_sorts_sort map s2)
    | T_array.ALambda ((x, s1), s2) ->
        T_array.ALambda
          ((x, Term.subst_sorts_sort map s1), Term.subst_sorts_sort map s2)
    | T_tuple.TupleCons sorts ->
        T_tuple.TupleCons (List.map ~f:(Term.subst_sorts_sort map) sorts)
    | T_tuple.TupleSel (sorts, i) ->
        T_tuple.TupleSel (List.map ~f:(Term.subst_sorts_sort map) sorts, i)
    | T_dt.DTCons (name, arg_sorts, dt) ->
        T_dt.DTCons
          ( name,
            List.map arg_sorts ~f:(Term.subst_sorts_sort map),
            Datatype.subst_sorts map dt )
    | T_dt.DTSel (name, dt, sort) ->
        T_dt.DTSel
          (name, Datatype.subst_sorts map dt, Term.subst_sorts_sort map sort)
    (* A sequence operation carries its element sort, so a substitution that
       reaches the operands has to reach the symbol too.  Without these arms a
       sort variable replaced inside [Seq a] was left in [seq.len]'s and
       [seq.nth]'s own sort, and the solver rejected the term: "domain sort
       (Seq |#svar_a1|) and parameter (Seq |#fin1_a1|) do not match", raised
       from the finite-sort refutation of the preprocessor on a
       Thrust-derived problem. *)
    | T_seq.SqEmpty se -> T_seq.SqEmpty (Term.subst_sorts_sort map se)
    | T_seq.SqUnit se -> T_seq.SqUnit (Term.subst_sorts_sort map se)
    | T_seq.SqConcat se -> T_seq.SqConcat (Term.subst_sorts_sort map se)
    | T_seq.SqLen se -> T_seq.SqLen (Term.subst_sorts_sort map se)
    | T_seq.SqNth se -> T_seq.SqNth (Term.subst_sorts_sort map se)
    | T_seq.SqExtract se -> T_seq.SqExtract (Term.subst_sorts_sort map se)
    | T_seq.SqStore se -> T_seq.SqStore (Term.subst_sorts_sort map se)
    | fsym -> fsym (* ToDo *)

  let subst_conts_fun_sym map = function
    | FVar (var, sargs, sret) ->
        FVar
          ( var,
            List.map sargs ~f:(Term.subst_conts_sort map),
            Term.subst_conts_sort map sret )
    | T_bool.Formula phi -> T_bool.Formula (Formula.subst_conts map phi)
    | T_num.(
        ( Value (_, svar)
        | NNeg svar
        | NAdd svar
        | NSub svar
        | NMul svar
        | NDiv (svar, _)
        | NRem (svar, _)
        | NPower svar )) as fsym ->
        T_num.fsym_of_num_fsym fsym (Term.subst_conts_sort map @@ Sort.SVar svar)
    | T_array.AConst (s1, s2) ->
        T_array.AConst
          (Term.subst_conts_sort map s1, Term.subst_conts_sort map s2)
    | T_array.AStore (s1, s2) ->
        T_array.AStore
          (Term.subst_conts_sort map s1, Term.subst_conts_sort map s2)
    | T_array.ASelect (s1, s2) ->
        T_array.ASelect
          (Term.subst_conts_sort map s1, Term.subst_conts_sort map s2)
    | T_array.ALambda ((x, s1), s2) ->
        T_array.ALambda
          ((x, Term.subst_conts_sort map s1), Term.subst_conts_sort map s2)
    | T_tuple.TupleCons sorts ->
        T_tuple.TupleCons (List.map sorts ~f:(Term.subst_conts_sort map))
    | T_tuple.TupleSel (sorts, i) ->
        T_tuple.TupleSel (List.map sorts ~f:(Term.subst_conts_sort map), i)
    | T_dt.DTCons (name, arg_sorts, dt) ->
        T_dt.DTCons
          ( name,
            List.map arg_sorts ~f:(Term.subst_conts_sort map),
            Datatype.subst_conts map dt )
    | T_dt.DTSel (name, dt, sort) ->
        T_dt.DTSel
          (name, Datatype.subst_conts map dt, Term.subst_conts_sort map sort)
    | fsym -> fsym (* ToDo *)

  let subst_opsigs_fun_sym map = function
    | FVar (var, sargs, sret) ->
        FVar
          ( var,
            List.map sargs ~f:(Term.subst_opsigs_sort map),
            Term.subst_opsigs_sort map sret )
    | T_bool.Formula phi -> T_bool.Formula (Formula.subst_opsigs map phi)
    | T_num.(
        ( Value (_, svar)
        | NNeg svar
        | NAdd svar
        | NSub svar
        | NMul svar
        | NDiv (svar, _)
        | NRem (svar, _)
        | NPower svar )) as fsym ->
        T_num.fsym_of_num_fsym fsym
          (Term.subst_opsigs_sort map @@ Sort.SVar svar)
    | T_array.AConst (s1, s2) ->
        T_array.AConst
          (Term.subst_opsigs_sort map s1, Term.subst_opsigs_sort map s2)
    | T_array.AStore (s1, s2) ->
        T_array.AStore
          (Term.subst_opsigs_sort map s1, Term.subst_opsigs_sort map s2)
    | T_array.ASelect (s1, s2) ->
        T_array.ASelect
          (Term.subst_opsigs_sort map s1, Term.subst_opsigs_sort map s2)
    | T_array.ALambda ((x, s1), s2) ->
        T_array.ALambda
          ((x, Term.subst_opsigs_sort map s1), Term.subst_opsigs_sort map s2)
    | T_tuple.TupleCons sorts ->
        T_tuple.TupleCons (List.map sorts ~f:(Term.subst_opsigs_sort map))
    | T_tuple.TupleSel (sorts, i) ->
        T_tuple.TupleSel (List.map sorts ~f:(Term.subst_opsigs_sort map), i)
    | T_dt.DTCons (name, arg_sorts, dt) ->
        T_dt.DTCons
          ( name,
            List.map arg_sorts ~f:(Term.subst_opsigs_sort map),
            Datatype.subst_opsigs map dt )
    | T_dt.DTSel (name, dt, sort) ->
        T_dt.DTSel
          (name, Datatype.subst_opsigs map dt, Term.subst_opsigs_sort map sort)
    | T_ref.Ref sort -> T_ref.Ref (Term.subst_opsigs_sort map sort)
    | T_ref.Deref sort -> T_ref.Deref (Term.subst_opsigs_sort map sort)
    | T_ref.Update sort -> T_ref.Update (Term.subst_opsigs_sort map sort)
    | fsym -> fsym (* ToDo *)

  let negate_fsym = function
    | T_int.Add -> T_int.Sub
    | T_int.Sub -> T_int.Add
    | T_real.RAdd -> T_real.RSub
    | T_real.RSub -> T_real.RAdd
    | fsym ->
        failwith @@ sprintf "[T_int.negate_fsym] %s" (Term.str_of_funsym fsym)

  (** Morphism *)

  let rec para ~f = function
    | Var (tvar, sort, _) -> f#fvar tvar sort
    | FunApp (fsym (*ToDo: can be formula*), args, _) ->
        f#fapp fsym (args, List.map args ~f:(para ~f))
    | LetTerm (tvar, sort, def, body, _) ->
        f#flet tvar sort (def, para ~f def) (body, para ~f body)

  let rec fold ~f = function
    | Var (tvar, sort, _) -> f#fvar tvar sort
    | FunApp (fsym (*ToDo: can be formula*), args, _) ->
        f#fapp fsym @@ List.map args ~f:(fold ~f)
    | LetTerm (tvar, sort, def, body, _) ->
        f#flet tvar sort (fold ~f def) (fold ~f body)

  let map_term _ ~f =
    fold
      ~f:
        (object
           method fvar tvar sort = f @@ Term.mk_var tvar sort

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 f
                 @@ Term.mk_fsym_app
                      (T_bool.Formula (Formula.map_term ~f phi))
                      args
             | _, _ -> f @@ Term.mk_fsym_app fsym args

           method flet tvar sort def body =
             f @@ Term.mk_let_term tvar sort def body
        end)

  (* [map_term] rebuilds every subterm, INCLUDING the body of an array lambda,
     of an embedded formula and of a [let] -- all three of which BIND.  A
     rewrite whose justification comes from outside the term cannot use it: the
     variable a hypothesis is about and the one a binder introduces can share a
     name and be different variables, so a rewrite licensed out here would be
     applied in there on the strength of a fact that is not about it.  This one
     stops at every binder, so what it hands [f] is always a subterm whose free
     variables belong to the enclosing scope. *)
  let rec map_term_no_binders ~f t =
    match t with
    | Var _ -> f t
    | LetTerm _ -> t
    | FunApp ((T_array.ALambda _ | T_bool.Formula _), _, _) -> t
    | FunApp (fsym, args, info) ->
        f @@ mk_fsym_app ~info fsym @@ List.map args ~f:(map_term_no_binders ~f)

  let iter_term ~f t =
    ignore
    @@ map_term true t ~f:(fun t ->
        f t;
        t);
    ()

  let map_atom ~f =
    fold
      ~f:
        (object
           method fvar tvar sort = Term.mk_var tvar sort

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 Term.mk_fsym_app (T_bool.Formula (Formula.map_atom ~f phi)) []
             | _, _ -> Term.mk_fsym_app fsym args

           method flet tvar sort def body = Term.mk_let_term tvar sort def body
        end)

  let map_atom_polarity ~f =
    fold
      ~f:
        (object
           method fvar tvar sort _polarity = Term.mk_var tvar sort

           method fapp fsym args polarity =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 Term.mk_fsym_app
                   (T_bool.Formula (Formula.map_atom_polarity ~f phi polarity))
                   []
             | _, _ ->
                 Term.mk_fsym_app fsym
                   (List.map args ~f:(fun arg -> arg polarity))

           method flet tvar sort def body polarity =
             Term.mk_let_term tvar sort (def polarity) (body polarity)
        end)

  let iter_atom ~f t =
    ignore
    @@ map_atom t ~f:(fun atm ->
        f atm;
        Formula.mk_atom atm);
    ()

  (** Printing *)

  let rec str_of ?(priority = Priority.lowest) ?(c_style = false) t0 =
    para
      ~f:
        (object
           method fvar tvar sort _priority =
             match sort with
             | T_int.SRefInt -> "&" ^ Ident.name_of_tvar tvar
             | T_int.SUnrefInt -> "*" ^ Ident.name_of_tvar tvar
             | sort ->
                 if true then Ident.name_of_tvar tvar
                 else
                   sprintf "%s:%s" (Ident.name_of_tvar tvar)
                     (short_name_of_sort sort)

           method fapp fsym (ts, args) priority =
             match (fsym, args) with
             | FVar (x, _, _), [] -> "\\" ^ Ident.name_of_tvar x
             | FVar (x, _, _), ts ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "\\%s %s" (Ident.name_of_tvar x)
                 @@ String.concat_map_list ~sep:" " ts ~f:(fun t ->
                     t (Priority.fun_app + 1))
             | T_bool.Formula phi, [] ->
                 Priority.add_paren priority Priority.lowest
                 (*ToDo*) @@ String.angle_bracket
                 @@ Formula.str_of ~priority:Priority.lowest ~c_style phi
             | T_bool.IfThenElse, [ cond; then_; else_ ] ->
                 Priority.add_paren priority Priority.ite
                 @@ sprintf "if %s then %s else %s"
                      (cond Priority.ite (*ToDo*))
                      (then_ Priority.lowest (*ToDo*))
                      (else_ Priority.ite (*ToDo*))
             | T_int.Case _n, cond :: branches ->
                 Priority.add_paren priority Priority.ite
                 @@ sprintf "case %s [%s]"
                      (cond Priority.ite (*ToDo*))
                      (String.concat_map_list ~sep:" | " branches ~f:(fun b ->
                           b Priority.lowest (*ToDo*)))
             | T_int.Int n, [] ->
                 if Z.Compare.(n < Z.zero) then
                   Priority.add_paren priority Priority.neg_deref
                   @@ sprintf "-%s" (Z.to_string @@ Z.neg n)
                 else Z.to_string n
             | T_real.Real r, [] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ "real" ^ String.paren @@ Q.to_string r
             | T_real.Alge (t, n), [] ->
                 sprintf "root-obj(%s, %s)" (str_of t)
                   (string_of_int n)
             | T_bv.BVNum (size, n), [] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s0b%s"
                      (if Option.is_none size then "?" else "")
                      (z_to_bin_string_fixed (T_bv.bits_of size) n)
             | T_num.Value _, _ -> str_of_funsym ~c_style fsym
             | ( ( T_int.(Nop | Abs)
                 | T_real.RAbs
                 | T_bv.(BVNot _ | BVNeg _ | BVEXTRACT _ | BVSEXT _ | BVZEXT _)
                 | T_irb.(IntToReal | RealToInt | IntToBV _ | BVToInt _) ),
                 [ t ] ) ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t (Priority.fun_app + 1))
             | (T_int.Neg | T_real.RNeg | T_num.NNeg _), [ t ] ->
                 Priority.add_paren priority Priority.neg_deref
                 @@ sprintf "%s%s"
                      (str_of_funsym ~c_style fsym)
                      (t (Priority.neg_deref + 1))
             | ( ( T_int.(Add | Sub)
                 | T_real.(RAdd | RSub)
                 | T_bv.(BVAdd _ | BVSub _)
                 | T_num.(NAdd _ | NSub _) ),
                 [ t1; t2 ] ) ->
                 Priority.add_paren priority Priority.add_sub
                 @@ sprintf "%s %s %s" (t1 Priority.add_sub)
                      (str_of_funsym ~c_style fsym)
                      (t2 (Priority.add_sub + 1))
             | ( ( T_int.(Mul | Div _ | Rem _)
                 | T_real.(RMul | RDiv)
                 | T_bv.(BVMul _ | BVDiv _ | BVRem _ | BVSMod _)
                 | T_num.(NMul _ | NDiv _ | NRem _) ),
                 [ t1; t2 ] ) ->
                 Priority.add_paren priority Priority.mul_div_mod
                 @@ sprintf "%s %s %s" (t1 Priority.mul_div_mod)
                      (str_of_funsym ~c_style fsym)
                      (t2 (Priority.mul_div_mod + 1))
             | (T_int.Power | T_real.RPower | T_num.NPower _), [ t1; t2 ] ->
                 Priority.add_paren priority Priority.append_power
                 @@ sprintf "%s %s %s"
                      (t1 (Priority.append_power + 1))
                      (str_of_funsym ~c_style fsym)
                      (t2 Priority.append_power)
             | ( T_bv.(
                   ( BVAnd _ | BVOr _ | BVXor _ | BVNand _ | BVNor _ | BVXnor _
                   | BVSHL _ | BVLSHR _ | BVASHR _ | BVCONCAT _ )),
                 [ t1; t2 ] ) ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
                      (t2 (Priority.fun_app + 1))
             | ( ( T_int.(Add | Sub | Mul | Div _ | Rem _ | Power)
                 | T_real.(RAdd | RSub | RMul | RDiv | RPower)
                 | T_bv.(
                     ( BVAnd _ | BVOr _ | BVXor _ | BVNand _ | BVNor _
                     | BVXnor _ | BVAdd _ | BVSub _ | BVMul _ | BVDiv _
                     | BVRem _ | BVSMod _ | BVSHL _ | BVLSHR _ | BVASHR _ ))
                 | T_num.(NAdd _ | NSub _ | NMul _ | NDiv _ | NRem _ | NPower _)
                   ),
                 _ ) ->
                 failwith
                   "add, sub, mul, div, mod, rem, power, bitwise operators are \
                    binary"
             | T_string.StrConst _, [] -> str_of_funsym ~c_style fsym
             | T_trace.(TrEpsilon | TrSymbol _), [] ->
                 str_of_funsym ~c_style fsym
             | ( T_trace.(TrConcat _ | TrLeftQuotient _ | TrRightQuotient _),
                 [ t1; t2 ] ) ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
                      (t2 (Priority.fun_app + 1))
             | T_regex.(RegEmpty | RegFull | RegAllChar | RegEpsilon), [] ->
                 str_of_funsym ~c_style fsym
             | ( T_regex.(RegStr | RegComplement | RegStar | RegPlus | RegOpt),
                 [ t1 ] ) ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
             | T_regex.(RegConcat | RegUnion | RegInter), [ t1; t2 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
                      (t2 (Priority.fun_app + 1))
             | T_array.AConst _, [ t1 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
             | T_array.AStore _, [ t1; t2; t3 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s %s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
                      (t2 (Priority.fun_app + 1))
                      (t3 (Priority.fun_app + 1))
             | T_array.ASelect _, [ t1; t2 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s[%s]" (t1 Priority.highest) (t2 Priority.lowest)
             | T_array.ALambda _, [ t1 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
             | T_tuple.TupleCons sorts, args ->
                 Priority.add_paren priority Priority.comma
                 @@ String.concat_map_list ~sep:"," (List.zip_exn args sorts)
                      ~f:(fun (t, s) ->
                        t (Priority.comma + 1) (*ToDo*) ^ ":" ^ str_of_sort s)
             | T_tuple.TupleSel (_, _), [ t ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t (Priority.fun_app + 1))
             | T_dt.DTCons ("::", _, dt), [ _; _ ]
               when Datatype.is_list_sort (Datatype.sort_of dt) -> (
                 let rec aux args = function
                   | FunApp (T_dt.DTCons ("::", _, dt), [ t1; t2 ], _)
                     when Datatype.is_list_sort (Datatype.sort_of dt) ->
                       aux (args @ [ t1 ]) t2
                   | FunApp (T_dt.DTCons ("[]", _, dt), [], _)
                     when Datatype.is_list_sort (Datatype.sort_of dt) ->
                       (args, None)
                   | t -> (args, Some t)
                 in
                 let t1, t2 =
                   match ts with [ t1; t2 ] -> (t1, t2) | _ -> assert false
                 in
                 match aux [ t1 ] t2 with
                 | args, None ->
                     Priority.add_paren priority Priority.lowest
                     (*ToDo*) @@ String.bracket
                     @@ String.concat_map_list ~sep:"; " args
                          ~f:
                            (str_of
                               ~priority:(Priority.seq + 1) (*ToDo*)
                               ~c_style)
                 | [ t1 ], Some t2 ->
                     Priority.add_paren priority Priority.cons
                     @@ sprintf "%s :: %s"
                          (str_of ~priority:(Priority.cons + 1) ~c_style t1)
                          (str_of ~priority:Priority.cons ~c_style t2)
                 | args, Some t ->
                     Priority.add_paren priority Priority.append_power
                     @@ sprintf "%s @ %s"
                          (String.bracket
                          @@ String.concat_map_list ~sep:"; " args
                               ~f:
                                 (str_of ~priority:(Priority.seq + 1)
                                    ~c_style (*ToDo*)))
                          (str_of ~priority:Priority.append_power ~c_style t))
             | T_dt.DTCons (_, _, _), [] -> str_of_funsym ~c_style fsym
             | T_dt.DTCons (_, _, _), ts ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (String.concat_map_list ~sep:" " ts ~f:(fun t ->
                           t (Priority.fun_app + 1)))
             | T_dt.DTSel (_, _, _), [ t1 ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "%s %s"
                      (str_of_funsym ~c_style fsym)
                      (t1 (Priority.fun_app + 1))
             | T_ref.Ref _sort, [ t ] ->
                 Priority.add_paren priority Priority.fun_app
                 @@ sprintf "ref %s" (t (Priority.fun_app + 1))
             | T_ref.Deref _sort, [ t ] ->
                 Priority.add_paren priority Priority.neg_deref
                 @@ sprintf "!%s" (t (Priority.neg_deref + 1))
             | T_ref.Update _sort, [ t1; t2 ] ->
                 Priority.add_paren priority Priority.assign
                 @@ sprintf "%s := %s"
                      (t1 (Priority.assign + 1))
                      (t2 Priority.assign)
             | ( T_seq.(
                   ( SqEmpty _ | SqUnit _ | SqConcat _ | SqLen _ | SqNth _
                   | SqExtract _ | SqStore _ )),
                 ts ) ->
                 Priority.add_paren priority Priority.fun_app
                 @@ String.concat ~sep:" "
                      (str_of_funsym ~c_style fsym
                      :: List.map ts ~f:(fun t -> t (Priority.fun_app + 1)))
             (* a call to a function the input defined, and the frontends'
                internal operators are such calls too -- the C frontend names
                the decrement operator [#dec].  Printing it needs no
                environment, and a printer that raises here replaces whatever
                was being reported with its own failure. *)
             | T_fp.FPNum _, [] -> str_of_funsym ~c_style fsym
             | T_fp.(FPOp _ | FPConv _), ts ->
                 Priority.add_paren priority Priority.fun_app
                 @@ String.concat ~sep:" "
                      (str_of_funsym ~c_style fsym
                      :: List.map ts ~f:(fun t -> t (Priority.fun_app + 1)))
             | FunCall name, ts ->
                 Priority.add_paren priority Priority.fun_app
                 @@ String.concat ~sep:" "
                      (name
                      :: List.map ts ~f:(fun t -> t (Priority.fun_app + 1)))
             | f, ts ->
                 failwith
                   ("unknown function application: " ^ String.concat ~sep:" "
                   @@ str_of_funsym ~c_style f
                      :: List.map ts ~f:(fun t -> t (Priority.fun_app + 1)))

           method flet tvar _sort (_, def) (_, body) priority =
             Priority.add_paren priority Priority.let_forall_exists
             @@ sprintf "let %s = %s in %s" (Ident.name_of_tvar tvar)
                  (def Priority.let_forall_exists (*ToDo*))
                  (body Priority.let_forall_exists (*ToDo*))
           (*sprintf "let %s:%s = %s in %s" (Ident.name_of_tvar tvar) (short_name_of_sort sort) (def Priority.lowest(*ToDo*)) (body Priority.lowest(*ToDo*))*)
        end)
      t0 priority

  (** Observation *)

  let is_var = function
    | Var (_, _, _) -> true
    | FunApp
        ( T_bool.Formula
            (Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar _, []), [], _), _)),
          _,
          _ ) ->
        true
    | _ -> false

  let is_app = function FunApp (_, _, _) -> true | _ -> false

  let is_fvar_app = function
    | FunApp (FVar (_, _, _), _, _) -> true
    | _ -> false

  let is_funcall = function FunApp (FunCall _, _, _) -> true | _ -> false
  let is_let_term = function LetTerm _ -> true | _ -> false

  let rec is_compound = function
    | Var _ -> false
    | FunApp
        ( ( FVar (_, _, _)
          | T_int.Int _
          | T_real.(Real _ | Alge _)
          | T_bv.BVNum _ | T_fp.FPNum _ | T_string.StrConst _ ),
          [],
          _ ) ->
        false
    | FunApp (_, _, _) -> true
    | LetTerm (_, _, _, body, _) -> is_compound body

  let rec is_pathexp = function
    | Var (_, _, _) -> true
    | FunApp (FVar (_, _, _), ts, _) -> List.exists ts ~f:is_pathexp
    | FunApp
        ( ( T_int.(Neg | Nop | Abs)
          | T_real.(RNeg | RAbs)
          | T_bv.(BVNot _ | BVNeg _ | BVEXTRACT _ | BVSEXT _ | BVZEXT _)
          | T_irb.(IntToReal | RealToInt | IntToBV _ | BVToInt _)
          | T_num.(NNeg _) ),
          [ t ],
          _ ) ->
        is_pathexp t
    | FunApp
        ( T_dt.DTSel (sel_name, dt, _),
          [ FunApp (T_dt.DTCons (cons_name, _, _), _, _) ],
          _ ) -> (
        match Datatype.look_up_cons dt cons_name with
        | Some cons ->
            not
            @@ List.exists
                 (Datatype.sels_of_cons cons)
                 ~f:(Datatype.name_of_sel >> String.( = ) sel_name)
        | None -> assert false)
    | FunApp (T_dt.DTSel (_, _, _), [ t1 ], _) -> is_pathexp t1
    | FunApp (T_array.ASelect _, [ t1; _ ], _) -> is_pathexp t1
    | _ -> false

  (* assume [t] is simplified*)
  let is_uninterpreted_term = function
    (* | Var (_, _, _) -> true *)
    | FunApp (T_int.(Div _ | Rem _), [ _; t2 ], _) -> T_int.is_zero t2
    | FunApp (T_dt.DTSel _, [ t1 ], _) -> T_dt.is_cons t1 (*ToDo*)
    | FunApp (T_array.ASelect _, _, _) -> true (*ToDo*)
    | _ -> false

  let is_let_free =
    fold
      ~f:
        (object
           method fvar _tvar _sort = true

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] -> Formula.is_let_free phi
             | _ -> List.for_all args ~f:Fn.id

           method flet _tvar _sort _def _body = false
        end)

  let is_quantifier_free_tree =
    fold
      ~f:
        (object
           method fvar _tvar _sort = true

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] -> Formula.is_quantifier_free phi
             | _ -> List.for_all args ~f:Fn.id

           method flet _tvar _sort def body = def && body
        end)

  (* in a scope of [with_shared_quantifier_free], each node with children
     answered once; the cases are the fold's *)
  let rec is_quantifier_free t =
    match (Stdlib.Domain.DLS.get qf_scope, t) with
    | None, _ -> is_quantifier_free_tree t
    | Some _, Var _ -> true
    | Some _, FunApp (T_bool.Formula phi, [], _) -> Formula.is_quantifier_free phi
    | Some _, FunApp (_, [], _) -> true
    | Some (tt, _), (FunApp _ | LetTerm _) ->
        PhysMemo.memo tt t () () (fun () ->
            match t with
            | FunApp (_, args, _) ->
                List.fold args ~init:true ~f:(fun acc a ->
                    is_quantifier_free a && acc)
            | LetTerm (_, _, def, body, _) ->
                let d = is_quantifier_free def in
                is_quantifier_free body && d
            | Var _ -> true)

  let is_fun_quantifier_free =
    fold
      ~f:
        (object
           method fvar _tvar _sort = true

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] -> Formula.is_fun_quantifier_free phi
             | _ -> List.for_all args ~f:Fn.id

           method flet _tvar _sort def body = def && body
        end)

  let tvs_of_tree =
    fold
      ~f:
        (object
           method fvar tvar _ = Set.Poly.singleton tvar

           method fapp fsym args =
             Set.Poly.union_list
             @@
             match fsym with
             | FVar (tvar, _, _)
               when not @@ is_defined_fvar tvar ->
                 Set.Poly.singleton tvar :: args
             | T_bool.Formula phi -> Formula.tvs_of phi :: args
             | T_array.ALambda ((x, _), _) ->
                 List.map args ~f:(Fn.flip Set.remove x)
             | _ -> args

           method flet tvar _sort def body =
             Set.union def (Set.remove body tvar)
        end)

  (* in a scope of [with_shared_tvs], [tvs_of_tree] with a node met again by
     physical identity answered from a table that lives for this call; each
     case computes what the walk computes at that node *)
  let tvs_of t =
    if not (Stdlib.Domain.DLS.get tvs_shared) then tvs_of_tree t
    else
      let module PT = Stdlib.Hashtbl.Make (struct
        type nonrec t = t

        let equal = phys_equal
        let hash = Common.Ext.Hashtbl.phys_hash
      end) in
      let seen = lazy (PT.create 64) in
      let rec term t =
        match t with
        | Var (tvar, _, _) -> Set.Poly.singleton tvar
        | FunApp (_, [], _) -> node t
        | _ -> (
            match PT.find_opt (Lazy.force seen) t with
            | Some r -> r
            | None ->
                let r = node t in
                PT.replace (Lazy.force seen) t r;
                r)
      and node t =
        match t with
        | Var (tvar, _, _) -> Set.Poly.singleton tvar
        | FunApp (fsym, args, _) -> (
            let args = List.map args ~f:term in
            Set.Poly.union_list
            @@
            match fsym with
            | FVar (tvar, _, _)
              when not @@ is_defined_fvar tvar ->
                Set.Poly.singleton tvar :: args
            | T_bool.Formula phi -> Formula.tvs_of phi :: args
            | T_array.ALambda ((x, _), _) ->
                List.map args ~f:(Fn.flip Set.remove x)
            | _ -> args)
        | LetTerm (tvar, _, def, body, _) ->
            Set.union (term def) (Set.remove (term body) tvar)
      in
      let r = term t in
      if share_check && not (Set.equal r (tvs_of_tree t)) then
        Stdlib.Printf.eprintf "[share-check] term-tvs-of DIFF\n%!";
      r

  let pvs_of term =
    Set.Poly.map ~f:fst (Formula.predicate_signatures_of_term term)

  let fvs_of atm =
    Set.union (tvs_of atm)
    @@ Set.Poly.map ~f:Ident.pvar_to_tvar
    (*ToDo*) @@ pvs_of atm

  let svs_of =
    let let_svar = function
      | Sort.SVar svar -> Set.Poly.singleton svar
      | _ -> Set.Poly.empty
    in
    fold
      ~f:
        (object
           method fvar _ sort = let_svar sort

           method fapp fsym args =
             Set.Poly.union_list
             @@
             match fsym with
             | T_bool.Formula phi -> Formula.svs_of phi :: args
             | _ -> (* ToDo: fsym may contain sort variables? *) args

           method flet _ sort def body =
             Set.Poly.union_list [ def; body; let_svar sort ]
        end)

  (* [keep]: only the variables it holds of are collected; the result is
     [Set.filter ~f:(fst >> keep)] of the unrestricted one, since the filter
     commutes with every union, difference and removal below, and costs
     nothing where few are kept (the set operations on the whole environment
     dominate a long formula's traversal otherwise) *)
  let term_sort_env_of ?(keep = fun _ -> true) ?(bvs = Set.Poly.empty) t =
    (* One walk with an accumulator.  [bvs] holds the variables a binder above
       has bound (an array lambda, a [let]); [bound] holds the pairs an
       enclosing [let] removes from its body's result.  A pair found at a leaf
       is added unless its variable is in [bvs] (variables only) or the pair
       is in [bound]; the result is the set of the fold over the term in which
       every node builds its children's sets and unions them, because union is
       the only combination and a removal at a binder takes out exactly the
       pairs found below it.  Live memory is the result and the recursion's
       depth: the fold built one closure per node of the term (per node of
       its tree, so a term whose subterms are physically shared paid for each
       occurrence) before applying any. *)
    let add bound acc p = if Set.mem bound p then acc else Set.add acc p in
    let rec go bvs bound acc = function
      | Var (x, sort, _) ->
          if Set.mem bvs x || not (keep x) then acc else add bound acc (x, sort)
      | FunApp (fsym, args, _) ->
          let bvs =
            match fsym with
            | T_array.ALambda ((x, _), _) -> Set.add bvs x
            | _ -> bvs
          in
          let acc =
            match fsym with
            | FVar (x, sargs, sret) when (not @@ is_defined_fvar x) && keep x ->
                add bound acc (x, Sort.mk_fun (sargs @ [ sret ]))
            | T_bool.Formula phi ->
                Set.fold
                  (Formula.term_sort_env_of ~keep ~bvs phi)
                  ~init:acc ~f:(add bound)
            | _ -> acc
          in
          List.fold args ~init:acc ~f:(go bvs bound)
      | LetTerm (x, sort, def, body, _) ->
          (* the definition is outside [x]'s scope, so an [x] free in it
             stays; the body is read with [x] bound *)
          let acc = go bvs bound acc def in
          go (Set.add bvs x) (Set.add bound (x, sort)) acc body
    in
    go bvs Set.Poly.empty Set.Poly.empty t

  let pred_sort_env_of ?(bpvs = Set.Poly.empty) t =
    fold
      ~f:
        (object
           method fvar _ _ _ = Set.Poly.empty

           method fapp fsym args bpvs =
             Set.Poly.union_list
             @@ (match fsym with
                | T_bool.Formula phi -> Formula.pred_sort_env_of ~bpvs phi
                | _ -> Set.Poly.empty)
                :: List.map args ~f:(fun t -> t bpvs)

           method flet _ _ def body bpvs = Set.union (def bpvs) (body bpvs)
        end)
      t bpvs

  let sort_env_of ?(bpvs = Set.Poly.empty) t =
    Set.union (term_sort_env_of t)
    @@ pred_to_sort_env @@ pred_sort_env_of ~bpvs t

  (* The value standing for a datatype parameter in [Value.DTCons], which
     only carries the parameter's sort: its one reader turns it back into a
     term and takes [sort_of].  A datatype parameter gets a constructor of
     that datatype with its own parameters' witnesses and NO fields, so the
     witness is as finite as the sort term.  A full dummy value does not end
     for a nested datatype: the dummy of [Tree] (a field of sort [Lst Tree])
     holds a [Lst Tree] value, whose parameter is [Tree] again.  Any other
     sort gets [value (mk_dummy sort)], as before.
     Guarantees: terminates on every sort; [Term.sort_of] of the term the
     witness converts back to is [sort]. *)
  let rec param_witness value sort =
    match sort with
    | T_dt.SDT dt when Datatype.is_dt dt -> (
        match Datatype.conses_of dt with
        | cons :: _ ->
            Value.DTCons
              ( Datatype.name_of_cons cons,
                List.map (Datatype.params_of dt) ~f:(param_witness value),
                [] )
        | [] -> value (Term.mk_dummy sort))
    | _ -> value (Term.mk_dummy sort)

  let rec value_of = function
    | FunApp (T_bool.Formula (Formula.Atom (Atom.True _, _)), _, _) ->
        Value.Bool true
    | FunApp (T_bool.Formula (Formula.Atom (Atom.False _, _)), _, _) ->
        Value.Bool false
    | FunApp (T_int.Int n, _, _) -> Value.Int n
    | FunApp (T_real.Real r, _, _) -> Value.Real r
    | FunApp (T_bv.BVNum (size, i), [], _) -> Value.BV (size, i)
    | FunApp (T_array.AConst (si, _), [ t ], _) ->
        Value.Arr (value_of @@ mk_dummy si, value_of t, Map.Poly.empty)
    | FunApp (T_array.AStore _, [ t1; t2; t3 ], _) -> (
        match value_of t1 with
        | Value.Arr (dummy, v, m) ->
            let v2 = value_of t2 in
            let v3 = value_of t3 in
            if Value.eq v v3 then Value.Arr (dummy, v, Map.Poly.remove m v2)
            else Value.Arr (dummy, v, Map.Poly.set m ~key:v2 ~data:v3)
        | _ ->
            failwith @@ "Array store: first term must be an array, but got "
            ^ Term.str_of t1)
    | FunApp (T_tuple.TupleCons sorts, ts, _) ->
        let ts' = List.map ~f:value_of ts in
        if List.length ts' <> List.length sorts then
          failwith "Tuple constructor: number of terms does not match sorts";
        Value.TupleCons ts'
    | FunApp (T_dt.DTCons (name, sorts, dt), ts, _) ->
        let vs = List.map ~f:value_of ts in
        if List.length vs <> List.length sorts then
          failwith "Datatype constructor: number of terms does not match sorts";
        Value.DTCons
          ( name,
            List.map (Datatype.params_of dt) ~f:(param_witness value_of),
            vs )
    | t ->
        (* The term is printed in the message only when it is small.  Callers
           ask [value_of] of terms that are usually not values and catch the
           failure to learn so (the simplifier, of the two indices of every
           store over a store), and printing a term costs its size as a tree:
           an index that is a hash expression with every operand shared was
           printed, and the text dropped, once per such store. *)
        let rec within budget = function
          | Var _ -> budget - 1
          | FunApp (T_bool.Formula _, _, _) -> -1
          | FunApp (_, args, _) ->
              List.fold args ~init:(budget - 1) ~f:(fun budget arg ->
                  if budget < 0 then budget else within budget arg)
          | LetTerm (_, _, def, body, _) ->
              let budget = within (budget - 1) def in
              if budget < 0 then budget else within budget body
        in
        failwith @@ "[value_of] "
        ^ if within 100 t >= 0 then str_of t else "a term that is not small"

  let funsyms_of =
    fold
      ~f:
        (object
           method fvar _ _ = Set.Poly.empty

           method fapp fsym args =
             Set.union (Set.Poly.union_list args)
             @@
             match fsym with
             | T_bool.Formula phi -> Formula.funsyms_of phi
             | _ -> Set.Poly.singleton fsym

           method flet _ _ def body = Set.union def body
        end)

  let predsyms_of =
    fold
      ~f:
        (object
           method fvar _ _ = Set.Poly.empty

           method fapp fsym args =
             Set.union (Set.Poly.union_list args)
             @@
             match fsym with
             | T_bool.Formula phi -> Formula.predsyms_of phi
             | _ -> Set.Poly.empty

           method flet _ _ def body = Set.union def body
        end)

  let rec fvar_apps_of = function
    | Var _ -> Set.Poly.empty
    | FunApp (fsym, args, _) as t ->
        Set.Poly.union_list
        @@ (match fsym with
           | FVar (_, _, _) -> Set.Poly.singleton t
           | T_bool.Formula phi -> Formula.fvar_apps_of phi
           | _ -> Set.Poly.empty)
           :: List.map args ~f:fvar_apps_of
    | LetTerm (_, _, def, body, _) ->
        Set.union (fvar_apps_of def) (fvar_apps_of body)

  let rec number_of_quantifiers = function
    | Var _ -> 0
    | FunApp (fsym, args, _) ->
        Integer.sum_list
        @@ (match fsym with
           | T_bool.Formula phi -> Formula.number_of_quantifiers phi
           | _ -> 0)
           :: List.map args ~f:number_of_quantifiers
    | LetTerm (_, _, def, body, _) ->
        number_of_quantifiers def + number_of_quantifiers body

  let rec pathexps_of ?(bvs = Set.Poly.empty) t =
    if is_pathexp t then Set.Poly.singleton t
    else
      match t with
      | Var (var, _, _) ->
          if Set.mem bvs var then Set.Poly.empty else Set.Poly.singleton t
      | FunApp (fsym, args, _) ->
          let bvs =
            match fsym with
            | T_array.ALambda ((x, _), _) -> Set.add bvs x
            | _ -> bvs
          in
          Set.Poly.union_list
          @@ (match fsym with
             | FVar (_, _, _) -> Set.Poly.singleton t
             | T_bool.Formula phi -> Formula.pathexps_of ~bvs phi
             | _ -> Set.Poly.empty)
             :: List.map args ~f:(pathexps_of ~bvs)
      | LetTerm (x, _, def, body, _) ->
          Set.(union (pathexps_of ~bvs def) (pathexps_of ~bvs:(add bvs x) body))

  let rec filtered_terms_of ~f t =
    Set.union
      (if f t then Set.Poly.singleton t else Set.Poly.empty)
      (match t with
      | FunApp (T_bool.Formula phi, _, _) -> Formula.filtered_terms_of ~f phi
      | FunApp (T_array.ALambda _, _, _) ->
          (* do not descend into a lambda: the subterms of its body mention the
             binder, and callers (qualifier and template synthesis) use the
             result outside that scope *)
          Set.Poly.empty
      | FunApp (_, args, _) ->
          Set.Poly.union_list @@ List.map args ~f:(filtered_terms_of ~f)
      | LetTerm (_, _, def, body, _) ->
          Set.union (filtered_terms_of ~f def) (filtered_terms_of ~f body)
      | _ -> Set.Poly.empty)

  let rec atoms_of ?(pos = true) = function
    | Var (_, _, _) -> (Set.Poly.empty, Set.Poly.empty)
    | FunApp (T_bool.Formula phi, args, _) ->
        assert (List.is_empty args);
        let pos, neg = Formula.atoms_of ~pos phi in
        let poss1, negs1 = List.unzip @@ List.map args ~f:Term.atoms_of in
        (Set.Poly.union_list (pos :: poss1), Set.Poly.union_list (neg :: negs1))
    | FunApp (_fsym, args, _) ->
        let poss1, negs1 = List.unzip @@ List.map args ~f:Term.atoms_of in
        (* ToDo: distinction between pos and neg is arbitrary since fsym is ignored *)
        (Set.Poly.union_list poss1, Set.Poly.union_list negs1)
    | LetTerm (_, _, def, body, _) ->
        let pos1, neg1 = atoms_of ~pos def in
        let pos2, neg2 = atoms_of ~pos body in
        (Set.union pos1 pos2, Set.union neg1 neg2)

  (* assume that the argument is let-normalized *)
  let rec body_of_let = function
    | LetTerm (_, _, _, body, _) -> body_of_let body
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.body_of_let phi), [], info)
    | t -> t

  let rec number_of_pvar_apps ?(ex = Map.Poly.empty) is_pos = function
    | FunApp (T_bool.Formula phi, _, _) ->
        Formula.number_of_pvar_apps ~ex is_pos phi
    | LetTerm (x, _, def, body, _) ->
        let def_size = number_of_pvar_apps ~ex is_pos def in
        number_of_pvar_apps
          ~ex:(Map.Poly.set ~key:x ~data:def_size ex)
          is_pos body
    | Var (x, _, _) -> (
        match Map.Poly.find ex x with Some i -> i | None -> 0)
    | FunApp (_, ts, _) ->
        Integer.sum_list @@ List.map ts ~f:(number_of_pvar_apps ~ex is_pos)

  (* The legacy node count, kept exactly because about a hundred size bounds,
     budgets and smallest-first orders across the solver were set against it.
     Contract: on a value in which no [let]-bound variable occurs inside an
     embedded formula ([T_bool.Formula]), a [let] formula's body or a
     fixpoint's body, and no binder reuses a [let]-bound name (in particular
     on every let-free value), this is [expanded_size]: the node
     count of the value with every [let] inlined.  Elsewhere it is not: the
     binding's size does not reach a formula embedded in the term (the
     variable counts 1 there), and a binder that shadows a [let]-bound name is
     still counted as the definition.  It never exceeds [expanded_size] on an
     alpha-renamed value.  A consumer that needs the expansion's size reads
     [expanded_size]; moving one over changes its decisions on inputs with
     such [let]s, so it is a measured change, not a repair. *)
  let ast_size_raw t =
    let rec ast_size ~ex = function
      | Var (var, _, _) -> (
          match Map.Poly.find ex var with
          | Some size -> size (*ToDo*)
          | None -> 1)
      | FunApp (sym, args, _) -> (
          Integer.sum_list (1 :: List.map ~f:(ast_size ~ex) args)
          +
          match sym with
          | T_bool.Formula phi -> Formula.ast_size (*ToDo*) phi - 1
          | _ -> 0)
      | LetTerm (var, _, def, body, _) ->
          ast_size ~ex:(Map.Poly.set ex ~key:var ~data:(ast_size ~ex def)) body
    in
    ast_size ~ex:Map.Poly.empty t

  (* The tree size of the value with every [let] inlined ([elim_let]),
     computed without inlining.  [env] maps each [let]-bound variable in scope
     to [expansion_sizes] of its definition: the size of the definition's
     expansion as a term, and its size once [elim_let] has turned it into a
     formula, which is what a Boolean binding read as a nullary predicate atom
     becomes (the expansion itself where it is an embedded formula, an
     equation with [true] two nodes larger otherwise).  A bound variable counts
     its definition's term size, every other variable 1.  A [let] node counts
     nothing, a function application 1 plus its arguments, and an embedded
     formula [T_bool.Formula phi] counts as [phi] (the wrapper has no node of
     its own, as in [ast_size]).  A binder -- an array [lambda]'s variable
     here, a quantifier's, a fixpoint's or a [let rec]'s parameters in
     formulas -- removes its names from [env], so a shadowed name counts as
     itself, as it does after capture-avoiding inlining.  Linear in the value
     as written; it never builds the expansion, which can be exponentially
     larger, and the count saturates at [max_int] ([size_add]): exact below
     it, [max_int] for an expansion of at least that many nodes, never
     negative.  Agrees with [ast_size] on every value where the latter's
     contract holds and the expansion has fewer than [max_int] nodes. *)
  let rec expanded_size_under env = function
    | Var (x, _, _) ->
        Option.value_map ~default:1 ~f:fst (Map.Poly.find env x)
    | FunApp (T_bool.Formula phi, args, _) ->
        size_add
          (Formula.expanded_size_under env phi)
          (size_sum args ~f:(expanded_size_under env))
    | FunApp (T_array.ALambda ((x, _), _), args, _) ->
        let env = Map.Poly.remove env x in
        size_add 1 (size_sum args ~f:(expanded_size_under env))
    | FunApp (_, args, _) ->
        size_add 1 (size_sum args ~f:(expanded_size_under env))
    | LetTerm (x, _, def, body, _) ->
        expanded_size_under
          (Map.Poly.set env ~key:x ~data:(expansion_sizes env def))
          body

  and expansion_sizes env t =
    let size = expanded_size_under env t in
    let rec as_formula env = function
      | FunApp (T_bool.Formula phi, [], _) -> Formula.expanded_size_under env phi
      | LetTerm (x, _, def, body, _) ->
          as_formula
            (Map.Poly.set env ~key:x ~data:(expansion_sizes env def))
            body
      | Var (x, _, _) when Map.Poly.mem env x -> snd (Map.Poly.find_exn env x)
      | t -> size_add 2 (expanded_size_under env t)
    in
    (size, as_formula env t)

  let expanded_size t = expanded_size_under Map.Poly.empty t

  let ast_size t = AstSizeCensus.wrap "term" ast_size_raw expanded_size t

  let rec occur_times ?(map = Map.Poly.empty) x = function
    | Var (tvar, _, _) -> (
        if Stdlib.(x = tvar) then 1
        else match Map.Poly.find map tvar with Some i -> i | _ -> 0)
    | FunApp (T_bool.Formula phi, _, _) -> Formula.occur_times ~map x phi
    | FunApp (_, ts, _) ->
        Integer.sum_list @@ List.map ts ~f:(occur_times ~map x)
    | LetTerm (var, _, def, body, _) ->
        let map =
          Map.Poly.add_exn ~key:var ~data:(occur_times ~map x def) map
        in
        occur_times ~map x body

  let rec sort_of = function
    | Var (_, sort, _) -> sort
    | FunApp (FVar (_, sargs, sret), args, _) ->
        Sort.mk_fun @@ (List.drop sargs @@ List.length args) @ [ sret ]
    | FunApp (T_bool.Formula _, [], _) -> T_bool.SBool
    | FunApp (T_bool.IfThenElse, [ _; t; _ ], _) -> sort_of t
    | FunApp (T_int.Int _, [], _)
    | FunApp
        ((T_int.(Neg | Nop | Abs) | T_irb.(RealToInt | BVToInt _)), [ _ ], _)
    | FunApp (T_int.(Add | Sub | Mul | Div _ | Rem _ | Power), _, _) ->
        T_int.SInt
    | FunApp (T_int.Case _, _ :: t :: _, _) -> sort_of t
    | FunApp (T_real.Real _, [], _)
    (* an algebraic number carries its defining polynomial inside its symbol *)
    | FunApp (T_real.Alge _, [], _)
    | FunApp ((T_real.(RNeg | RAbs) | T_irb.IntToReal), [ _ ], _)
    | FunApp (T_real.(RAdd | RSub | RMul | RDiv | RPower), _, _) ->
        T_real.SReal
    | FunApp (T_bv.BVNum (size, _), [], _)
    | FunApp ((T_bv.BVNot size | T_bv.BVNeg size | T_irb.IntToBV size), [ _ ], _)
    | FunApp
        ( T_bv.(
            ( BVNot size
            | BVAnd size
            | BVOr size
            | BVXor size
            | BVNand size
            | BVNor size
            | BVXnor size
            | BVAdd size
            | BVSub size
            | BVMul size
            | BVDiv (size, _)
            | BVRem (size, _)
            | BVSMod size
            | BVSHL size
            | BVLSHR size
            | BVASHR size )),
          _,
          _ ) ->
        T_bv.SBV size
    | FunApp (T_bv.BVEXTRACT (_size, h, l), [ _ ], _) ->
        T_bv.SBV (Some (h - l + 1))
    | FunApp (T_bv.(BVSEXT (size, ext) | BVZEXT (size, ext)), [ _ ], _) ->
        T_bv.SBV (T_bv.ext_size size ext)
    | FunApp (T_bv.BVCONCAT (size1, size2), _, _) ->
        T_bv.SBV (T_bv.add_size size1 size2)
    | FunApp ((T_fp.(FPNum _ | FPOp _ | FPConv _) as fsym), _, _) -> (
        match T_fp.sorts_of_fsym fsym with
        | Some (_, sret) -> sret
        | None -> assert false)
    | FunApp (T_num.Value (_, sv), [], _)
    | FunApp (T_num.NNeg sv, [ _ ], _)
    | FunApp
        ( T_num.(
            ( NAdd sv
            | NSub sv
            | NMul sv
            | NDiv (sv, _)
            | NRem (sv, _)
            | NPower sv )),
          _,
          _ ) ->
        Sort.SVar sv
    | FunApp (T_string.StrConst _, _, _) -> T_string.SString
    | FunApp (T_trace.(TrEpsilon | TrSymbol _), [], _) -> T_trace.STrace true
    | FunApp
        ( T_trace.(TrConcat fin | TrLeftQuotient fin | TrRightQuotient fin),
          [ _; _ ],
          _ ) ->
        T_trace.STrace fin
    | FunApp (T_regex.(RegEmpty | RegFull | RegAllChar | RegEpsilon), [], _) ->
        T_regex.SRegEx
    | FunApp
        (T_regex.(RegStr | RegComplement | RegStar | RegPlus | RegOpt), [ _ ], _)
      ->
        T_regex.SRegEx
    | FunApp (T_regex.(RegConcat | RegUnion | RegInter), [ _; _ ], _) ->
        T_regex.SRegEx
    | FunApp (T_seq.SqEmpty se, _, _) | FunApp (T_seq.SqUnit se, _, _) ->
        T_seq.SSeq se
    | FunApp (T_seq.SqConcat se, _, _)
    | FunApp (T_seq.SqExtract se, _, _)
    | FunApp (T_seq.SqStore se, _, _) ->
        T_seq.SSeq se
    | FunApp (T_seq.SqLen _, _, _) -> T_int.SInt
    | FunApp (T_seq.SqNth se, _, _) -> se
    | FunApp (T_array.AConst (s1, s2), _, _) -> T_array.SArray (s1, s2)
    | FunApp (T_array.AStore (s1, s2), [ _; _; _ ], _) -> T_array.SArray (s1, s2)
    | FunApp (T_array.ASelect (_s1, s2), [ _; _ ], _) -> s2
    | FunApp (T_array.ALambda ((_, s1), s2), [ _ ], _) -> T_array.SArray (s1, s2)
    | FunApp (T_tuple.TupleCons sorts, _, _) -> T_tuple.STuple sorts
    | FunApp (T_tuple.TupleSel (sorts, i), [ _ ], _) -> List.nth_exn sorts i
    | FunApp (T_dt.DTCons (_, _, dt), _, _) -> Datatype.sort_of dt
    | FunApp (T_dt.DTSel (_, _, sort), _, _) -> sort
    | FunApp (T_ref.Ref sort, [ _ ], _) -> T_ref.SRef sort
    | FunApp (T_ref.Deref sort, [ _ ], _) -> sort
    | FunApp (T_ref.Update _, [ _; _ ], _) -> Datatype.mk_unit_sort ()
    | LetTerm (_, _, _, body, _) -> sort_of body
    | t -> failwith ("error at sort_of: " ^ str_of t)

  and div_rem_of = function
    | Var (_, _, _) -> Set.Poly.empty
    | FunApp (T_bool.Formula phi, [], _) -> Formula.div_rem_of phi
    | FunApp (T_int.(Div _ | Rem _), [ t1; t2 ], _) ->
        Set.add (Set.union (div_rem_of t1) (div_rem_of t2)) (t1, t2)
    | FunApp (_, args, _) -> Set.Poly.union_list @@ List.map ~f:div_rem_of args
    | LetTerm (_, _, def, body, _) ->
        Set.union (div_rem_of def) (div_rem_of body)

  (* [div_rem_of] with each pair's rounding mode: [a div_m b] and [a rem_m b]
     share an entry, and the same operands under two modes are two entries,
     since their quotients differ when either operand is negative. *)
  and div_rem_mode_of = function
    | Var (_, _, _) -> Set.Poly.empty
    | FunApp (T_bool.Formula phi, [], _) -> Formula.div_rem_mode_of phi
    | FunApp (T_int.(Div m | Rem m), [ t1; t2 ], _) ->
        Set.add
          (Set.union (div_rem_mode_of t1) (div_rem_mode_of t2))
          (m, t1, t2)
    | FunApp (_, args, _) ->
        Set.Poly.union_list @@ List.map ~f:div_rem_mode_of args
    | LetTerm (_, _, def, body, _) ->
        Set.union (div_rem_mode_of def) (div_rem_mode_of body)

  let rec has_no_let = function
    | Var (_, _, _) -> true
    | FunApp (T_bool.Formula phi, [], _) -> Formula.has_no_let phi
    | FunApp (_, args, _) -> List.for_all args ~f:has_no_let
    | LetTerm (_, _, _def, _body, _) -> false

  (** Substitution *)

  (* in a scope of [with_shared_rename], a node with arguments met again under
     the same map gets its first result *)
  let rec rename map t =
    match (Stdlib.Domain.DLS.get rename_scope, t) with
    | Some (tt, _), (FunApp (_, _ :: _, _) | LetTerm _) ->
        PhysMemo.memo tt t map () (fun () -> rename_node map t)
    | _ -> rename_node map t

  and rename_node map = function
    | Var (var', sort, info) as t -> (
        match Map.Poly.find map var' with
        | None -> t
        | Some var -> Var (var, sort, info))
    | FunApp (sym, ts, info) ->
        FunApp (rename_fun_sym map sym, List.map ~f:(rename map) ts, info)
    | LetTerm (var, sort, def, body, info) -> (
        match Map.Poly.find map var with
        | Some var -> LetTerm (var, sort, rename map def, rename map body, info)
        | None -> LetTerm (var, sort, rename map def, rename map body, info))

  (* Boolean term binders shadow only a predicate's nullary spelling.
     Expand a name-only map over the body's signatures to retain free uses
     of the same name at other arities. Local predicate definitions are
     excluded by the signature collector and remain bound. *)
  let sorted_pvar_renaming_for_bool_scope map params signatures =
    let blocked =
      List.filter_map params ~f:(fun (var, sort) ->
          if is_bool_sort sort then Some (Ident.tvar_to_pvar var) else None)
      |> Set.Poly.of_list
    in
    Set.to_list signatures
    |> List.filter_map ~f:(fun (pred, sorts) ->
           if List.is_empty sorts && Set.mem blocked pred then None
           else Option.map (Map.Poly.find map pred) ~f:(fun target ->
               ((Ident.name_of_pvar pred, sorts), target)))
    |> Map.Poly.of_alist_exn

  let rec rename_pvars map = function
    | FunApp ((T_array.ALambda ((var, sort), _) as sym), [body], info)
      when is_bool_sort sort ->
        let scoped = sorted_pvar_renaming_for_bool_scope map [(var, sort)]
          (pred_sort_env_of body) in
        FunApp (sym, [Term.rename_sorted_pvars scoped body], info)
    | FunApp (sym, args, info) ->
        FunApp
          ( rename_pvars_fun_sym map sym,
            List.map ~f:(rename_pvars map) args,
            info )
    | LetTerm (var, sort, def, body, info) ->
        let body =
          if is_bool_sort sort then
            Term.rename_sorted_pvars
              (sorted_pvar_renaming_for_bool_scope map [(var, sort)]
                 (pred_sort_env_of body)) body
          else rename_pvars map body
        in
        LetTerm (var, sort, rename_pvars map def, body, info)
    | t -> t

  let rec rename_sorted_pvars map = function
    | FunApp ((T_array.ALambda ((var, sort), _) as sym), [body], info)
      when is_bool_sort sort ->
        FunApp (sym,
          [rename_sorted_pvars (Map.Poly.remove map (Ident.name_of_tvar var, [])) body], info)
    | FunApp (sym, args, info) ->
        FunApp
          ( rename_sorted_pvars_fun_sym map sym,
            List.map ~f:(rename_sorted_pvars map) args,
            info )
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            sort,
            rename_sorted_pvars map def,
            rename_sorted_pvars
              (if is_bool_sort sort then
                 Map.Poly.remove map (Ident.name_of_tvar var, []) else map)
              body,
            info )
    | t -> t

  let rec alpha_rename_let ?spelled ?(map = Map.Poly.empty) t =
    alpha_rename_let_scoped ?spelled (let_alpha_context map) t

  (* [spelled]: see [fresh_scoped_let_binder]; computed here when the caller
     has none. The result does not depend on it, which is why the memo below
     is keyed by the term and the context alone. *)
  and alpha_rename_let_scoped ?spelled ctx t =
    let spelled =
      match spelled with
      | Some s -> s
      | None ->
          lazy
            (spelled_for_alpha_rename ctx
               (Formula.names_spelled_in (Formula.eq t t)))
    in
    alpha_rename_let_rec ~spelled ctx t

  and alpha_rename_let_rec ~spelled ctx t =
    match Stdlib.Domain.DLS.get let_pass_scope with
    | None -> alpha_rename_let_node ~spelled ctx t
    | Some tb ->
        PhysMemo.memo tb.alpha_terms t ctx () (fun () ->
            alpha_rename_let_node ~spelled ctx t)

  and alpha_rename_let_node ~spelled ctx = function
    | Var (var, sort, info) ->
        Var (let_alpha_lookup ctx var (Datatype.structural_sort_key sort), sort, info)
    | FunApp ((T_array.ALambda ((x, sort), _) as fsym), [ body ], info) ->
        let ctx = let_alpha_mask ctx x (Datatype.structural_sort_key sort) in
        FunApp (fsym, [ alpha_rename_let_rec ~spelled ctx body ], info)
    | FunApp (fsym, ts, info) ->
        FunApp
          ( alpha_rename_let_fun_sym ~spelled ctx fsym,
            List.map ts ~f:(alpha_rename_let_rec ~spelled ctx), info )
    | LetTerm (var, sort, def, body, info) ->
        let names t = Formula.names_spelled_in
            (Formula.eq t t) in
        let var' = fresh_scoped_let_binder ~spelled ctx
            (lazy (Set.add (Set.union (names def) (names body)) var)) in
        let ctx' = let_alpha_add ctx var (Datatype.structural_sort_key sort) var' in
        LetTerm
          ( var', sort, alpha_rename_let_rec ~spelled ctx def,
            alpha_rename_let_rec ~spelled ctx' body, info )

  (* assume that [phi] is let-normalized *)
  let rec replace_let_formula_body phi new_body =
    match phi with
    | Formula.LetFormula (var, sort, def, body, info) ->
        LetTerm (var, sort, def, replace_let_formula_body body new_body, info)
    | _ -> new_body (*ToDo*)

  (* assume that [term] is let-normalized *)
  let rec replace_let_body term new_body =
    match term with
    | LetTerm (var, sort, def, body, info) ->
        LetTerm (var, sort, def, replace_let_body body new_body, info)
    | FunApp (T_bool.Formula phi, [], _) when Formula.is_let_formula phi ->
        replace_let_formula_body phi new_body
    | _ -> new_body (*ToDo*)

  (* free variables of the range of a substitution, computed on demand: a
     binder-free term never forces it *)
  let range_fvs map =
    lazy (Set.Poly.union_list @@ List.map (Map.Poly.data map) ~f:fvs_of)

  (* [subst_summary tb t]: the names spelled in [t], as bits of one int: the
     low [summary_width] bits for the names of its variables and function
     variables ([Var], [FVar]), the next [summary_width] for the names its
     binders bind ([LetTerm], [ALambda]); a name sets the bit its hash picks,
     so the summary over-approximates the set of names (two names may share a
     bit).  A node holding a formula ([T_bool.Formula]) has every bit set,
     since the formula's names are not read.  A function of the node alone
     (it draws no name and reads no mutable state), remembered per node in
     the scope's table [tb.st_sum].  Guarantees: if a name [x] is the name of
     a variable or function variable occurring in [t] (free or bound), then
     [name_bits x] is in the low half; if [x] is bound by a binder in [t],
     [name_bits x] shifted by [summary_width] is in the high half. *)
  let summary_width = 31

  let name_bits (x : Ident.tvar) = 1 lsl (Stdlib.Hashtbl.hash x mod summary_width)

  let summary_all = (1 lsl (2 * summary_width)) - 1

  let rec subst_summary tb term =
    match term with
    | Var (x, _, _) -> name_bits x
    | _ ->
        PhysMemo.memo tb.st_sum term () () (fun () ->
            match term with
            | Var _ -> assert false
            | FunApp (T_bool.Formula _, _, _) -> summary_all
            | FunApp (sym, ts, _) ->
                let own =
                  match sym with
                  | FVar (x, _, _) -> name_bits x
                  | T_array.ALambda ((x, _), _) ->
                      name_bits x lsl summary_width
                  | _ -> 0
                in
                List.fold ts ~init:own ~f:(fun acc t ->
                    acc lor subst_summary tb t)
            | LetTerm (x, _, def, body, _) ->
                (name_bits x lsl summary_width)
                lor subst_summary tb def lor subst_summary tb body)

  (* [untouched tb rfvs map term]: [term]'s summary shows no name of a key of
     [map] among its variables, and (when it has binders) none of them among
     the names of [rfvs] -- so [subst_rfvs_node rfvs map term] would return a
     value equal to [term] and draw no fresh name: the substitution replaces
     only a variable or function variable named by a key, a [T_bool.Formula]
     node (all bits) is never reported untouched, and a fresh name is drawn
     only for a binder whose name is in [rfvs].  Forces [rfvs] only for a node
     with binders.  The bits of the last map and range set are kept in [tb]
     (both compared by physical identity). *)
  let untouched tb rfvs map term =
    let s = subst_summary tb term in
    let keys =
      let o = Stdlib.Obj.repr map in
      match tb.st_keys with
      | Some (o', k) when phys_equal o' o -> k
      | _ ->
          let k =
            Map.Poly.fold map ~init:0 ~f:(fun ~key ~data:_ acc ->
                acc lor name_bits key)
          in
          tb.st_keys <- Some (o, k);
          k
    in
    s land keys = 0
    &&
    let binders = s lsr summary_width in
    binders = 0
    ||
    let r =
      let o = Stdlib.Obj.repr rfvs in
      match tb.st_rfvs with
      | Some (o', r) when phys_equal o' o -> r
      | _ ->
          let r =
            Set.fold (Lazy.force rfvs) ~init:0 ~f:(fun acc x ->
                acc lor name_bits x)
          in
          tb.st_rfvs <- Some (o, r);
          r
    in
    binders land r = 0

  (* capture-avoiding: a binder is renamed to a fresh name iff a replacement
     term mentions it; [rfvs] is (a superset of) the free variables of the
     range of [map] *)
  let rec subst_rfvs rfvs map term =
    match term with
    | Var _ -> subst_rfvs_node rfvs map term
    | _ -> (
        (* in a scope of [with_shared_subst], a node met again under the same
           map is not rebuilt, and a node whose summary shows that the
           substitution changes nothing in it is returned as itself *)
        match Stdlib.Domain.DLS.get subst_scope with
        | None -> subst_rfvs_node rfvs map term
        | Some tb ->
            if untouched tb rfvs map term then term
            else
              PhysMemo.memo tb.st_terms term map rfvs (fun () ->
                  subst_rfvs_node rfvs map term))

  and subst_rfvs_node rfvs map term =
    (* Counter draws must also avoid free input names and substitution keys.
       Keep the namespace census lazy for substitutions without a clash. *)
    let occupied = lazy (ref (Set.Poly.union_list
      [ Formula.names_spelled_in (Formula.eq term term); Map.key_set map;
        Set.Poly.union_list (List.map (Map.Poly.data map) ~f:(fun value ->
          Formula.names_spelled_in (Formula.eq value value))) ])) in
    let rec fresh () =
      let name = Ident.mk_fresh_tvar () in
      let taken = Lazy.force occupied in
      if Set.mem !taken name then fresh ()
      else (taken := Set.add !taken name; name)
    in
    (* a node no key of [map] reaches comes back as itself (see [map_shared]),
       so the untouched parts of a substituted term stay shared with it *)
    let map_shared ts =
      let ts' = List.map ~f:(subst_rfvs rfvs map) ts in
      if List.for_all2_exn ts ts' ~f:phys_equal then ts else ts'
    in
    match term with
    | Var (var', sort, _) -> (
        match Map.Poly.find map var' with
        | None -> term
        (* a variable sent to itself (the same name and sort; [info] has one
           value) comes back as itself, so that a substitution that renames
           nothing a node mentions returns the node, shared *)
        | Some (Var (var'', sort', _))
          when Ident.tvar_equal var'' var'
               && (phys_equal sort' sort
                  || try Stdlib.compare sort' sort = 0
                     with Invalid_argument _ -> false) ->
            term
        | Some t -> t)
    | FunApp (T_bool.Formula phi, ts, info) ->
        let phi' = Formula.subst_rfvs rfvs map phi in
        let ts' = map_shared ts in
        if phys_equal phi' phi && phys_equal ts' ts then term
        else FunApp (T_bool.Formula phi', ts', info)
    | FunApp ((T_array.ALambda ((x, s1), s2) as sym), ts, info) ->
        (* the lambda binder shadows any substitution for the same name *)
        let map = Map.Poly.remove map x in
        if (not @@ Map.Poly.is_empty map) && Set.mem (Lazy.force rfvs) x then
          let x' = fresh () in
          let alpha = Map.Poly.singleton x (mk_var x' s1) in
          let alpha_rfvs = lazy (Set.Poly.singleton x') in
          FunApp
            ( T_array.ALambda ((x', s1), s2),
              List.map ts ~f:(fun t ->
                subst_rfvs rfvs map (subst_rfvs alpha_rfvs alpha t)),
              info )
        else FunApp (sym, List.map ~f:(subst_rfvs rfvs map) ts, info)
    | FunApp (sym, ts, info) ->
        let sym' = subst_fun_sym str_of map sym in
        let ts' = map_shared ts in
        if phys_equal sym' sym && phys_equal ts' ts then term
        else FunApp (sym', ts', info)
    | LetTerm (var, sort, def, body, info) ->
        let def' = subst_rfvs rfvs map def in
        let map' = Map.Poly.remove map var in
        if (not @@ Map.Poly.is_empty map') && Set.mem (Lazy.force rfvs) var then
          let var' = fresh () in
          let alpha = Map.Poly.singleton var (mk_var var' sort) in
          let alpha_rfvs = lazy (Set.Poly.singleton var') in
          LetTerm
            (var', sort, def',
             subst_rfvs rfvs map' (subst_rfvs alpha_rfvs alpha body), info)
        else LetTerm (var, sort, def', subst_rfvs rfvs map' body, info)

  let subst map t = subst_rfvs (range_fvs map) map t

  (* Boolean first-order binders shadow only the nullary predicate encoding.
     Keep the target name for any free predicate of another rank. *)
  let complement_bound_nullaries blocked params =
    List.fold params ~init:blocked ~f:(fun blocked (var, sort) ->
      if is_bool_sort sort then Set.add blocked (Ident.tvar_to_pvar var)
      else blocked)

  (* Raw term variables are not predicate occurrences. Only formulas carried
     by terms are complemented; definitions and actual arguments stay outside
     the scopes of the binders whose bodies they supply. *)
  let rec subst_negs_scoped pvars blocked t =
    match t with
    | Var _ -> t
    | _ -> (
        match Stdlib.Domain.DLS.get negs_scope with
        | None -> subst_negs_scoped_node pvars blocked t
        | Some (tt, _) ->
            PhysMemo.memo tt t pvars blocked (fun () ->
                subst_negs_scoped_node pvars blocked t))

  and subst_negs_scoped_node pvars blocked = function
    | Var _ as t -> t
    | FunApp (T_bool.Formula phi, args, info) ->
        FunApp
          ( T_bool.Formula (Formula.subst_negs_scoped pvars blocked phi),
            List.map args ~f:(subst_negs_scoped pvars blocked),
            info )
    | FunApp ((T_array.ALambda (param, _) as sym), args, info) ->
        let blocked = complement_bound_nullaries blocked [param] in
        FunApp (sym, List.map args ~f:(subst_negs_scoped pvars blocked), info)
    | FunApp (fsym, args, info) ->
        FunApp (fsym, List.map args ~f:(subst_negs_scoped pvars blocked), info)
    | LetTerm (var, sort, def, body, info) ->
        let body_blocked = complement_bound_nullaries blocked [(var, sort)] in
        LetTerm
          (var, sort, subst_negs_scoped pvars blocked def,
           subst_negs_scoped pvars body_blocked body, info)

  let subst_negs pvars t = subst_negs_scoped pvars Set.Poly.empty t
  let subst_neg pvar t = subst_negs (Set.Poly.singleton pvar) t

  (* [subst_preds psub term] replaces every occurrence in [term] of a
     predicate variable of [psub] by its definition, capture-avoidingly: an
     atom of it inside [T_bool.Formula] (through [Formula.subst_preds]), and a
     Boolean-sorted variable of its name, which is how a nullary predicate
     WITHOUT dependency arguments is written in term position, when its
     definition has no parameter.  Assumes that no other term denotes an
     occurrence: a variable of a non-Boolean sort is never one, which holds
     because the SMT-LIB reader writes a Boolean unknown with dependency
     arguments in term position as its applied atom under [T_bool.Formula].
     An occurrence of another shape would be left as it is, unreplaced. *)
  let rec subst_preds psub term =
    match term with
    | Var _ -> subst_preds_node psub term
    | _ -> (
        match Stdlib.Domain.DLS.get preds_scope with
        | None -> subst_preds_node psub term
        | Some (tt, _) ->
            PhysMemo.memo tt term psub () (fun () -> subst_preds_node psub term))

  and subst_preds_node psub = function
    | Var (var, sort, _) as term -> (
        if not (is_bool_sort sort) then term
        else match Map.Poly.find psub (Ident.tvar_to_pvar var) with
        | Some ([], phi) -> T_bool.of_formula phi
        | Some _ | None -> term)
    | FunApp (T_array.ALambda (param, result), [body], info) ->
        let params, body, scoped = Term.scope_pred_subst psub [param] body in
        FunApp (T_array.ALambda (List.hd_exn params, result),
          [subst_preds scoped body], info)
    | FunApp (sym, args, info) ->
        let args = List.map args ~f:(subst_preds psub) in
        let sym = match sym with
          | T_bool.Formula phi -> T_bool.Formula (Formula.subst_preds psub phi)
          | _ -> sym
        in
        mk_fsym_app ~info sym args
    | LetTerm (var, sort, def, body, info) ->
        let def = subst_preds psub def in
        let params, body, scoped = Term.scope_pred_subst psub [(var, sort)] body in
        let var, sort = List.hd_exn params in
        mk_let_term ~info var sort def (subst_preds scoped body)

  (* [pred_subst_free_vars psub]: the variables a replacement of [psub] has
     free outside its own formals, split into term variables and nullary
     Boolean predicate variables (outside its Boolean formals) -- the names a
     binder must not capture when the replacements are inserted under it.

     A function of [psub] alone, and every binder a substitution passes
     through sees the same map unless the binder shadows one of its keys; so
     the last map asked about and its answer are kept per domain and reused
     when the next map is physically the same.  Recomputing it at every
     binder walked every replacement formula once per binder, which on a
     clause set with large definitions and deep quantifier nesting (a
     predicate elimination substituting its bounds) took minutes.  The kept
     maps are immutable and stay reachable from the cache, so a physically
     equal map has the same bindings and the answer is exact.

     The last [pred_subst_free_slots] maps are kept, most recent first, not
     only the last one: a caller that applies a few substitutions in turn
     to a list of formulas (the mu-elimination rewriting each predicate of a
     strongly connected component by one of three maps chosen per
     predicate, each map holding one replacement per member) otherwise
     recomputed the answer, a walk over every replacement, at each switch,
     which made that loop quadratic in the component's size. *)
  let pred_subst_free_slots = 8

  let pred_subst_free_cache = Stdlib.Domain.DLS.new_key (fun () -> ref [])

  let pred_subst_free_vars psub =
    let cache = Stdlib.Domain.DLS.get pred_subst_free_cache in
    match
      if Atomic.get pred_subst_free_memo_on then
        List.find !cache ~f:(fun (psub', _) -> phys_equal psub' psub)
      else None
    with
    | Some ((_, frees) as hit) ->
        (* keep the hit first, so the slots hold the maps used last *)
        if not (phys_equal (fst (List.hd_exn !cache)) psub) then
          cache := hit :: List.filter !cache ~f:(fun (psub', _) ->
            not (phys_equal psub' psub));
        frees
    | None ->
        let frees =
          Map.Poly.fold psub ~init:(Set.Poly.empty, Set.Poly.empty)
            ~f:(fun ~key:_ ~data:(formals, phi) (terms, bools) ->
              match phi with
              | Formula.Atom (Atom.App (Predicate.Var (pvar, sorts), args, _), _)
                when List.for_all args ~f:(function Var _ -> true | _ -> false) ->
                  (* the common replacement, a predicate variable applied to
                     variables: its term variables are the arguments and its
                     one predicate variable is the head, so the general case
                     below gives these sets; they are added one element at a
                     time instead of through a set per argument, which on
                     replacements of several hundred arguments was most of
                     the cost *)
                  let bound = Set.Poly.of_list (List.map formals ~f:fst) in
                  let terms =
                    List.fold args ~init:terms ~f:(fun terms -> function
                      | Var (x, _, _) when not (Set.mem bound x) -> Set.add terms x
                      | _ -> terms)
                  in
                  let bools =
                    if List.is_empty sorts then
                      let x = Ident.pvar_to_tvar pvar in
                      if List.exists formals ~f:(fun (y, sort) ->
                           is_bool_sort sort && Ident.tvar_equal x y)
                      then bools else Set.add bools x
                    else bools
                  in
                  (terms, bools)
              | _ ->
              let term_free = Set.diff (Formula.tvs_of phi)
                (Set.Poly.of_list (List.map formals ~f:fst)) in
              let bool_free = Formula.pred_sort_env_of phi
                |> Set.Poly.filter_map ~f:(fun (name, sorts) ->
                  if List.is_empty sorts then Some (Ident.pvar_to_tvar name) else None) in
              let bool_formals = List.filter_map formals ~f:(fun (var, sort) ->
                if is_bool_sort sort then Some var else None) |> Set.Poly.of_list in
              (Set.union terms term_free, Set.union bools (Set.diff bool_free bool_formals)))
        in
        cache := (psub, frees) :: List.take !cache (pred_subst_free_slots - 1);
        frees

  (* Only first-order Boolean nullary occurrences share a term binder's
     scope. Other predicate ranks remain free under a same-spelled binder. *)
  let scope_pred_subst psub params body =
    let psub = List.fold params ~init:psub ~f:(fun psub (var, sort) ->
      let name = Ident.tvar_to_pvar var in
      if is_bool_sort sort then
        match Map.Poly.find psub name with
        | Some ([], _) -> Map.Poly.remove psub name
        | _ -> psub
      else psub)
    in
    let term_free, bool_free = pred_subst_free_vars psub in
    (* the names a fresh binder must avoid, built only when a binder is
       renamed: it walks [body], and building it at every binder made the
       substitution quadratic in a formula's quantifier nesting.  Its content
       is what it always was, so the fresh names drawn are the same. *)
    let taken = lazy (ref (Set.Poly.union_list
      [Set.union term_free bool_free; fvs_of body;
       Set.Poly.map (Map.key_set psub) ~f:Ident.pvar_to_tvar;
       Set.Poly.of_list (List.map params ~f:fst)])) in
    let ren = ref Map.Poly.empty in
    let params = List.map params ~f:(fun (var, sort) ->
      if not (Set.mem term_free var || (is_bool_sort sort && Set.mem bool_free var))
      then (var, sort)
      else
        let taken = Lazy.force taken in
        let fresh = Ident.mk_fresh_tvar_avoiding
          ~prefix:Ident.default_tvar_prefix ~taken:(Set.mem !taken) () in
        taken := Set.add !taken fresh;
        ren := Map.Poly.set !ren ~key:var ~data:(mk_var fresh sort);
        (fresh, sort))
    in
    (params, (if Map.Poly.is_empty !ren then body else subst !ren body), psub)

  (* Replacement bodies are inserted simultaneously. Only their variables
     free outside their own formals can be captured by a caller's binder. *)
  let scope_func_subst fsub params body =
    let fsub = Map.remove_keys fsub (List.map params ~f:fst) in
    let term_free, bool_free = Map.Poly.fold fsub
      ~init:(Set.Poly.empty, Set.Poly.empty)
      ~f:(fun ~key:_ ~data:(formals, value) (terms, bools) ->
        let term_free = Set.diff (tvs_of value)
          (Set.Poly.of_list (List.map formals ~f:fst)) in
        let bool_free = pred_sort_env_of value
          |> Set.Poly.filter_map ~f:(fun (name, sorts) ->
            if List.is_empty sorts then Some (Ident.pvar_to_tvar name) else None) in
        let bool_formals = List.filter_map formals ~f:(fun (var, sort) ->
          if is_bool_sort sort then Some var else None) |> Set.Poly.of_list in
        (Set.union terms term_free, Set.union bools (Set.diff bool_free bool_formals)))
    in
    let free = Set.union term_free bool_free in
    (* built only when a parameter is renamed, as in [scope_pred_subst] *)
    let taken =
      lazy (ref (Set.Poly.union_list
        [ free; fvs_of body; Map.key_set fsub;
          Set.Poly.of_list (List.map params ~f:fst) ]))
    in
    let ren = ref Map.Poly.empty in
    let params = List.map params ~f:(fun (var, sort) ->
      if not (Set.mem term_free var || (is_bool_sort sort && Set.mem bool_free var))
      then (var, sort)
      else
        let taken = Lazy.force taken in
        let fresh = Ident.mk_fresh_tvar_avoiding
          ~prefix:Ident.default_tvar_prefix ~taken:(Set.mem !taken) () in
        taken := Set.add !taken fresh;
        ren := Map.Poly.set !ren ~key:var ~data:(mk_var fresh sort);
        (fresh, sort)) in
    (* [subst] also refreshes a nested binder that happens to spell a newly
       chosen name, so the alpha change itself cannot capture a variable. *)
    (params, (if Map.Poly.is_empty !ren then body else subst !ren body), fsub)

  let rec subst_funcs fsub = function
    | Var (var, _, _) as term -> (
        match Map.Poly.find fsub var with
        | Some ([], value) -> value
        | Some _ -> assert false
        | None -> term)
    | FunApp (T_array.ALambda (param, result), [body], info) ->
        let params, body, fsub = scope_func_subst fsub [param] body in
        FunApp (T_array.ALambda (List.hd_exn params, result),
          [subst_funcs fsub body], info)
    | FunApp (sym, args, info) ->
        let args = List.map args ~f:(subst_funcs fsub) in
        (match sym with
        | T_bool.Formula phi ->
            mk_fsym_app ~info (T_bool.Formula (Formula.subst_funcs fsub phi)) args
        | FVar (var, _, _) -> (
            match Map.Poly.find fsub var with
            | Some (formals, body) ->
                subst (TermSubst.make ~name:(Ident.name_of_tvar var) formals args) body
            | None -> mk_fsym_app ~info sym args)
        | _ -> mk_fsym_app ~info sym args)
    | LetTerm (var, sort, def, body, info) ->
        let def = subst_funcs fsub def in
        let params, body, fsub = scope_func_subst fsub [(var, sort)] body in
        let var, sort = List.hd_exn params in
        mk_let_term ~info var sort def (subst_funcs fsub body)

  let rec subst_sorts map = function
    | Var (x, sort, info) -> Var (x, subst_sorts_sort map sort, info)
    (*| FunApp (T_irb.IntToReal, [Var (tvar, _, info)], _) ->
      Var (tvar, T_real.SReal, info)
      | FunApp (T_irb.RealToInt, [Var (tvar, _, info)], _) ->
      Var (tvar, T_int.SInt, info)
      | FunApp (T_string.StrConst str, _, info) ->
      Var (Ident.Tvar ("\"" ^ str ^ "\""), T_string.SString, info)*)
    | FunApp (sym, args, info) ->
        FunApp
          (subst_sorts_fun_sym map sym, List.map ~f:(subst_sorts map) args, info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            subst_sorts_sort map sort,
            subst_sorts map def,
            subst_sorts map body,
            info )

  let rec subst_conts map = function
    | Var (x, sort, info) -> Var (x, subst_conts_sort map sort, info)
    (*| FunApp (T_irb.IntToReal, [Var (tvar, _, info)], _) ->
      Var (tvar, T_real.SReal, info)
      | FunApp (T_irb.RealToInt, [Var (tvar, _, info)], _) ->
      Var (tvar, T_int.SInt, info)
      | FunApp (T_string.StrConst str, _, info) ->
      Var (Ident.Tvar ("\"" ^ str ^ "\""), T_string.SString, info)*)
    | FunApp (sym, args, info) ->
        FunApp
          (subst_conts_fun_sym map sym, List.map ~f:(subst_conts map) args, info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            subst_conts_sort map sort,
            subst_conts map def,
            subst_conts map body,
            info )

  let rec subst_opsigs map = function
    | Var (x, sort, info) -> Var (x, subst_opsigs_sort map sort, info)
    (*| FunApp (T_irb.IntToReal, [Var (tvar, _, info)], _) ->
      Var (tvar, T_real.SReal, info)
      | FunApp (T_irb.RealToInt, [Var (tvar, _, info)], _) ->
      Var (tvar, T_int.SInt, info)
      | FunApp (T_string.StrConst str, _, info) ->
      Var (Ident.Tvar ("\"" ^ str ^ "\""), T_string.SString, info)*)
    | FunApp (sym, args, info) ->
        FunApp
          ( subst_opsigs_fun_sym map sym,
            List.map ~f:(subst_opsigs map) args,
            info )
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            subst_opsigs_sort map sort,
            subst_opsigs map def,
            subst_opsigs map body,
            info )

  let aconv_tvar ?(prefix = None) =
    fold
      ~f:
        (object
           method fvar tvar sort = mk_var tvar sort

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 mk_fsym_app
                   (T_bool.Formula (Formula.aconv_tvar ~prefix phi))
                   []
             | _, _ -> mk_fsym_app fsym args

           method flet tvar sort def body = mk_let_term tvar sort def body
        end)

  (* [aconv_tvar_norm next t] renames every quantifier and [let] binder of
     [t], including those of formulas embedded by [T_bool.Formula], to names
     drawn from [next], in a traversal order that depends on [t]'s structure
     and not on its bound names; so two alpha-variants give the same term when
     [next] restarts from the same state.
     Assumes: no name [next] returns occurs in [t], free or bound; under that
     assumption the result is alpha-equivalent to [t] (each binder is renamed
     consistently and nothing is captured: the fold is bottom-up, so a body's
     own binders already carry fresh names when its binder is renamed).
     A [let] binds sequentially: [def] is outside the binder's scope and is
     not renamed with it.
     [T_array.ALambda]'s binder is left as it is: callers use the result as a
     formula, and an array lambda's binder is kept globally fresh, which a
     counter restarted per call would break.  Two terms that differ only in
     such a binder therefore get different results. *)
  let aconv_tvar_norm next =
    fold
      ~f:
        (object
           method fvar tvar sort = mk_var tvar sort

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 mk_fsym_app
                   (T_bool.Formula (Formula.aconv_tvar_norm next phi))
                   []
             | _, _ -> mk_fsym_app fsym args

           method flet tvar sort def body =
             let tvar' = next () in
             let raw = Map.Poly.singleton tvar tvar' in
             let bools = if is_bool_sort sort then raw else Map.Poly.empty in
             let calls = if Sort.is_arrow sort then
               Map.Poly.singleton (tvar, sort) tvar' else Map.Poly.empty in
             mk_let_term tvar' sort def
               (Formula.alpha_rename_term_vars raw bools calls body)
        end)

  let aconv_pvar =
    fold
      ~f:
        (object
           method fvar tvar sort = mk_var tvar sort

           method fapp fsym args =
             match (fsym, args) with
             | T_bool.Formula phi, [] ->
                 mk_fsym_app (T_bool.Formula (Formula.aconv_pvar phi)) []
             | _, _ -> mk_fsym_app fsym args

           method flet tvar sort def body = mk_let_term tvar sort def body
        end)

  (* assume that the argument is alpha-renamed *)

  (** Observation *)

  let rec let_env_of ?(map = Map.Poly.empty) = function
    | Var _ -> map
    | FunApp (T_bool.Formula phi, [], _) -> Formula.let_env_of ~map phi
    | FunApp (_, ts, _) ->
        List.fold ts ~init:map ~f:(fun map -> let_env_of ~map)
    | LetTerm (var, _, def, body, _) ->
        let_env_of ~map:(Map.Poly.set map ~key:var ~data:(subst map def)) body

  (* assume that the argument is alpha-renamed *)
  let rec let_sort_env_of ?(map = Map.Poly.empty) = function
    | Var _ -> map
    | FunApp (T_bool.Formula phi, [], _) -> Formula.let_sort_env_of ~map phi
    | FunApp (_, ts, _) ->
        List.fold ts ~init:map ~f:(fun map -> let_sort_env_of ~map)
    | LetTerm (var, sort, _, body, _) ->
        let_sort_env_of ~map:(Map.Poly.set map ~key:var ~data:sort) body

  (** Construction *)

  let insert_let_term tvar sort def info term =
    let names value = Formula.names_spelled_in (Formula.eq value value) in
    let occupied = names term in
    (* A spelling census is conservative across sorted namespaces and includes
       Boolean aliases. A vacuous binding is safe; dropping a used one is not. *)
    if Set.mem occupied tvar then
      let occupied = Set.union occupied (names def) in
      let tvar' = Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
          ~taken:(Set.mem occupied) () in
      let raw = Map.Poly.singleton tvar tvar' in
      let bools = if is_bool_sort sort then raw else Map.Poly.empty in
      let calls = if Sort.is_arrow sort then
          Map.Poly.singleton (tvar, sort) tvar' else Map.Poly.empty in
      LetTerm (tvar', sort, def,
        Formula.alpha_rename_term_vars ~raw_sorts:(Map.Poly.singleton tvar sort)
          raw bools calls term, info)
    else term

  (** Transformation *)

  let rec elim_neq = function
    | Var (var, sort, info) -> Var (var, sort, info)
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.elim_neq phi), [], info)
    | FunApp (fsym, ts, info) -> FunApp (fsym, List.map ts ~f:elim_neq, info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm (var, sort, elim_neq def, elim_neq body, info)

  (* ToDo: it elim_ite requires that LetTerm is eliminated *)
  let rec elim_ite = function
    | Var (var, sort, info) -> [ (Formula.mk_true (), Var (var, sort, info)) ]
    | FunApp (T_bool.IfThenElse, [ t1; t2; t3 ], _) ->
        let cond = Formula.elim_ite @@ Formula.of_bool_term t1 in
        let ncond = Formula.mk_neg cond in
        List.map (elim_ite t2) ~f:(fun (phi, t) -> (Formula.mk_and cond phi, t))
        @ List.map (elim_ite t3) ~f:(fun (phi, t) ->
            (Formula.mk_and ncond phi, t))
    | FunApp (T_bool.Formula phi, [], info) ->
        [
          ( Formula.mk_true (),
            FunApp (T_bool.Formula (Formula.elim_ite phi), [], info) );
        ]
    | FunApp (T_array.ALambda _, [ _ ], _) as term ->
        (* [ALambda] binds a variable in its argument, so the lifting this
           function does must not reach through it: a condition moved out of the
           lambda mentions the binder outside its scope, and the result is a
           formula with a variable nothing binds.  The simplifier's [ite]-lifting
           carries the same guard; this one did not, and the consequence was
           invisible for as long as it was -- every pass converts a clause
           without its variable environment except one, which is switched off in
           every shipped configuration, so the first report of it was that pass
           being blamed for a crash in the conversion that precedes it. *)
        [ (Formula.mk_true (), term) ]
    (* | FunApp (T_int.Neg, [t1], _) ->
       List.map (elim_ite t1) ~f:(fun (phi, t) -> phi, T_int.mk_neg t) *)
    | FunApp (fsym (* ToDo *), [ t1 ], _) ->
        List.map (elim_ite t1) ~f:(fun (phi, t) ->
            (phi, Term.mk_fsym_app fsym [ t ]))
    (* | FunApp
        ( (( T_int.(Add | Sub | Mul | Div _ | Rem _)
           | T_real.(RAdd | RSub | RMul | RDiv) ) as fsym),
          [ t1; t2 ],
          _ ) -> *)
    | FunApp (fsym (* ToDo *), [ t1; t2 ], _) ->
        List.cartesian_product (elim_ite t1) (elim_ite t2)
        |> List.map ~f:(fun ((phi1, t1), (phi2, t2)) ->
            (Formula.and_of [ phi1; phi2 ], Term.mk_fsym_app fsym [ t1; t2 ]))
    | term ->
        if false then print_endline ("can't elim ite :" ^ Term.str_of term);
        [ (Formula.mk_true (), term) ]

  let rec elim_min_max idx = function
    | Var (_, _, _) as term -> term
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.elim_min_max idx phi), [], info)
    | FunApp (FVar (Ident.Tvar ("min" | "max"), _sargs, _sret), args, _info) ->
        List.nth_exn args idx
    | FunApp (fsym, ts, info) ->
        FunApp (fsym, List.map ts ~f:(elim_min_max idx), info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm (var, sort, elim_min_max idx def, elim_min_max idx body, info)

  (* [elim_min_max_list t]: the terms obtained from [t] by replacing every
     application of [min] or [max] (of any arity, a chosen argument's own
     applications included) by one of its arguments, over every combination,
     without duplicates.  At any valuation each application equals the
     argument it attains, so [t]'s value is the value of one of them: [P >= t']
     for every [t'] in the list implies [P >= t], and [P <= t'] for every one
     implies [P <= t].  Where [t] is nondecreasing in each [max] and has no
     [min], [t] is the largest of them, so the first conjunction is exact (and
     dually for [min] and the second).  The list grows as the product of the
     arities.  Selecting the [i]-th argument of every application at once for
     [i = 0, 1, ...], as this did before, misses combinations: [P >= max a b +
     max c d] became [P >= a + c] and [P >= b + d], which a [P] below [a + d]
     satisfies, and a [max] inside a chosen argument was left in place. *)
  (* Under a binder (an array lambda: the body of an integral, a draw, a
     supremum or an infimum) the argument an application attains may change
     with the bound variable, and then no single choice gives the binder's
     value: [unif r. max r (1 - r)] is [3/4] while each choice integrates to
     [1/2], so [P >= 1/2] would pass for an upper bound and [Q <= 1/2] for
     [unif r. min r (1 - r)], which is [1/4], for a lower bound.  An
     application whose arguments mention the variable of an enclosing lambda
     is therefore written as the conditional it equals ([max a b] is
     [if a >= b then a else b], [min] with [<=], folded left at higher arity)
     and is not split; one whose arguments do not mention it has the same
     attained argument throughout the binder's range and is split as above.
     A formula embedded in [t] (a conditional's guard) is a value too, so a
     quantifier in it is treated the same way whatever its polarity (see
     [Formula.elim_min_max_list_at]): [if (forall z. max z (1 - z) >= 1/2)
     then 1 else 0] is [1], while both splits of its guard are false.  So the
     property stated above holds for every [t]. *)
  (* [ite_of_min_max_on xs t]: [t] itself when it is not an application of
     [min] or [max] whose arguments mention a variable of [xs]; otherwise the
     conditional it equals ([max a b] is [if a >= b then a else b], [min]
     with [<=], folded left at higher arity).  One node only; a caller maps it
     over a term or a formula bottom-up.  GUARANTEES: the result equals [t] at
     every valuation, so it may be applied anywhere, under any binder. *)
  let ite_of_min_max_on xs = function
    | FunApp
        (FVar (Ident.Tvar (("min" | "max") as op), _, _), (_ :: _ as args), _)
      when List.exists args ~f:(fun a ->
               let tvs = tvs_of a in
               Set.exists xs ~f:(Set.mem tvs)) ->
        List.reduce_exn args ~f:(fun a b ->
            T_bool.mk_if_then_else
              (T_bool.of_formula
                 (if String.equal op "max" then Formula.geq a b
                  else Formula.leq a b))
              a b)
    | t -> t

  let elim_min_max_list t =
    let product lists =
      List.fold_right lists ~init:[ [] ] ~f:(fun l acc ->
          List.concat_map l ~f:(fun x -> List.map acc ~f:(fun r -> x :: r)))
    in
    (* every [min]/[max] application whose arguments mention [x], as the
       conditional it equals (bottom-up, so nested ones too) *)
    let ite_on x body =
      map_term true body ~f:(ite_of_min_max_on (Set.Poly.singleton x))
    in
    let rec all = function
      | Var (_, _, _) as term -> [ term ]
      | FunApp ((T_array.ALambda ((x, _), _) as fsym), [ body ], info) ->
          List.map (all (ite_on x body)) ~f:(fun body ->
              FunApp (fsym, [ body ], info))
      | FunApp (T_bool.Formula phi, [], info) ->
          List.map (Formula.elim_min_max_list_at ~pos:true ~neg:true phi)
            ~f:(fun phi -> FunApp (T_bool.Formula phi, [], info))
      | FunApp (FVar (Ident.Tvar ("min" | "max"), _sargs, _sret), args, _info)
        ->
          List.concat_map args ~f:all
      | FunApp (fsym, ts, info) ->
          List.map (product (List.map ts ~f:all)) ~f:(fun ts ->
              FunApp (fsym, ts, info))
      | LetTerm (var, sort, def, body, info) ->
          List.concat_map (all def) ~f:(fun def ->
              List.map (all body) ~f:(fun body ->
                  LetTerm (var, sort, def, body, info)))
    in
    List.dedup_and_sort ~compare:Stdlib.compare (all t)

  let rec elim_pvars unknowns = function
    | Var (_, _, _) as term -> term
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.elim_pvars unknowns phi), [], info)
    | FunApp (fsym, ts, info) ->
        FunApp (fsym, List.map ts ~f:(elim_pvars unknowns), info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          (var, sort, elim_pvars unknowns def, elim_pvars unknowns body, info)

  (* whether a let-bound value of sort [right] may stand for an occurrence (or
     be masked by a binder) of sort [left]: the sorts meet up to sort
     variables ([sort_keys_meet]), since before type inference a binder and its
     occurrences can carry a sort variable on one side and the sort it will be
     resolved to on the other, and taking them for different names leaves the
     occurrence free *)
  let same_let_sort left right =
    phys_equal left right
    || sort_keys_meet (Datatype.structural_sort_key left)
         (Datatype.structural_sort_key right)

  (* A surviving binder masks its key and must not capture an inlined
     definition. Avoid source names too, not only earlier fresh draws, or a
     let under an array lambda reads a binder it was not written under.
     Definition values have their binding sort; this is not a type-coercion
     pass. A differently typed entry belongs to another domain. *)
  let scope_let_defs map (var, sort) body =
    let other_domain =
      match Map.Poly.find map var with
      | Some value -> not (same_let_sort sort (sort_of value))
      | None -> false
    in
    let map = if other_domain then map else Map.Poly.remove map var in
    if Map.Poly.is_empty map then ((var, sort), body, map)
    else
      let free = Lazy.force (range_fvs map) in
      if not other_domain && not (Set.mem free var) then ((var, sort), body, map)
      else
        let names term = Formula.names_spelled_in (Formula.eq term term) in
        let taken = Set.Poly.union_list
          (free :: names body :: Map.key_set map
           :: List.map (Map.Poly.data map) ~f:names) in
        let fresh =
          Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
            ~taken:(Set.mem (Set.add taken var)) ()
        in
        let raw = Map.Poly.singleton var fresh in
        let bools = if is_bool_sort sort then raw else Map.Poly.empty in
        let calls = if Sort.is_arrow sort then
            Map.Poly.singleton (var, sort) fresh else Map.Poly.empty in
        ( (fresh, sort),
          Formula.alpha_rename_term_vars
            ~raw_sorts:(Map.Poly.singleton var sort) raw bools calls body,
          map )

  (* Inlining removes this binder, so only a competing map domain needs
     renaming; ordinary introductions keep their existing names and draws. *)
  let prepare_let_binding map ((var, sort) as bind) body =
    match Map.Poly.find map var with
    | Some value when not (same_let_sort sort (sort_of value)) ->
        scope_let_defs map bind body
    | _ -> (bind, body, map)

  (** eliminate let-binding that contains an unknown to be synthesized if the
      argument is let-normalized, then the return value is let-normalized *)
  let rec elim_let_with_unknowns ?(map = Map.Poly.empty) unknowns t =
    match Stdlib.Domain.DLS.get let_pass_scope with
    | None -> elim_let_with_unknowns_node ~map unknowns t
    | Some tb ->
        PhysMemo.memo tb.elu_terms t map unknowns (fun () ->
            elim_let_with_unknowns_node ~map unknowns t)

  and elim_let_with_unknowns_node ~map unknowns = function
    | Var (var, sort, _) as term -> (
        match Map.Poly.find map var with
        | Some t when same_let_sort sort (sort_of t) -> t
        | _ -> term)
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp
          ( T_bool.Formula (Formula.elim_let_with_unknowns ~map unknowns phi),
            [],
            info )
    | FunApp (T_array.ALambda (bind, result), [ body ], info) ->
        let bind, body, map = scope_let_defs map bind body in
        FunApp
          (T_array.ALambda (bind, result),
           [ elim_let_with_unknowns ~map unknowns body ], info)
    | FunApp (fsym, ts, info) ->
        FunApp
          (fsym, List.map ts ~f:(elim_let_with_unknowns ~map unknowns), info)
    | LetTerm (var, sort, def, body, info) ->
        let def' = elim_let_with_unknowns ~map unknowns def in
        if Set.are_disjoint (Term.fvs_of def') unknowns then
          let (var, sort), body, map = scope_let_defs map (var, sort) body in
          LetTerm
            (var, sort, def', elim_let_with_unknowns ~map unknowns body, info)
        else
          let (var, _), body, map =
            prepare_let_binding map (var, sort) body in
          elim_let_with_unknowns
            ~map:(Map.Poly.set map ~key:var ~data:def')
            unknowns body

  (* [elim_let ~map t]: with [share_elim_let] set and a let-pass scope open,
     a node with children met again under the same map (both physically the
     same) gets the result computed the first time, provided that computation
     drew no fresh name; otherwise [elim_let_node] *)
  let rec elim_let ?(map = Map.Poly.empty) t =
    match t with
    | Var _ -> elim_let_node ~map t
    | _ -> (
        match
          if Atomic.get share_elim_let then
            Stdlib.Domain.DLS.get let_pass_scope
          else None
        with
        | None -> elim_let_node ~map t
        | Some tb ->
            PhysMemo.memo tb.el_terms t map () (fun () -> elim_let_node ~map t))

  and elim_let_node ~map = function
    | Var (var, sort, _) as term -> (
        match Map.Poly.find map var with
        | Some t when same_let_sort sort (sort_of t) -> t
        | _ -> term)
    (* a node whose parts all come back physically unchanged is returned
       itself: it is equal to the node rebuilt from them, so the value and
       the draws are those of the rebuild, and a part with no [let] and no
       variable of [map] stays one block with the input *)
    | FunApp (T_bool.Formula phi, [], info) as t ->
        let phi' = Formula.elim_let ~map phi in
        if phys_equal phi' phi then t
        else FunApp (T_bool.Formula phi', [], info)
    | FunApp (T_array.ALambda (bind, result), [ body ], info) as t ->
        let bind', body', map = scope_let_defs map bind body in
        let body'' = elim_let ~map body' in
        if phys_equal (fst bind') (fst bind) && phys_equal (snd bind') (snd bind)
           && phys_equal body'' body
        then t
        else FunApp (T_array.ALambda (bind', result), [ body'' ], info)
    | FunApp (fsym, ts, info) as t ->
        let ts' = List.map ts ~f:(elim_let ~map) in
        if List.for_all2_exn ts' ts ~f:phys_equal then t
        else FunApp (fsym, ts', info)
    | LetTerm (var, sort, def, body, _) ->
        let def' = elim_let ~map def in
        let (var, _), body, map =
          prepare_let_binding map (var, sort) body in
        elim_let ~map:(Map.Poly.set map ~key:var ~data:def') body

  let rec instantiate_div0_mod0 = function
    | Var (var, sort, info) -> Var (var, sort, info)
    | FunApp (T_int.(Div _ | Rem _), [ t1; t2 ], _) when T_int.is_zero t2 ->
        mk_var (Ident.mk_dontcare (Term.str_of t1)) T_int.SInt
    | FunApp (sym, args, info) ->
        let sym =
          match sym with
          | T_bool.Formula phi ->
              T_bool.Formula (Formula.instantiate_div0_mod0 phi)
          | sym -> sym
        in
        FunApp (sym, List.map ~f:instantiate_div0_mod0 args, info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            sort,
            instantiate_div0_mod0 def,
            instantiate_div0_mod0 body,
            info )

  let rec extend_pred_params pvar extended_params = function
    | Var (tvar, sort, info) -> Var (tvar, sort, info)
    | FunApp (sym, args, info) ->
        let sym =
          match sym with
          | T_bool.Formula phi ->
              T_bool.Formula
                (Formula.extend_pred_params pvar extended_params phi)
          | sym -> sym
        in
        FunApp
          (sym, List.map ~f:(extend_pred_params pvar extended_params) args, info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          ( var,
            sort,
            extend_pred_params pvar extended_params def,
            extend_pred_params pvar extended_params body,
            info )

  let rec replace_div_mod map = function
    | Var (var, sort, info) -> Var (var, sort, info)
    | FunApp (T_int.Div m, [ t1; t2 ], _) ->
        let divvar, _ = Map.Poly.find_exn map (m, t1, t2) in
        Var (divvar, T_int.SInt, Dummy)
    | FunApp (T_int.Rem m, [ t1; t2 ], _) ->
        let _, modvar = Map.Poly.find_exn map (m, t1, t2) in
        Var (modvar, T_int.SInt, Dummy)
    | FunApp (sym, args, info) ->
        let sym =
          match sym with
          | T_bool.Formula phi ->
              T_bool.Formula (Formula.replace_div_mod map phi)
          | sym -> sym
        in
        FunApp (sym, List.map args ~f:(replace_div_mod map), info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          (var, sort, replace_div_mod map def, replace_div_mod map body, info)

  let rec complete_tsort map = function
    | Var _ as t -> t
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.complete_tsort map phi), [], info)
    | FunApp (op, ts, info) ->
        FunApp (op, List.map ts ~f:(complete_tsort map), info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          (var, sort, complete_tsort map def, complete_tsort map body, info)

  let rec complete_psort map = function
    | Var _ as t -> t
    | FunApp (T_bool.Formula phi, [], info) ->
        FunApp (T_bool.Formula (Formula.complete_psort map phi), [], info)
    | FunApp (op, ts, info) ->
        FunApp (op, List.map ts ~f:(complete_psort map), info)
    | LetTerm (var, sort, def, body, info) ->
        LetTerm
          (var, sort, complete_psort map def, complete_psort map body, info)

  let equal_sort a b =
    phys_equal a b
    ||
    try
      Sexp.equal (Datatype.structural_sort_key a)
        (Datatype.structural_sort_key b)
    with exn_ when not (Common.Timer.is_async exn_) -> false

  let safe_equal a b =
    phys_equal a b
    || try Stdlib.(a = b)
       with exn_ when not (Common.Timer.is_async exn_) -> false

  let rec equal t1 t2 =
    phys_equal t1 t2
    ||
    match (t1, t2) with
    | Var (x1, s1, i1), Var (x2, s2, i2) ->
        Ident.tvar_equal x1 x2 && equal_sort s1 s2 && safe_equal i1 i2
    | FunApp (f1, ts1, i1), FunApp (f2, ts2, i2) ->
        safe_equal f1 f2 && List.equal equal ts1 ts2 && safe_equal i1 i2
    | ( LetTerm (x1, s1, d1, b1, i1),
        LetTerm (x2, s2, d2, b2, i2) ) ->
        Ident.tvar_equal x1 x2 && equal_sort s1 s2
        && equal d1 d2 && equal b1 b2 && safe_equal i1 i2
    | _ -> false

  (** Unification and Pattern Matching *)

  let rec unify bvs t1 t2 =
    match (t1, t2) with
    | t1, t2 when equal t1 t2 -> Option.some @@ Map.Poly.empty
    | ( FunApp (T_bool.Formula (Formula.Atom (atm1, _)), [], _),
        FunApp (T_bool.Formula (Formula.Atom (atm2, _)), [], _) )
      when (Atom.is_true atm1 && Atom.is_true atm2)
           || (Atom.is_false atm1 && Atom.is_false atm2)
           (* ToDo: reachable? *) ->
        Option.some @@ Map.Poly.empty
    | Var (x, _, _), t when (not (Set.mem bvs x)) && not (Set.mem (tvs_of t) x)
      ->
        Option.some @@ Map.Poly.singleton x t
    | t, Var (x, _, _) when (not (Set.mem bvs x)) && not (Set.mem (tvs_of t) x)
      ->
        Option.some @@ Map.Poly.singleton x t
    | ( FunApp
          ( ((T_int.(Add | Sub) | T_real.(RAdd | RSub)) as fsym),
            [ Var (x, _, _); t3 ],
            _ ),
        t )
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some
        @@ Map.Poly.singleton x (Term.mk_fsym_app (negate_fsym fsym) [ t; t3 ])
    | ( t,
        FunApp
          ( ((T_int.(Add | Sub) | T_real.(RAdd | RSub)) as fsym),
            [ Var (x, _, _); t3 ],
            _ ) )
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some
        @@ Map.Poly.singleton x (Term.mk_fsym_app (negate_fsym fsym) [ t; t3 ])
    | FunApp (((T_int.Add | T_real.RAdd) as fsym), [ t3; Var (x, _, _) ], _), t
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some
        @@ Map.Poly.singleton x (Term.mk_fsym_app (negate_fsym fsym) [ t; t3 ])
    | t, FunApp (((T_int.Add | T_real.RAdd) as fsym), [ t3; Var (x, _, _) ], _)
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some
        @@ Map.Poly.singleton x (Term.mk_fsym_app (negate_fsym fsym) [ t; t3 ])
    | t, FunApp (((T_int.Sub | T_real.RSub) as fsym), [ t3; Var (x, _, _) ], _)
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some @@ Map.Poly.singleton x (Term.mk_fsym_app fsym [ t3; t ])
    | FunApp (((T_int.Sub | T_real.RSub) as fsym), [ t3; Var (x, _, _) ], _), t
      when (not (Set.mem bvs x))
           && (not (Set.mem (tvs_of t3) x))
           && not (Set.mem (tvs_of t) x) ->
        Option.some @@ Map.Poly.singleton x (Term.mk_fsym_app fsym [ t3; t ])
    | ( FunApp ((T_dt.DTCons (_, _, _) as fsym1), ts1, _),
        FunApp ((T_dt.DTCons (_, _, _) as fsym2), ts2, _) )
      when Stdlib.(fsym1 = fsym2) ->
        (* The arguments are unified IN SEQUENCE, each under what the earlier
           ones bound, and the answers composed, exactly as [Atom.unify] does
           for a predicate's arguments: the result is applied once and
           simultaneously by its callers, so it must be idempotent -- no
           variable it binds may occur in a term it binds to.  Unified
           independently and merged, [mk(x, box(x))] against [mk(1, T)] gave
           [x := 1, T := box(x)]; a resolution step then carried the free [x]
           into its derived example as a new parameter, and the example claimed
           a negative for every value where the clause refutes only [1].  The
           independent version was also incomplete: [mk(x, x)] against
           [mk(1, y)] failed on the duplicate binding of [x]. *)
        List.fold2_exn ts1 ts2 ~init:(Some Map.Poly.empty) ~f:(fun opt t1 t2 ->
            match opt with
            | None -> None
            | Some map -> (
                match unify bvs (subst map t1) (subst map t2) with
                | None -> None
                | Some theta -> (
                    try
                      Some
                        (Map.force_merge theta
                           (Map.Poly.map map ~f:(subst theta)))
                    with exn_ when not (Common.Timer.is_async exn_) -> None)))
    (* A negated linear term, [-(c - x)] and its siblings: the spelling a
       substitution into [-x] leaves when nothing simplifies it afterwards.
       Solved for [x] directly, never by recursing on [-t], so that the two
       orientations cannot call each other for ever.  Without these a premise
       argument written [-(1 - x)] matched no example although [-1 + x] did,
       and a positive example was never resolved forward through it. *)
    | FunApp (T_int.Neg, [ inner ], _), t | t, FunApp (T_int.Neg, [ inner ], _)
      when unify_negated_linear_policy () || Common.ActCensus.on () -> (
        (* with the switch off this arm is reached only under the act census,
           which reports a solution and returns [None], what the catch-all
           below returns *)
        let census_only = not (unify_negated_linear_policy ()) in
        (fun r ->
          if census_only then (
            if Option.is_some r then
              Common.ActCensus.note "condensation.unify_negated_linear";
            None)
          else r)
        @@
        let ok x others =
          (not (Set.mem bvs x))
          && List.for_all others ~f:(fun u -> not (Set.mem (tvs_of u) x))
        in
        let neg u = T_int.mk_neg u in
        match inner with
        | Var (x, _, _) when ok x [ t ] -> Some (Map.Poly.singleton x (neg t))
        (* -(x + c) = t, -(c + x) = t  ->  x = -t - c *)
        | FunApp (T_int.Add, [ Var (x, _, _); c ], _) when ok x [ c; t ] ->
            Some (Map.Poly.singleton x (T_int.mk_sub (neg t) c))
        | FunApp (T_int.Add, [ c; Var (x, _, _) ], _) when ok x [ c; t ] ->
            Some (Map.Poly.singleton x (T_int.mk_sub (neg t) c))
        (* -(x - c) = t  ->  x = c - t *)
        | FunApp (T_int.Sub, [ Var (x, _, _); c ], _) when ok x [ c; t ] ->
            Some (Map.Poly.singleton x (T_int.mk_sub c t))
        (* -(c - x) = t  ->  x = c + t *)
        | FunApp (T_int.Sub, [ c; Var (x, _, _) ], _) when ok x [ c; t ] ->
            Some (Map.Poly.singleton x (T_int.mk_add c t))
        | _ -> None)
    | _ -> None (* ToDo: remerdy incompleteness. support more general terms *)

  (* variables in t1 and t2 belong to different name spaces *)
  let pattern_match bvs t1 t2 =
    if (Set.is_empty @@ Term.tvs_of t1) && equal t1 t2 then
      Option.some @@ Map.Poly.empty
    else
      match (t1, t2) with
      | FunApp (T_int.Int n1, [], _), FunApp (T_int.Int n2, [], _)
        when Z.Compare.( = ) n1 n2 ->
          (* ToDo: reachable? *)
          Option.some @@ Map.Poly.empty
      | FunApp (T_real.Real r1, [], _), FunApp (T_real.Real r2, [], _)
        when Q.( = ) r1 r2 ->
          (* ToDo: reachable? *)
          Option.some @@ Map.Poly.empty
      | ( FunApp (T_bv.BVNum (size1, n1), [], _),
          FunApp (T_bv.BVNum (size2, n2), [], _) )
        when T_bv.eq_size size1 size2 && Z.Compare.(n1 = n2) ->
          (* ToDo: reachable? *)
          Option.some @@ Map.Poly.empty
      | ( FunApp (T_bool.Formula (Formula.Atom (atm1, _)), [], _),
          FunApp (T_bool.Formula (Formula.Atom (atm2, _)), [], _) )
        when Atom.(
               (is_true atm1 && is_true atm2) || (is_false atm1 && is_false atm2))
             (* ToDo: reachable? *) ->
          Option.some @@ Map.Poly.empty
      | Var (x, _, _), _ when not @@ Set.mem bvs x ->
          Option.some @@ Map.Poly.singleton x t2
      | FunApp ((T_int.(Add | Sub) as fsym), [ Var (x, _, _); t3 ], _), t
        when (not (Set.mem bvs x)) && (Set.is_empty @@ Term.tvs_of t3) ->
          Option.some
          @@ Map.Poly.singleton x
               (Term.mk_fsym_app (negate_fsym fsym) [ t; t3 ])
      | FunApp (T_int.Add, [ t3; Var (x, _, _) ], _), t
        when (not (Set.mem bvs x)) && (Set.is_empty @@ Term.tvs_of t3) ->
          Option.some
          @@ Map.Poly.singleton x (Term.mk_fsym_app T_int.Sub [ t; t3 ])
      | FunApp (T_int.Sub, [ t3; Var (x, _, _) ], _), t
        when (not (Set.mem bvs x)) && (Set.is_empty @@ Term.tvs_of t3) ->
          Option.some
          @@ Map.Poly.singleton x (Term.mk_fsym_app T_int.Sub [ t3; t ])
      | _ -> None
  (* ToDo: remerdy incompleteness. support more general terms *)
  (* especially, non-linear pattern is not supported *)
end

and Predicate :
  (Type.PredicateType
    with type formula := Formula.t
     and type formula_def := Formula.t Formula.def
     and type term := Term.t) = struct
  type fixpoint = Mu | Nu | MuOrNu

  type t =
    | Var of pred_bind
    | Psym of pred_sym
    | Fixpoint of Formula.t Formula.def

  (** Construction *)

  let mk_var pvar sort = Var (pvar, sort)
  let mk_psym psym = Psym psym
  let mk_fix kind name args body = Fixpoint { kind; name; args; body }

  (** Destruction *)

  let let_var = function Var (pvar, sort) -> (pvar, sort) | _ -> assert false
  let let_psym = function Psym psym -> psym | _ -> assert false
  let let_fix = function Fixpoint def -> def | _ -> assert false

  (** Fixpoint Operators *)

  let str_of_fop = function Mu -> "mu" | Nu -> "nu" | MuOrNu -> "mu_or_nu"
  let flip_fop = function Mu -> Nu | Nu -> Mu | MuOrNu -> MuOrNu

  (** Predicate Symbols *)

  let is_infix_psym = function
    | T_bool.(Eq | Neq)
    | T_int.(Leq | Geq | Lt | Gt | PDiv | NotPDiv)
    | T_real.(RLeq | RGeq | RLt | RGt)
    | T_bv.(BVLeq _ | BVGeq _ | BVLt _ | BVGt _)
    | T_num.(NLeq _ | NGeq _ | NLt _ | NGt _) ->
        true
    | _ -> false

  let str_of_psym ?(c_style = false) = function
    | T_bool.Eq -> if c_style then "==" else "="
    | T_bool.Neq -> "!="
    | T_int.Leq -> "<="
    | T_int.Geq -> ">="
    | T_int.Lt -> "<"
    | T_int.Gt -> ">"
    | T_int.PDiv -> "|"
    | T_int.NotPDiv -> "!|"
    | T_real.RLeq -> "<=."
    | T_real.RGeq -> ">=."
    | T_real.RLt -> "<."
    | T_real.RGt -> ">."
    | T_bv.BVLeq (size, signed) ->
        sprintf "%sle%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_bv.BVGeq (size, signed) ->
        sprintf "%sge%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_bv.BVLt (size, signed) ->
        sprintf "%slt%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_bv.BVGt (size, signed) ->
        sprintf "%sgt%s" (T_bv.str_of_signed signed) (T_bv.str_of_size size)
    | T_num.NLeq svar -> sprintf "<=_%s" (Ident.name_of_svar svar) (* "'<=" *)
    | T_num.NGeq svar -> sprintf ">=_%s" (Ident.name_of_svar svar) (* "'>=" *)
    | T_num.NLt svar -> sprintf "<_%s" (Ident.name_of_svar svar) (* "'<" *)
    | T_num.NGt svar -> sprintf ">_%s" (Ident.name_of_svar svar) (* "'>" *)
    | T_trace.IsPrefix _fin -> "is_prefix"
    | T_trace.NotIsPrefix _fin -> "not is_prefix"
    | T_trace.TrInRegExp (_fin, regexp) ->
        sprintf "in [%s]" @@ Grammar.RegWordExp.str_of Fn.id regexp
    | T_trace.NotTrInRegExp (_fin, regexp) ->
        sprintf "not in [%s]" @@ Grammar.RegWordExp.str_of Fn.id regexp
    | T_regex.StrInRegExp -> sprintf "str_in_regex"
    | T_regex.NotStrInRegExp -> sprintf "not str_in_regex"
    | T_tuple.IsTuple sorts ->
        sprintf "is_tuple(%s)"
        @@ String.concat_map_list ~sep:" * " sorts ~f:Term.str_of_sort
    | T_tuple.NotIsTuple sorts ->
        sprintf "is_not_tuple(%s)"
        @@ String.concat_map_list ~sep:" * " sorts ~f:Term.str_of_sort
    | T_dt.IsCons (name, _) -> sprintf "is_%s" name
    | T_dt.NotIsCons (name, _) -> sprintf "is_not_%s" name
    | T_irb.IsInt -> "is_int"
    | T_fp.(FPCmp _ | FPClass _) as psym -> T_fp.str_of_psym psym
    | _ -> failwith "unknown pred symbol"

  let subst_sorts_psym map = function
    | T_num.(NGt svar | NLt svar | NGeq svar | NLeq svar) as psym ->
        T_num.psym_of_num_psym psym
        @@ Term.subst_sorts_sort map @@ Sort.SVar svar
    | T_tuple.IsTuple sorts ->
        T_tuple.IsTuple (List.map ~f:(Term.subst_sorts_sort map) sorts)
    | T_tuple.NotIsTuple sorts ->
        T_tuple.NotIsTuple (List.map ~f:(Term.subst_sorts_sort map) sorts)
    | T_dt.IsCons (name, dt) -> T_dt.IsCons (name, Datatype.subst_sorts map dt)
    | T_dt.NotIsCons (name, dt) ->
        T_dt.NotIsCons (name, Datatype.subst_sorts map dt)
    | psym -> psym (* ToDo *)

  let subst_conts_psym map = function
    | T_num.(NGt svar | NLt svar | NGeq svar | NLeq svar) as psym ->
        T_num.psym_of_num_psym psym
        @@ Term.subst_conts_sort map @@ Sort.SVar svar
    | T_tuple.IsTuple sorts ->
        T_tuple.IsTuple (List.map ~f:(Term.subst_conts_sort map) sorts)
    | T_tuple.NotIsTuple sorts ->
        T_tuple.NotIsTuple (List.map ~f:(Term.subst_conts_sort map) sorts)
    | T_dt.IsCons (name, dt) -> T_dt.IsCons (name, Datatype.subst_conts map dt)
    | T_dt.NotIsCons (name, dt) ->
        T_dt.NotIsCons (name, Datatype.subst_conts map dt)
    | psym -> psym (* ToDo *)

  let subst_opsigs_psym map = function
    | T_num.(NGt svar | NLt svar | NGeq svar | NLeq svar) as psym ->
        T_num.psym_of_num_psym psym
        @@ Term.subst_opsigs_sort map @@ Sort.SVar svar
    | T_tuple.IsTuple sorts ->
        T_tuple.IsTuple (List.map ~f:(Term.subst_opsigs_sort map) sorts)
    | T_tuple.NotIsTuple sorts ->
        T_tuple.NotIsTuple (List.map ~f:(Term.subst_opsigs_sort map) sorts)
    | T_dt.IsCons (name, dt) -> T_dt.IsCons (name, Datatype.subst_opsigs map dt)
    | T_dt.NotIsCons (name, dt) ->
        T_dt.NotIsCons (name, Datatype.subst_opsigs map dt)
    | psym -> psym (* ToDo *)

  let is_flippable_psym = function
    | T_bool.(Eq | Neq)
    | T_int.(Leq | Geq | Lt | Gt)
    | T_real.(RLeq | RGeq | RLt | RGt)
    | T_bv.(BVLeq (_, _) | BVGeq (_, _) | BVLt (_, _) | BVGt (_, _))
    | T_num.(NLeq _ | NGeq _ | NLt _ | NGt _)
    | T_fp.FPCmp _ ->
        true
    | _ -> false

  let is_included_psym psym1 psym2 =
    match (psym1, psym2) with
    | T_bool.Eq, T_bool.Eq
    | T_bool.Eq, T_int.Leq
    | T_bool.Eq, T_int.Geq
    | T_bool.Eq, T_real.RLeq
    | T_bool.Eq, T_real.RGeq
    | T_bool.Eq, T_bv.BVLeq (_, _)
    | T_bool.Eq, T_bv.BVGeq (_, _)
    | T_bool.Eq, T_num.NLeq _
    | T_bool.Eq, T_num.NGeq _
    | T_bool.Neq, T_bool.Neq
    | T_int.Lt, T_bool.Neq
    | T_int.Gt, T_bool.Neq
    | T_real.RLt, T_bool.Neq
    | T_real.RGt, T_bool.Neq
    | T_int.Leq, T_int.Leq
    | T_int.Geq, T_int.Geq
    | T_int.Lt, T_int.Lt
    | T_int.Lt, T_int.Leq
    | T_int.Gt, T_int.Gt
    | T_int.Gt, T_int.Geq
    | T_real.RLeq, T_real.RLeq
    | T_real.RGeq, T_real.RGeq
    | T_real.RLt, T_real.RLt
    | T_real.RLt, T_real.RLeq
    | T_real.RGt, T_real.RGt
    | T_real.RGt, T_real.RGeq ->
        true
    | T_bv.BVLeq (size1, signed1), T_bv.BVLeq (size2, signed2)
    | T_bv.BVGeq (size1, signed1), T_bv.BVGeq (size2, signed2)
    | T_bv.BVLt (size1, signed1), T_bv.BVLt (size2, signed2)
    | T_bv.BVLt (size1, signed1), T_bv.BVLeq (size2, signed2)
    | T_bv.BVGt (size1, signed1), T_bv.BVGt (size2, signed2)
    | T_bv.BVGt (size1, signed1), T_bv.BVGeq (size2, signed2) ->
        Stdlib.(size1 = size2 && signed1 = signed2)
    | T_num.NLeq sort1, T_num.NLeq sort2
    | T_num.NGeq sort1, T_num.NGeq sort2
    | T_num.NLt sort1, T_num.NLt sort2
    | T_num.NLt sort1, T_num.NLeq sort2
    | T_num.NGt sort1, T_num.NGt sort2
    | T_num.NGt sort1, T_num.NGeq sort2 ->
        Stdlib.(sort1 = sort2)
    | _ -> false

  let flip_psym = function
    | T_bool.Eq -> T_bool.Eq
    | T_bool.Neq -> T_bool.Neq
    | T_int.Leq -> T_int.Geq
    | T_int.Geq -> T_int.Leq
    | T_int.Lt -> T_int.Gt
    | T_int.Gt -> T_int.Lt
    | T_real.RLeq -> T_real.RGeq
    | T_real.RGeq -> T_real.RLeq
    | T_real.RLt -> T_real.RGt
    | T_real.RGt -> T_real.RLt
    | T_bv.BVLeq (size, signed) -> T_bv.BVGeq (size, signed)
    | T_bv.BVGeq (size, signed) -> T_bv.BVLeq (size, signed)
    | T_bv.BVLt (size, signed) -> T_bv.BVGt (size, signed)
    | T_bv.BVGt (size, signed) -> T_bv.BVLt (size, signed)
    | T_num.NLeq sort -> T_num.NGeq sort
    | T_num.NGeq sort -> T_num.NLeq sort
    | T_num.NLt sort -> T_num.NGt sort
    | T_num.NGt sort -> T_num.NLt sort
    (* [x <= y] and [y >= x] agree at NaN too (both false) *)
    | T_fp.FPCmp (c, f) ->
        T_fp.FPCmp
          ( (match c with
            | IeeeFloat.Leq -> IeeeFloat.Geq
            | IeeeFloat.Geq -> IeeeFloat.Leq
            | IeeeFloat.Lt -> IeeeFloat.Gt
            | IeeeFloat.Gt -> IeeeFloat.Lt
            | IeeeFloat.Eq -> IeeeFloat.Eq),
            f )
    | psym -> failwith ("[flip_psym] not supported: " ^ str_of_psym psym)

  let is_negatable_psym = function
    | T_bool.(Eq | Neq)
    | T_int.(Leq | Geq | Lt | Gt | PDiv | NotPDiv)
    | T_real.(RLeq | RGeq | RLt | RGt)
    | T_bv.(BVLeq (_, _) | BVGeq (_, _) | BVLt (_, _) | BVGt (_, _))
    | T_num.(NLeq _ | NGeq _ | NLt _ | NGt _)
    | T_trace.(
        IsPrefix _ | NotIsPrefix _ | TrInRegExp (_, _) | NotTrInRegExp (_, _))
    | T_regex.(StrInRegExp | NotStrInRegExp)
    | T_tuple.(IsTuple _ | NotIsTuple _)
    | T_dt.(IsCons (_, _) | NotIsCons (_, _)) ->
        true
    | _ -> false

  let negate_psym = function
    | T_bool.Eq -> T_bool.Neq
    | T_bool.Neq -> T_bool.Eq
    | T_int.Leq -> T_int.Gt
    | T_int.Geq -> T_int.Lt
    | T_int.Lt -> T_int.Geq
    | T_int.Gt -> T_int.Leq
    | T_int.PDiv -> T_int.NotPDiv
    | T_int.NotPDiv -> T_int.PDiv
    | T_real.RLeq -> T_real.RGt
    | T_real.RGeq -> T_real.RLt
    | T_real.RLt -> T_real.RGeq
    | T_real.RGt -> T_real.RLeq
    | T_bv.BVLeq (size, signed) -> T_bv.BVGt (size, signed)
    | T_bv.BVGeq (size, signed) -> T_bv.BVLt (size, signed)
    | T_bv.BVLt (size, signed) -> T_bv.BVGeq (size, signed)
    | T_bv.BVGt (size, signed) -> T_bv.BVLeq (size, signed)
    | T_irb.IsInt -> failwith "[negate_psym] not supported"
    | T_num.NLeq sort -> T_num.NGt sort
    | T_num.NGeq sort -> T_num.NLt sort
    | T_num.NLt sort -> T_num.NGeq sort
    | T_num.NGt sort -> T_num.NLeq sort
    | T_trace.IsPrefix fin -> T_trace.NotIsPrefix fin
    | T_trace.NotIsPrefix fin -> T_trace.IsPrefix fin
    | T_trace.TrInRegExp (fin, regexp) -> T_trace.NotTrInRegExp (fin, regexp)
    | T_trace.NotTrInRegExp (fin, regexp) -> T_trace.TrInRegExp (fin, regexp)
    | T_regex.StrInRegExp -> T_regex.NotStrInRegExp
    | T_regex.NotStrInRegExp -> T_regex.StrInRegExp
    | T_tuple.IsTuple sorts -> T_tuple.NotIsTuple sorts
    | T_tuple.NotIsTuple sorts -> T_tuple.IsTuple sorts
    | T_dt.IsCons (name, dt) -> T_dt.NotIsCons (name, dt)
    | T_dt.NotIsCons (name, dt) -> T_dt.IsCons (name, dt)
    | psym -> failwith ("[negate_psym] not supported: " ^ str_of_psym psym)

  (** Printing *)

  let str_of ?(c_style = false) = function
    | Var (Ident.Pvar pvar, _sorts) -> pvar
    (* sprintf "(%s : [%s])" pvar
       (String.concat_map_list ~sep:";" ~f:Term.str_of_sort sorts) *)
    | Psym psym -> str_of_psym ~c_style psym
    | Fixpoint def ->
        sprintf "(%s%s%s. %s)" (str_of_fop def.kind)
          (Ident.name_of_pvar def.name)
          (String.paren @@ str_of_sort_env_list Term.str_of_sort def.args)
          (Formula.str_of ~priority:Priority.lowest ~c_style def.body)

  (** Observation *)

  let is_var = function Var _ -> true | _ -> false
  let is_psym = function Psym _ -> true | _ -> false
  let is_fix = function Fixpoint _ -> true | _ -> false

  let tvs_of = function
    | Var _ -> Set.Poly.empty
    | Psym _ -> Set.Poly.empty
    | Fixpoint def ->
        (* The self predicate binds predicate applications, not a same-spelled
           independent scalar or function variable. *)
        Set.diff (Formula.tvs_of def.body)
          (Set.Poly.of_list @@ List.map ~f:fst def.args)

  let pvs_of pred =
    Set.Poly.map ~f:fst
      (Formula.predicate_signatures_of_term
         (Term.mk_fsym_app
            (T_bool.Formula (Formula.mk_atom (Atom.mk_app pred []))) []))

  let fvs_of atm =
    Set.union (tvs_of atm)
      (Set.Poly.map ~f:Ident.pvar_to_tvar (*ToDo*) @@ pvs_of atm)

  let svs_of = function
    | Var (_, sorts) ->
        Set.Poly.of_list
        @@ List.filter_map sorts ~f:(function
          | Sort.SVar svar -> Some svar
          | _ -> None)
    | Psym _ -> Set.Poly.empty
    | Fixpoint def ->
        Set.union (Formula.svs_of def.body)
          (Set.Poly.of_list
          @@ List.filter_map ~f:(function
            | Sort.SVar svar -> Some svar
            | _ -> None)
          @@ List.map ~f:snd def.args)

  let term_sort_env_of ?keep ?(bvs = Set.Poly.empty) = function
    | Var _ | Psym _ -> Set.Poly.empty
    | Fixpoint def ->
        Set.diff
          (Formula.term_sort_env_of ?keep ~bvs def.body)
          (Set.Poly.of_list def.args)

  let pred_sort_env_of ?(bpvs = Set.Poly.empty) = function
    | Var (pvar, sorts) ->
        if Set.mem bpvs pvar then Set.Poly.empty
        else Set.Poly.singleton (pvar, sorts)
    | Psym _ -> Set.Poly.empty
    | Fixpoint def ->
        Formula.pred_sort_env_of ~bpvs:(Set.add bpvs def.name) def.body

  let sort_env_of ?(bpvs = Set.Poly.empty) pred =
    Set.union (term_sort_env_of pred)
      (Term.pred_to_sort_env @@ pred_sort_env_of ~bpvs pred)

  let terms_of = function
    | Var _ -> Set.Poly.empty
    | Psym _ -> Set.Poly.empty
    | Fixpoint def -> Formula.terms_of def.body

  let fvar_apps_of = function
    | Var (_, _) -> Set.Poly.empty
    | Psym _ -> Set.Poly.empty
    | Fixpoint def -> Formula.fvar_apps_of def.body

  let nesting_level = function
    | Fixpoint def -> 1 + Formula.nesting_level def.body
    | _ -> 0

  let number_of_quantifiers = function
    | Fixpoint def -> Formula.number_of_quantifiers def.body
    | _ -> 0

  let funsyms_of = function
    | Var _ -> Set.Poly.empty
    | Psym _ -> Set.Poly.empty
    | Fixpoint def -> Formula.funsyms_of def.body

  let predsyms_of = function
    | Var _ -> Set.Poly.empty
    | Psym psym -> Set.Poly.singleton psym
    | Fixpoint def -> Formula.predsyms_of def.body

  (** Substitution *)

  let rename map = function
    | Var (pvar, sort) -> (
        match Map.Poly.find map (Ident.pvar_to_tvar pvar (*ToDo*)) with
        | None -> Var (pvar, sort)
        | Some tvar -> Var (Ident.tvar_to_pvar tvar, sort))
    | Psym sym -> Psym sym
    | Fixpoint def ->
        let map' = Map.remove_keys map (List.map ~f:fst def.args) in
        Fixpoint { def with body = Formula.rename map' def.body }

  let rename_pvars map = function
    | Var (pvar, sorts) -> (
        match Map.Poly.find map pvar with
        | None -> Var (pvar, sorts)
        | Some pvar' -> Var (pvar', sorts))
    | Psym sym -> Psym sym
    | Fixpoint def ->
        let map' = Map.Poly.remove map def.name in
        Fixpoint { def with body = Formula.rename_pvars_in_scope map' def.args def.body }

  let rename_sorted_pvars map = function
    | Var (pvar, sorts) -> (
        match Map.Poly.find map (Ident.name_of_pvar pvar, sorts) with
        | None -> Var (pvar, sorts)
        | Some pvar' -> Var (pvar', sorts))
    | Psym sym -> Psym sym
    | Fixpoint def ->
        let map' =
          Map.Poly.remove map
            (Ident.name_of_pvar def.name, List.map def.args ~f:snd)
        in
        Fixpoint { def with body = Formula.rename_sorted_pvars_in_scope map' def.args def.body }

  let subst_negs pvars = function
    | Var (pvar, sort) ->
        if Set.mem pvars pvar then
          assert false (* it must be handled with Formula.subst_negs *)
        else Var (pvar, sort)
    | Psym psym -> Psym psym
    | Fixpoint def ->
        let pvars = Set.remove pvars def.name in
        let blocked = Term.complement_bound_nullaries Set.Poly.empty def.args in
        Fixpoint { def with body = Formula.subst_negs_scoped pvars blocked def.body }

  let subst_neg pvar pred = subst_negs (Set.Poly.singleton pvar) pred

  let subst_sorts map = function
    | Var (pvar, sorts) ->
        Var (pvar, List.map ~f:(Term.subst_sorts_sort map) sorts)
    | Psym psym -> Psym (subst_sorts_psym map psym)
    | Fixpoint def ->
        Fixpoint
          {
            def with
            args = Formula.subst_sorts_bounds map def.args;
            body = Formula.subst_sorts map def.body;
          }

  let subst_conts map = function
    | Var (pvar, sorts) ->
        Var (pvar, List.map ~f:(Term.subst_conts_sort map) sorts)
    | Psym psym -> Psym (subst_conts_psym map psym)
    | Fixpoint def ->
        Fixpoint
          {
            def with
            args = Formula.subst_conts_bounds map def.args;
            body = Formula.subst_conts map def.body;
          }

  let subst_opsigs map = function
    | Var (pvar, sorts) ->
        Var (pvar, List.map ~f:(Term.subst_opsigs_sort map) sorts)
    | Psym psym -> Psym (subst_opsigs_psym map psym)
    | Fixpoint def ->
        Fixpoint
          {
            def with
            args = Formula.subst_opsigs_bounds map def.args;
            body = Formula.subst_opsigs map def.body;
          }

  let aconv_tvar ?(prefix = None) = function
    | Var (pvar, sorts) -> Var (pvar, sorts)
    | Psym sym -> Psym sym
    | Fixpoint def ->
        (* Alpha-renaming uses an explicit map for each binding namespace;
           the fresh argument names avoid every name the body spells. *)
        let taken = Formula.names_spelled_in def.body in
        let args, _ =
          refresh_sort_env_list ~prefix ~taken:(Set.mem taken) def.args
        in
        let raw, bools, calls =
          List.fold2_exn def.args args
            ~init:(Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
            ~f:(fun (raw, bools, calls) (x, sort) (y, _) ->
              (Map.Poly.set raw ~key:x ~data:y,
               (if Term.is_bool_sort sort then Map.Poly.set bools ~key:x ~data:y else bools),
               if Sort.is_arrow sort then Map.Poly.set calls ~key:(x, sort) ~data:y else calls))
        in
        Fixpoint
          {
            def with
            args;
            body = T_bool.let_formula (Formula.alpha_rename_term_vars raw bools calls
              (Term.mk_fsym_app (T_bool.Formula (Formula.aconv_tvar ~prefix def.body)) []));
          }

  let aconv_tvar_norm next = function
    | Var (pvar, sorts) -> Var (pvar, sorts)
    | Psym sym -> Psym sym
    | Fixpoint def ->
        let args, _ = refresh_sort_env_list_norm next def.args in
        let raw, bools, calls =
          List.fold2_exn def.args args
            ~init:(Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
            ~f:(fun (raw, bools, calls) (x, sort) (y, _) ->
              (Map.Poly.set raw ~key:x ~data:y,
               (if Term.is_bool_sort sort then Map.Poly.set bools ~key:x ~data:y else bools),
               if Sort.is_arrow sort then Map.Poly.set calls ~key:(x, sort) ~data:y else calls))
        in
        Fixpoint
          {
            def with
            args;
            body = T_bool.let_formula (Formula.alpha_rename_term_vars raw bools calls
              (Term.mk_fsym_app (T_bool.Formula (Formula.aconv_tvar_norm next def.body)) []));
          }

  let aconv_pvar = function
    | Var (pvar, sorts) -> Var (pvar, sorts)
    | Psym sym -> Psym sym
    | Fixpoint def ->
        let name = Ident.mk_fresh_pvar () in
        Fixpoint
          {
            def with
            name;
            body =
              Formula.aconv_pvar
              @@ Formula.rename_pvars
                   (Map.Poly.singleton def.name name)
                   def.body;
          }

  (** Transformation *)

  (* [negate pred] is a predicate denoting the complement of [pred], or [None]
     where there is none to give.  Assumes [negate_formula phi] is equivalent
     to [not phi].  A fixpoint is dualised by the De Morgan law for fixpoints,
     [not (mu P. F(P)) = nu P. not F(not P)]: besides flipping the kind and
     negating the body, every recursive occurrence of [P] in the body is
     complemented.  Negating the body alone gives [nu P. not F(P)], whose
     operator is antitone; on [mu P. \x. P(x)], empty, so its complement is
     everything, that gives [nu P. \x. not P(x)], which is empty again. *)
  let negate ?(negate_formula = Formula.mk_neg ~info:Dummy) = function
    | Var _ -> None
    | Fixpoint def ->
        Option.return
        @@ Fixpoint
             {
               def with
               kind = flip_fop def.kind;
               body = Formula.subst_neg def.name (negate_formula def.body);
             }
    | Psym psym -> (
        try Option.return (Psym (negate_psym psym)) with exn_ when not (Common.Timer.is_async exn_) -> None)

  let complete_psort map = function
    | Var (pvar, _) -> (
        match Map.Poly.find map pvar with
        | Some sorts -> Var (pvar, sorts)
        | None -> failwith @@ "not found " ^ Ident.name_of_pvar pvar)
    | pred -> pred

  let extend_pred_params x extended_params = function
    | Fixpoint def ->
        Fixpoint
          {
            def with
            body = Formula.extend_pred_params x extended_params def.body;
          }
    | x -> x

  let move_to_front = function
    | Var (pvar, sorts) -> Var (pvar, sorts)
    | Psym sym -> Psym sym
    | Fixpoint def ->
        Fixpoint { def with body = Formula.move_quantifiers_to_front def.body }

  let equal_sort a b =
    phys_equal a b
    ||
    try
      Sexp.equal (Datatype.structural_sort_key a)
        (Datatype.structural_sort_key b)
    with exn_ when not (Common.Timer.is_async exn_) -> false

  let equal_sorts = List.equal equal_sort

  let equal_psym a b =
    phys_equal a b
    ||
    match (a, b) with
    | T_tuple.IsTuple xs, T_tuple.IsTuple ys
    | T_tuple.NotIsTuple xs, T_tuple.NotIsTuple ys ->
        equal_sorts xs ys
    | T_dt.IsCons (name, dt), T_dt.IsCons (name', dt')
    | T_dt.NotIsCons (name, dt), T_dt.NotIsCons (name', dt') ->
        String.equal name name'
        &&
        (try String.equal (Datatype.instance_key dt) (Datatype.instance_key dt')
         with exn_ when not (Common.Timer.is_async exn_) -> false)
    | T_tuple.(IsTuple _ | NotIsTuple _), _
    | _, T_tuple.(IsTuple _ | NotIsTuple _)
    | T_dt.(IsCons _ | NotIsCons _), _
    | _, T_dt.(IsCons _ | NotIsCons _) ->
        false
    | _ -> (
        try Stdlib.(a = b)
        with exn_ when not (Common.Timer.is_async exn_) -> false)

  let equal a b =
    phys_equal a b
    ||
    match (a, b) with
    | Var (p, ss), Var (q, tt) ->
        Ident.pvar_equal p q && equal_sorts ss tt
    | Psym p, Psym q -> equal_psym p q
    | Fixpoint _, Fixpoint _ -> false
    | _ -> false
end

and Atom :
  (Type.AtomType
    with type predicate := Predicate.t
     and type term := Term.t
     and type formula := Formula.t
     and type termSubst := TermSubst.t
     and type predSubst := PredSubst.t
     and type funcSubst := FuncSubst.t) = struct
  type t =
    | True of info
    | False of info
    | App of Predicate.t * Term.t list * info

  (** Construction *)

  let mk_true ?(info = Dummy) () = True info
  let mk_false ?(info = Dummy) () = False info
  let mk_bool b = if b then mk_true () else mk_false ()
  let mk_app ?(info = Dummy) pred args = App (pred, args, info)
  let mk_psym_app ?(info = Dummy) psym = mk_app ~info (Predicate.mk_psym psym)

  let mk_pvar_app ?(info = Dummy) pvar sorts =
    mk_app ~info (Predicate.mk_var pvar sorts)

  let pvar_app_of_senv ?(info = Dummy) pvar senv =
    mk_pvar_app ~info pvar (List.map ~f:snd senv) (Term.of_sort_env senv)

  let of_bool_var b =
    T_bool.mk_eq (Term.mk_var b T_bool.SBool) (T_bool.mk_true ())

  let of_bool_term = function
    | Term.Var (b, T_bool.SBool, _) -> of_bool_var b
    | t ->
        (*ToDo: check that [t] is a boolean term*)
        T_bool.mk_eq t (T_bool.mk_true ())

  let of_neg_bool_var b =
    T_bool.mk_eq (Term.mk_var b T_bool.SBool) (T_bool.mk_false ())

  let of_neg_bool_term = function
    | Term.Var (b, T_bool.SBool, _) -> of_neg_bool_var b
    | t ->
        (*ToDo: check that [t] is a boolean term*)
        T_bool.mk_eq t (T_bool.mk_false ())

  let insert_let_pvar_app var sort def info atom =
    let x, sorts, ts, _ = Atom.let_pvar_app atom in
    Atom.mk_pvar_app ~info x sorts
    @@ List.map ts ~f:(Term.insert_let_term var sort def info)

  (** Destruction *)

  let let_app = function
    | App (pred, args, info) -> (pred, args, info)
    | _ -> assert false

  let let_psym_app = function
    | App (Predicate.Psym sym, args, info) -> (sym, args, info)
    | _ -> assert false

  let let_pvar_app = function
    | App (Predicate.Var (pvar, sorts), args, info) -> (pvar, sorts, args, info)
    | _ -> assert false

  let info_of_true = function True info -> info | _ -> assert false
  let info_of_false = function False info -> info | _ -> assert false

  let info_of = function
    | True info -> info
    | False info -> info
    | App (_, _, info) -> info

  let pvar_of = function
    | App (Predicate.Var (pvar, _), _, _) -> pvar
    | _ -> assert false

  (** Morphism *)

  let map_term ~f = function
    | (True _ | False _) as atom -> atom
    | App (pred, args, info) ->
        App (pred, List.map args ~f:(Term.map_term true ~f), info)

  (* the scope-aware companion: see the comment on [Term.map_term_no_binders] *)
  let map_term_no_binders ~f = function
    | (True _ | False _) as atom -> atom
    | App (pred, args, info) ->
        App (pred, List.map args ~f:(Term.map_term_no_binders ~f), info)

  let iter_term ~f t =
    let _ =
      map_term t ~f:(fun t ->
          f t;
          t)
    in
    ()

  (** Printing *)

  let str_of ?(priority = Priority.lowest) ?(c_style = false) = function
    | True _ -> "true"
    | False _ -> "false"
    | App (Predicate.Psym psym, [ t1; t2 ], _) when Predicate.is_infix_psym psym
      ->
        Priority.add_paren priority Priority.eq_neq_lt_leq_gt_geq
        @@ sprintf "%s %s %s"
             (Term.str_of
                ~priority:(Priority.eq_neq_lt_leq_gt_geq + 1)
                ~c_style t1)
             (Predicate.str_of_psym ~c_style psym)
             (Term.str_of
                ~priority:(Priority.eq_neq_lt_leq_gt_geq + 1)
                ~c_style t2)
    | App (pred, args, _) ->
        if List.length args = 0 then Predicate.str_of ~c_style pred
        else
          Priority.add_paren priority Priority.fun_app
          @@ sprintf "%s %s"
               (Predicate.str_of ~c_style pred)
               (String.concat_map_list ~sep:" " args ~f:(fun t ->
                    let str =
                      Term.str_of ~priority:(Priority.fun_app + 1) ~c_style t
                    in
                    if true then str
                    else
                      String.paren @@ str ^ " : "
                      ^ Term.str_of_sort (Term.sort_of t)))

  (** Observation *)

  let is_true = function True _ -> true | _ -> false
  let is_false = function False _ -> true | _ -> false
  let is_app = function App (_, _, _) -> true | _ -> false
  let is_psym_app = function App (Predicate.Psym _, _, _) -> true | _ -> false
  let is_pvar_app = function App (Predicate.Var _, _, _) -> true | _ -> false

  let is_pvar_app_of pvar = function
    | App (Predicate.Var (pvar', _), _, _) -> Stdlib.(pvar = pvar')
    | _ -> false

  let is_let_free = function
    | App (_, args, _) -> List.for_all args ~f:Term.is_let_free
    | _ -> true

  let is_quantifier_free = function
    | App (_, args, _) -> List.for_all args ~f:Term.is_quantifier_free
    | _ -> true

  let is_fun_quantifier_free = function
    | App (_, args, _) -> List.for_all args ~f:Term.is_fun_quantifier_free
    | _ -> true

  let tvs_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, args, _) ->
        Set.Poly.union_list
          (Predicate.tvs_of pred :: List.map args ~f:Term.tvs_of)

  let pvs_of atm =
    Set.Poly.map ~f:fst
      (Formula.predicate_signatures_of_term
         (Term.mk_fsym_app (T_bool.Formula (Formula.mk_atom atm)) []))

  let fvs_of atm =
    Set.union (tvs_of atm)
    @@ Set.Poly.map ~f:Ident.pvar_to_tvar
    (*ToDo*) @@ pvs_of atm

  let svs_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, args, _) ->
        Set.Poly.union_list
          (Predicate.svs_of pred :: List.map args ~f:Term.svs_of)

  let term_sort_env_of ?keep ?(bvs = Set.Poly.empty) = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, args, _) ->
        Set.Poly.union_list
        @@ Predicate.term_sort_env_of ?keep ~bvs pred
           :: List.map args ~f:(Term.term_sort_env_of ?keep ~bvs)

  let pred_sort_env_of ?(bpvs = Set.Poly.empty) = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, args, _) ->
        Set.Poly.union_list
        @@ Predicate.pred_sort_env_of ~bpvs pred
           :: List.map args ~f:(Term.pred_sort_env_of ~bpvs)

  let sort_env_of ?(bpvs = Set.Poly.empty) atm =
    Set.union (term_sort_env_of atm)
    @@ Term.pred_to_sort_env @@ pred_sort_env_of ~bpvs atm

  let occur pv atom = Set.mem (pvs_of atom) pv

  let funsyms_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, terms, _) ->
        Set.Poly.union_list
          (Predicate.funsyms_of pred :: List.map ~f:Term.funsyms_of terms)

  let predsyms_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, terms, _) ->
        Set.Poly.union_list
          (Predicate.predsyms_of pred :: List.map ~f:Term.predsyms_of terms)

  let pathexps_of ?(bvs = Set.Poly.empty) = function
    | True _ | False _ -> Set.Poly.empty
    | App (Predicate.Fixpoint def, args, _) ->
        Set.Poly.union_list
        @@ Set.diff
             (Formula.pathexps_of ~bvs def.body)
             (Set.Poly.of_list @@ Term.of_sort_env def.args)
           :: List.map args ~f:(Term.pathexps_of ~bvs)
    | App (_, args, _) ->
        Set.Poly.union_list @@ List.map args ~f:(Term.pathexps_of ~bvs)

  let filtered_terms_of ~f = function
    | True _ | False _ -> Set.Poly.empty
    | App (Predicate.Fixpoint def, args, _) ->
        Set.Poly.union_list
        @@ Formula.filtered_terms_of ~f def.body
           :: List.map args ~f:(Term.filtered_terms_of ~f)
    | App (_, args, _) ->
        Set.Poly.union_list @@ List.map args ~f:(Term.filtered_terms_of ~f)

  let terms_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, terms, _) ->
        Set.union (Predicate.terms_of pred) (Set.Poly.of_list terms)

  let fvar_apps_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (pred, terms, _) ->
        Set.Poly.union_list
          (Predicate.fvar_apps_of pred :: List.map ~f:Term.fvar_apps_of terms)

  let atoms_of ?(pos = true) = function
    | True _ | False _ -> (Set.Poly.empty, Set.Poly.empty)
    | App (_pred (*ToDo*), terms, _) as atom ->
        let poss1, negs1 =
          List.unzip @@ List.map terms ~f:(Term.atoms_of ~pos)
        in
        if pos then
          ( Set.Poly.union_list (Set.Poly.singleton atom :: poss1),
            Set.Poly.union_list negs1 )
        else
          ( Set.Poly.union_list poss1,
            Set.Poly.union_list (Set.Poly.singleton atom :: negs1) )

  let nesting_level = function
    | True _ | False _ -> 0
    | App (pred, _, _) -> Predicate.nesting_level pred

  let number_of_quantifiers = function
    | True _ | False _ -> 0
    | App (pred, _, _) -> Predicate.number_of_quantifiers pred

  let number_of_pvar_apps ?(ex = Map.Poly.empty) is_pos = function
    | True _ | False _ -> 0
    | App (Predicate.Var _, [], _) -> 0
    | App (Predicate.Var _, _, _) -> if is_pos then 1 else 0
    | App (Predicate.Psym _, _, _) -> 0
    | App (Predicate.Fixpoint _, _, _) ->
        ignore ex;
        assert false
  (* This function does not support fixpoint fomulas appropriately *)

  let count_pvar_apps = function
    | True _ | False _ -> []
    | App (Predicate.Var (pvar, _), _, _) -> [ (pvar, (1, 0)) ]
    | App (Predicate.Psym _, _, _) -> []
    | App (Predicate.Fixpoint _, _, _) -> assert false

  (* the legacy count; its contract is [Term.ast_size]'s *)
  let ast_size_raw = function
    | True _ | False _ -> 1
    | App (Predicate.(Var _ | Psym _), terms, _) ->
        1 + (Integer.sum_list @@ List.map ~f:Term.ast_size terms)
    | App (Predicate.Fixpoint def, terms, _) ->
        1 + Formula.ast_size def.body
        + (Integer.sum_list @@ List.map ~f:Term.ast_size terms)

  (* the expanded count; its contract is [Term.expanded_size]'s.  A Boolean
     [let]-bound name read as a nullary predicate atom counts as what
     [Formula.elim_let] puts there, its definition as a formula; a fixpoint's
     body sees the bindings in scope minus its own parameters. *)
  let expanded_size_under env = function
    | True _ | False _ -> 1
    | App (Predicate.Var (Ident.Pvar v, []), [], _)
      when Map.Poly.mem env (Ident.Tvar v) ->
        snd (Map.Poly.find_exn env (Ident.Tvar v))
    | App (Predicate.(Var _ | Psym _), terms, _) ->
        size_add 1 (size_sum terms ~f:(Term.expanded_size_under env))
    | App (Predicate.Fixpoint def, terms, _) ->
        size_add 1
        @@ size_add
             (Formula.expanded_size_under
                (List.fold def.args ~init:env ~f:(fun env (x, _) ->
                     Map.Poly.remove env x))
                def.body)
             (size_sum terms ~f:(Term.expanded_size_under env))

  let expanded_size atom = expanded_size_under Map.Poly.empty atom

  let ast_size atom = AstSizeCensus.wrap "atom" ast_size_raw expanded_size atom

  let occur_times ?(map = Map.Poly.empty) x = function
    | True _ | False _ -> 0
    | App (_, ts, _) ->
        Integer.sum_list @@ List.map ~f:(Term.occur_times ~map x) ts

  (* assume that the argument is alpha-renamed *)
  let let_env_of ?(map = Map.Poly.empty) = function
    | App (_, args, _) ->
        List.fold args ~init:map ~f:(fun map -> Term.let_env_of ~map)
    | _ -> map

  (* assume that the argument is alpha-renamed *)
  let let_sort_env_of ?(map = Map.Poly.empty) = function
    | App (_, args, _) ->
        List.fold args ~init:map ~f:(fun map -> Term.let_sort_env_of ~map)
    | _ -> map

  let div_rem_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (_, args, _) ->
        Set.Poly.union_list @@ List.map ~f:Term.div_rem_of args

  let div_rem_mode_of = function
    | True _ | False _ -> Set.Poly.empty
    | App (_, args, _) ->
        Set.Poly.union_list @@ List.map ~f:Term.div_rem_mode_of args

  let has_no_let = function
    | True _ | False _ -> true
    | App (_pred, args, _) ->
        (*Predicate.has_no_let pred &&*) List.for_all args ~f:Term.has_no_let

  (** Substitution *)

  let rename map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App (Predicate.rename map pred, List.map ~f:(Term.rename map) args, info)

  let rename_pvars map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.rename_pvars map pred,
            List.map args ~f:(Term.rename_pvars map),
            info )

  let rename_sorted_pvars map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.rename_sorted_pvars map pred,
            List.map args ~f:(Term.rename_sorted_pvars map),
            info )

  (* [spelled]: see [fresh_scoped_let_binder] and [Term.alpha_rename_let_scoped] *)
  let alpha_rename_let_scoped ?spelled ctx atom =
    let spelled =
      match spelled with
      | Some s -> s
      | None ->
          lazy
            (spelled_for_alpha_rename ctx
               (Formula.names_spelled_in (Formula.mk_atom atom)))
    in
    match atom with
    | True info -> True info
    | False info -> False info
    | App (pred, ts, info) ->
        let pred = match pred with
          | Predicate.Var (p, sorts) ->
              let full = if List.is_empty sorts then T_bool.SBool
                else Sort.mk_fun (sorts @ [T_bool.SBool]) in
              let x = Ident.pvar_to_tvar p in
              let key = Datatype.structural_sort_key full in
              let name = if List.is_empty sorts then let_alpha_lookup ctx x key
                else Option.value (let_alpha_lookup_typed ctx x key)
                  ~default:x in
              Predicate.Var (Ident.tvar_to_pvar name, sorts)
          | pred -> pred in
        App (pred, List.map ts ~f:(Term.alpha_rename_let_scoped ~spelled ctx), info)

  let alpha_rename_let ?spelled ?(map = Map.Poly.empty) atom =
    alpha_rename_let_scoped ?spelled (let_alpha_context map) atom

  let refresh_tvar (senv, atm) =
    let senv, phi = Formula.refresh_tvar (senv, Formula.mk_atom atm) in
    match phi with
    | Formula.Atom (atm, _) -> (senv, atm)
    | _ -> assert false

  let rec subst_rfvs rfvs map atom =
    (* in a scope of [with_shared_subst], an atom met again under the same map
       is not rebuilt *)
    match Stdlib.Domain.DLS.get subst_scope with
    | None -> subst_rfvs_node rfvs map atom
    | Some tb ->
        PhysMemo.memo tb.st_atoms atom map rfvs (fun () ->
            subst_rfvs_node rfvs map atom)

  and subst_rfvs_node rfvs map atom =
    (* Local formals share the namespace of the complete input and range;
       refreshing one must not capture an unrelated free occurrence. *)
    let occupied = lazy (ref (Set.Poly.union_list
      [ Formula.names_spelled_in (Formula.mk_atom atom); Map.key_set map;
        Set.Poly.union_list (List.map (Map.Poly.data map) ~f:(fun term ->
          Formula.names_spelled_in (Formula.eq term term))) ])) in
    let rec fresh () =
      let name = Ident.mk_fresh_tvar () in
      let taken = Lazy.force occupied in
      if Set.mem !taken name then fresh ()
      else (taken := Set.add !taken name; name)
    in
    (* an atom no key of [map] reaches comes back as itself, so that the
       untouched parts of a substituted formula stay shared with it *)
    let map_shared args =
      let args' = List.map ~f:(Term.subst_rfvs rfvs map) args in
      if List.for_all2_exn args args' ~f:phys_equal then args else args'
    in
    match atom with
    | True _ | False _ -> atom
    | App (Var (pvar, []), [], _)
      when Option.exists (Map.Poly.find map (Ident.pvar_to_tvar pvar))
        ~f:(fun value -> Term.is_bool_sort (Term.sort_of value)) ->
        Atom.of_bool_term @@ Map.Poly.find_exn map (Ident.pvar_to_tvar pvar)
    | App ((Var _ as pred), args, info) | App ((Psym _ as pred), args, info) ->
        let args' = map_shared args in
        if phys_equal args' args then atom else App (pred, args', info)
    | App (Fixpoint def, args, info) ->
        (* [def.name] is bound in [def.body]; rename it apart from the keys
           and the range before substituting there *)
        let ren = Formula.term_subst_pred_renaming map [def.name] [def.body] in
        let def =
          { def with
            name = Option.value (Map.Poly.find ren def.name) ~default:def.name;
            body = Formula.rename_pvars_in_scope ren def.args def.body }
        in
        let map' = Map.remove_keys map (List.map ~f:fst def.args) in
        let clash =
          if Map.Poly.is_empty map' then []
          else
            let rf = Lazy.force rfvs in
            List.filter def.args ~f:(fun (x, _) -> Set.mem rf x)
        in
        let def =
          if List.is_empty clash then
            { def with body = Formula.subst_rfvs rfvs map' def.body }
          else
            let ren =
              Map.Poly.of_alist_exn
              @@ List.map clash ~f:(fun (x, _) -> (x, fresh ()))
            in
            {
              def with
              args =
                List.map def.args ~f:(fun (x, s) ->
                    ( (match Map.Poly.find ren x with
                      | Some x' -> x'
                      | None -> x),
                      s ));
              body =
                let alpha = Map.Poly.of_alist_exn
                  (List.filter_map def.args ~f:(fun (var, sort) ->
                    Option.map (Map.Poly.find ren var) ~f:(fun fresh ->
                      (var, Term.mk_var fresh sort)))) in
                Formula.subst_rfvs rfvs map' (Formula.subst alpha def.body);
            }
        in
        (* the actual arguments are outside the scope of [def.args] *)
        App (Fixpoint def, List.map ~f:(Term.subst_rfvs rfvs map) args, info)

  let subst map atm = subst_rfvs (Term.range_fvs map) map atm

  let subst_preds psub = function
    | True info -> Formula.mk_true ~info ()
    | False info -> Formula.mk_false ~info ()
    | App (pred, args, info) -> (
        let args = List.map ~f:(Term.subst_preds psub) args in
        match pred with
        | Predicate.Var (pvar, sort) -> (
            match Map.Poly.find psub pvar with
            | Some (senv, phi)
              when List.equal Term.equal_sort (List.map senv ~f:snd) sort ->
                let tsub =
                  TermSubst.make ~name:(Ident.name_of_pvar pvar) senv args
                in
                Formula.subst tsub phi
            | Some _ | None ->
                Formula.mk_atom ~info (Atom.mk_pvar_app ~info pvar sort args))
        | Predicate.Psym psym ->
            Formula.mk_atom ~info (Atom.mk_psym_app ~info psym args)
        | Predicate.Fixpoint def ->
            let scoped = Map.Poly.remove psub def.name in
            let ren = Formula.pred_subst_pred_renaming scoped [def.name] [def.body] in
            let name = Option.value (Map.Poly.find ren def.name) ~default:def.name in
            let body = Formula.rename_pvars_in_scope ren def.args def.body in
            let formals, body, scoped =
              Term.scope_pred_subst scoped def.args (T_bool.of_formula body)
            in
            Formula.mk_atom ~info
              (Atom.mk_app ~info
                 (Predicate.Fixpoint
                    { def with name; args = formals;
                      body = Formula.subst_preds scoped (Formula.of_bool_term body) })
                 args))

  let subst_funcs fsub = function
    | True info -> Atom.mk_true ~info ()
    | False info -> Atom.mk_false ~info ()
    | App (pred, args, info) ->
        let pred =
          match pred with
          | Predicate.Fixpoint def ->
              let ren =
                Formula.func_subst_pred_renaming fsub [def.name] [def.body]
              in
              let name = Option.value (Map.Poly.find ren def.name) ~default:def.name in
              let body = Formula.rename_pvars_in_scope ren def.args def.body in
              let args, body, scoped =
                Term.scope_func_subst fsub def.args (T_bool.of_formula body)
              in
              Predicate.Fixpoint
                { def with name; args;
                  body = Formula.subst_funcs scoped (Formula.of_bool_term body) }
          | _ -> pred
        in
        Atom.mk_app ~info pred (List.map ~f:(Term.subst_funcs fsub) args)

  let subst_neg pvar = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.subst_neg pvar pred,
            List.map args ~f:(Term.subst_neg pvar),
            info )

  let subst_negs pvars = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.subst_negs pvars pred,
            List.map args ~f:(Term.subst_negs pvars),
            info )

  let subst_sorts map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.subst_sorts map pred,
            List.map ~f:(Term.subst_sorts map) args,
            info )

  let subst_conts map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.subst_conts map pred,
            List.map ~f:(Term.subst_conts map) args,
            info )

  let subst_opsigs map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.subst_opsigs map pred,
            List.map ~f:(Term.subst_opsigs map) args,
            info )

  let aconv_tvar ?(prefix = None) = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.aconv_tvar ~prefix pred,
            List.map ~f:(Term.aconv_tvar ~prefix) args,
            info )

  let aconv_tvar_norm next = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App
          ( Predicate.aconv_tvar_norm next pred,
            List.map ~f:(Term.aconv_tvar_norm next) args,
            info )

  let aconv_pvar = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App (Predicate.aconv_pvar pred, List.map ~f:Term.aconv_pvar args, info)

  (** Transformation *)

  let negate ?(negate_formula = Formula.mk_neg ~info:Dummy) = function
    | True info -> Option.return @@ False info
    | False info -> Option.return @@ True info
    | App (pred, args, info) -> (
        match Predicate.negate ~negate_formula pred with
        | None -> None
        | Some neg_pred -> Option.return @@ App (neg_pred, args, info))

  let complete_psort map = function
    | True info -> True info
    | False info -> False info
    | App (pred, terms, info) ->
        App (Predicate.complete_psort map pred, terms, info)

  let elim_neq = function
    | App (Psym T_bool.Neq, [ t1; t2 ], _) ->
        Formula.mk_neg @@ Formula.eq (Term.elim_neq t1) (Term.elim_neq t2)
    | App (pred, terms, info) ->
        Formula.mk_atom @@ App (pred, List.map ~f:Term.elim_neq terms, info)
    | atm -> Formula.mk_atom atm

  let elim_min_max idx = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App (pred (*ToDo*), List.map args ~f:(Term.elim_min_max idx), info)

  (* every combination of the arguments' [Term.elim_min_max_list] *)
  let elim_min_max_list = function
    | (True _ | False _) as atm -> [ atm ]
    | App (pred, args, info) ->
        List.fold_right args ~init:[ [] ] ~f:(fun t acc ->
            List.concat_map (Term.elim_min_max_list t) ~f:(fun t ->
                List.map acc ~f:(fun r -> t :: r)))
        |> List.map ~f:(fun args -> App (pred, args, info))
        |> List.dedup_and_sort ~compare:Stdlib.compare

  let elim_false phi =
    (*ToDo: for PolyQEnt *)
    if Formula.is_false phi then Formula.geq (T_real.rzero ()) (T_real.rone ())
    else phi

  let elim_true phi =
    (*ToDo: for PolyQEnt *)
    if Formula.is_true phi then Formula.geq (T_real.rzero ()) (T_real.rzero ())
    else phi

  let elim_ite = function
    | App
        ( Psym
            (( T_bool.(Eq | Neq)
             | T_int.(Leq | Geq | Lt | Gt)
             | T_real.(RLeq | RGeq | RLt | RGt)
             | T_bv.(BVLeq _ | BVGeq _ | BVLt _ | BVGt _)
             | T_fp.FPCmp _ ) as psym),
          [ t1; t2 ],
          _ ) ->
        List.cartesian_product (Term.elim_ite t1) (Term.elim_ite t2)
        |> List.map ~f:(fun ((phi1, t1), (phi2, t2)) ->
            Formula.and_of
              [
                phi1; phi2; Formula.mk_atom @@ Atom.mk_psym_app psym [ t1; t2 ];
              ])
        |> Formula.or_of
    | App (pred, [ t ], _) ->
        Term.elim_ite t
        |> List.map ~f:(fun (phi, t) ->
            Formula.and_of [ phi; Formula.mk_atom @@ Atom.mk_app pred [ t ] ])
        |> Formula.or_of
    | atm -> Formula.mk_atom atm

  (* [cases_in_context simplify path t]: the cases of [Term.elim_ite t], each a
     condition and the conditional-free term [t] equals under it, built in the
     same shape as [Term.elim_ite] builds them, but enumerated under the path
     [path] already taken (each condition met above, with the branch taken,
     innermost first) and returned with the path extended.  It leaves out
     exactly the cases whose condition is unsatisfiable for one of two
     syntactic reasons: a conditional whose condition is already decided on
     the path (the same formula) or which [simplify] reduces to [true] or
     [false] is entered on the branch so decided only; the condition of a
     case kept is the one [Term.elim_ite] gives it.  [Term.elim_ite] takes the
     product of its arguments' cases blindly, so a sum of [n] conditionals on
     one condition -- a function's piecewise template instantiated at the
     successors of a probabilistic choice repeats the guards of each piece --
     gave [2^n] cases of which two are satisfiable, and building the product
     exhausted memory before the unsatisfiable ones could be dropped.  Like
     [Term.elim_ite], it enters an embedded formula only to eliminate its own
     conditionals and does not enter an array [lambda]. *)
  let rec cases_in_context simplify path t =
    match t with
    | Term.Var _ -> [ (path, Formula.mk_true (), t) ]
    | FunApp (T_bool.IfThenElse, [ t1; t2; t3 ], _) ->
        let cond = Formula.elim_ite @@ Formula.of_bool_term t1 in
        let branch taken path t =
          let c = if taken then cond else Formula.mk_neg cond in
          List.map (cases_in_context simplify path t) ~f:(fun (path, phi, t) ->
              (path, Formula.mk_and c phi, t))
        in
        let decided =
          match
            List.find_map path ~f:(fun (c, b) ->
                if Stdlib.( = ) c cond then Some b else None)
          with
          | Some b -> Some b
          | None ->
              let c = simplify cond in
              if Formula.is_true c then Some true
              else if Formula.is_false c then Some false
              else None
        in
        (match decided with
        | Some true -> branch true path t2
        | Some false -> branch false path t3
        | None ->
            branch true ((cond, true) :: path) t2
            @ branch false ((cond, false) :: path) t3)
    | FunApp (T_bool.Formula phi, [], info) ->
        [
          ( path,
            Formula.mk_true (),
            Term.mk_fsym_app ~info (T_bool.Formula (Formula.elim_ite phi)) [] );
        ]
    | FunApp (T_array.ALambda _, [ _ ], _) -> [ (path, Formula.mk_true (), t) ]
    | FunApp (fsym, [ t1 ], _) ->
        List.map (cases_in_context simplify path t1) ~f:(fun (path, phi, t1) ->
            (path, phi, Term.mk_fsym_app fsym [ t1 ]))
    | FunApp (fsym, [ t1; t2 ], _) ->
        List.concat_map (cases_in_context simplify path t1)
          ~f:(fun (path, phi1, t1) ->
            List.map (cases_in_context simplify path t2)
              ~f:(fun (path, phi2, t2) ->
                ( path,
                  Formula.and_of [ phi1; phi2 ],
                  Term.mk_fsym_app fsym [ t1; t2 ] )))
    | _ -> [ (path, Formula.mk_true (), t) ]

  (* [elim_ite_quant pos simplify atom]: [atom] without conditionals, as a set
     of formulas, one per case of its arguments' conditionals: [cond => atom']
     for a positive occurrence, [cond /\ atom'] for a negative one, with the
     trivial ones dropped.  The set's conjunction (positive) or disjunction
     (negative) is equivalent to [atom].  The cases are enumerated in context
     ([cases_in_context]); a case it leaves out has an unsatisfiable
     condition, so its formula is valid (positive) or unsatisfiable
     (negative) and leaving it out keeps the equivalence; every case kept is
     the one the product of [Term.elim_ite]'s cases gives. *)
  let elim_ite_quant pos simplify = function
    | App
        ( Psym
            (( T_bool.(Eq | Neq)
             | T_int.(Leq | Geq | Lt | Gt)
             | T_real.(RLeq | RGeq | RLt | RGt)
             | T_bv.(BVLeq _ | BVGeq _ | BVLt _ | BVGt _)
             | T_fp.FPCmp _ ) as psym),
          [ t1; t2 ],
          _ ) ->
        List.concat_map (cases_in_context simplify [] t1)
          ~f:(fun (path, phi1, t1) ->
            List.map (cases_in_context simplify path t2)
              ~f:(fun (_, phi2, t2) -> ((phi1, t1), (phi2, t2))))
        |> List.filter_map ~f:(fun ((phi1, t1), (phi2, t2)) ->
            let cond = simplify @@ Formula.and_of [ phi1; phi2 ] in
            let conc =
              simplify @@ Formula.mk_atom @@ Atom.mk_psym_app psym [ t1; t2 ]
            in
            if pos then
              if Formula.is_true conc || Formula.is_false cond then None
              else if Formula.is_true cond then Some (elim_false conc)
              else if Formula.is_false conc then
                let neg_cond = Formula.negate cond in
                if Formula.is_atom neg_cond then Some neg_cond
                else Some (Formula.mk_imply cond (elim_false conc))
              else Some (Formula.mk_imply cond conc)
            else if Formula.is_false conc || Formula.is_false cond then None
            else if Formula.is_true cond then Some (elim_true conc)
            else if Formula.is_true conc then Some (elim_true cond)
            else Some (Formula.mk_and cond conc))
        |> Set.Poly.of_list
    | App (pred, [ t ], _) ->
        cases_in_context simplify [] t
        |> List.filter_map ~f:(fun (_, phi, t) ->
            let cond = simplify phi in
            let conc = simplify @@ Formula.mk_atom @@ Atom.mk_app pred [ t ] in
            if Formula.is_true conc || Formula.is_false cond then None
            else if Formula.is_true cond then Some (elim_false conc)
            else if Formula.is_false conc then
              let neg_cond = Formula.negate cond in
              if Formula.is_atom neg_cond then Some neg_cond
              else Some (Formula.mk_imply cond (elim_false conc))
            else Some (Formula.mk_imply cond conc))
        |> Set.Poly.of_list
    | atm ->
        let conc = simplify @@ Formula.mk_atom atm in
        if Formula.is_true conc then Set.Poly.empty
        else Set.Poly.singleton (elim_false conc)

  let instantiate_div0_mod0 = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App (pred, List.map args ~f:Term.instantiate_div0_mod0, info)

  let replace_div_mod map = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) ->
        App (pred, List.map args ~f:(Term.replace_div_mod map), info)

  let extend_pred_params pvar (extended_params : sort_env_list) = function
    | App (Predicate.Var (pvar', params), args, info) when Stdlib.(pvar = pvar')
      ->
        let extended_sorts : Sort.t list = List.map ~f:snd extended_params in
        let params = params @ extended_sorts in
        let extended_args = Term.of_sort_env extended_params in
        let args = args @ extended_args in
        App (Predicate.Var (pvar, params), args, info)
    | App (pred, args, info) ->
        let pred = Predicate.extend_pred_params pvar extended_params pred in
        let args =
          List.map ~f:(Term.extend_pred_params pvar extended_params) args
        in
        App (pred, args, info)
    | x -> x

  let instantiate atom =
    if is_pvar_app atom then
      map_term atom ~f:(function
        | Term.Var (var, sort, _) as term ->
            if Ident.is_dontcare var then Term.mk_dummy sort
            else
              (*print_endline (Term.str_of term);*)
              (* [var] is let-bound variable *)
              term
        | t -> t)
    else atom

  let move_to_front = function
    | True info -> True info
    | False info -> False info
    | App (pred, args, info) -> mk_app (Predicate.move_to_front pred) args ~info

  (** Unification and Pattern Matching *)

  let unify bvs atom1 atom2 =
    match (atom1, atom2) with
    | True _, True _ | False _, False _ -> Some Map.Poly.empty
    | App (pred1, ts1, _), App (pred2, ts2, _)
      when Predicate.equal pred1 pred2 && List.length ts1 = List.length ts2 ->
        List.fold2_exn ts1 ts2 ~init:(Some Map.Poly.empty) ~f:(fun opt t1 t2 ->
            Option.(
              opt >>= fun map ->
              match Term.unify bvs (Term.subst map t1) (Term.subst map t2) with
              | Some theta -> (
                  try
                    Some
                      (Map.force_merge theta
                         (Map.Poly.map map ~f:(Term.subst theta))
                         (*~catch_dup:(fun (tvar, t1, t2) ->
                           print_endline @@ sprintf "%s : %s != %s"
                             (Ident.name_of_tvar tvar) (Term.str_of t1) (Term.str_of t2))*))
                  with exn_ when not (Common.Timer.is_async exn_) -> None)
              | None -> None))
    | _ -> None

  let pattern_match bvs atom1 atom2 =
    match (atom1, atom2) with
    | True _, True _ | False _, False _ -> Some Map.Poly.empty
    | App (pred1, ts1, _), App (pred2, ts2, _)
      when Predicate.equal pred1 pred2 && List.length ts1 = List.length ts2 -> (
        try
          List.fold2_exn ts1 ts2 ~init:(Some Map.Poly.empty)
            ~f:(fun opt t1 t2 ->
              Option.(
                opt >>= fun map ->
                match Term.pattern_match bvs t1 t2 with
                | Some theta ->
                    Some
                      (Map.force_merge theta
                         map
                         (*~catch_dup:(fun (tvar, t1, t2) ->
                           print_endline @@ sprintf "%s : %s != %s"
                             (Ident.name_of_tvar tvar) (Term.str_of t1) (Term.str_of t2))*))
                | None -> None))
        with exn_ when not (Common.Timer.is_async exn_) -> (*nonlinear pattern not supported*) None)
    | _ -> None
end

and Formula :
  (Type.FormulaType
    with type term := Term.t
     and type atom := Atom.t
     and type rand := Rand.t
     and type predicate_fixpoint := Predicate.fixpoint
     and type termSubst := TermSubst.t
     and type predSubst := PredSubst.t
     and type funcSubst := FuncSubst.t) = struct
  type unop = Not
  type binop = And | Or | Imply | Iff | Xor
  type binder = Forall | Exists | Random of Rand.t

  type t =
    | Atom of Atom.t * info
    | UnaryOp of unop * Formula.t * info
    | BinaryOp of binop * Formula.t * Formula.t * info
    | Bind of binder * sort_env_list * Formula.t * info
    | LetRec of t def list * Formula.t * info
    | LetFormula of Ident.tvar * Sort.t * Term.t * Formula.t * info

  and 'a def = {
    kind : Predicate.fixpoint;
    name : Ident.pvar;
    args : sort_env_list;
    body : 'a;
  }

  (** Sorts *)

  (* [List.dedup_keep_last] over a binder list (an element is dropped iff a
     structurally equal pair follows it), in time linear in the list's length
     rather than quadratic: the pairs that can be equal have equal variables,
     so only those are compared, with the same polymorphic equality.  A binder
     of a Thrust clause holds up to a few thousand variables of datatype sorts, and the
     quadratic scan was 70% of type inference's final substitution on a 25 MB
     input.  Short lists take the plain scan, which gives the same list. *)
  let dedup_bounds_keep_last (bounds : sort_env_list) =
    let equal (x, s) (x', s') =
      Ident.tvar_equal x x' && Term.equal_sort s s'
    in
    if List.length bounds < 16 then List.dedup_keep_last ~equal bounds
    else
      let later = Hashtbl.Poly.create () in
      List.fold_right bounds ~init:[] ~f:(fun (x, s) acc ->
          let ss = Option.value ~default:[] (Hashtbl.find later x) in
          if List.exists ss ~f:(Term.equal_sort s) then acc
          else (
            Hashtbl.set later ~key:x ~data:(s :: ss);
            (x, s) :: acc))

  let subst_sorts_bounds map =
    List.map ~f:(fun (x, s) -> (x, Term.subst_sorts_sort map s))
    >> dedup_bounds_keep_last

  let subst_conts_bounds map =
    List.map ~f:(fun (x, s) -> (x, Term.subst_conts_sort map s))
    >> dedup_bounds_keep_last

  let subst_opsigs_bounds map =
    List.map ~f:(fun (x, s) -> (x, Term.subst_opsigs_sort map s))
    >> dedup_bounds_keep_last

  (** Binders *)

  let flip_quantifier = function
    | Forall -> Exists
    | Exists -> Forall
    | Random r -> Random r

  let str_of_binder = function
    | Forall -> "Forall"
    | Exists -> "Exists"
    | Random r -> Rand.str_of r

  let flip_binop = function
    | And -> Or
    | Or -> And
    | Iff -> Xor
    | Xor -> Iff
    | Imply -> failwith "Imply not supported"

  let str_of_unop = function Not -> "Not"

  let str_of_binop = function
    | And -> "And"
    | Or -> "Or"
    | Imply -> "Imply"
    | Iff -> "Iff"
    | Xor -> "Xor"

  (** Construction *)

  let mk_atom ?(info = Dummy) atom = Atom (atom, info)
  let mk_unop ?(info = Dummy) op phi = UnaryOp (op, phi, info)

  let rec mk_neg ?(info = Dummy) = function
    | LetFormula (var, sort, def, body, info) ->
        LetFormula (var, sort, def, mk_neg body, info)
    | phi -> UnaryOp (Not, phi, info)

  let mk_binop ?(info = Dummy) op phi1 phi2 = BinaryOp (op, phi1, phi2, info)
  let mk_and ?(info = Dummy) phi1 phi2 = BinaryOp (And, phi1, phi2, info)
  let mk_or ?(info = Dummy) phi1 phi2 = BinaryOp (Or, phi1, phi2, info)
  let mk_imply ?(info = Dummy) phi1 phi2 = BinaryOp (Imply, phi1, phi2, info)
  let mk_iff ?(info = Dummy) phi1 phi2 = BinaryOp (Iff, phi1, phi2, info)
  let mk_xor ?(info = Dummy) phi1 phi2 = BinaryOp (Xor, phi1, phi2, info)

  let mk_bind ?(info = Dummy) binder bound body =
    Bind (binder, bound, body, info)

  let rec mk_binds quantifiers f =
    match quantifiers with
    | [] -> f
    | (binder, sortenv) :: tl -> mk_bind binder sortenv (mk_binds tl f)

  let mk_bind_if_bounded ?(info = Dummy) binder bound body =
    if List.is_empty bound then body else mk_bind binder bound body ~info

  let mk_forall ?(info = Dummy) bound body = Bind (Forall, bound, body, info)
  let mk_exists ?(info = Dummy) bound body = Bind (Exists, bound, body, info)
  let mk_forall_if_bounded ?(info = Dummy) = mk_bind_if_bounded Forall ~info
  let mk_exists_if_bounded ?(info = Dummy) = mk_bind_if_bounded Exists ~info
  let mk_random ?(info = Dummy) r bound body = Bind (Random r, bound, body, info)

  let rec mk_randoms rands f =
    match rands with
    | [] -> f
    | (var, rand) :: tl ->
        mk_random rand [ (var, Rand.sort_of rand) ] (mk_randoms tl f)

  let mk_let_formula ?(info = Dummy) var sort def body =
    LetFormula (var, sort, def, body, info)

  let mk_letrec ?(info = Dummy) funcs body = LetRec (funcs, body, info)
  let mk_false ?(info = Dummy) () = Atom (Atom.mk_false (), info)
  let mk_true ?(info = Dummy) () = Atom (Atom.mk_true (), info)
  let mk_bool b = if b then mk_true () else mk_false ()

  let rec negate = function
    | Atom (atom, info) as phi -> (
        match Atom.negate atom with
        | None -> mk_neg phi
        | Some neg_atom -> Atom (neg_atom, info))
    | UnaryOp (Not, phi, _) -> phi
    | LetFormula (var, sort, def, body, info) ->
        LetFormula (var, sort, def, negate body, info)
    | phi -> mk_neg phi (*ToDo*)

  let of_bool_var b = mk_atom (Atom.of_bool_var b)
  let of_neg_bool_var b = mk_atom (Atom.of_neg_bool_var b)

  let rec of_bool_term = function
    | Term.FunApp (T_bool.Formula phi, [], _) -> phi
    | Term.FunApp (T_bool.Formula _, _ :: _, _) ->
        invalid_arg "Formula.of_bool_term: formula terms are nullary"
    (*| Term.FunApp (T_bool.IfThenElse, [ t1; t2; t3 ], info) ->
        (*ToDo*)
        let p1 = of_bool_term t1 in
        let p2 = of_bool_term t2 in
        let p3 = of_bool_term t3 in
        mk_or (mk_and p1 p2) (mk_and (negate p1) p3) ~info*)
    | Term.LetTerm (var, sort, def, body, info) ->
        LetFormula (var, sort, def, of_bool_term body, info)
    | t -> mk_atom @@ Atom.of_bool_term t

  let rec of_neg_bool_term = function
    | Term.FunApp (T_bool.Formula phi, [], _) -> negate phi
    | Term.FunApp (T_bool.Formula _, _ :: _, _) ->
        invalid_arg "Formula.of_neg_bool_term: formula terms are nullary"
    (*| Term.FunApp (T_bool.IfThenElse, [ t1; t2; t3 ], info) ->
        (*ToDo*)
        let p1 = of_bool_term t1 in
        let p2 = of_neg_bool_term t2 in
        let p3 = of_neg_bool_term t3 in
        mk_or (mk_and p1 p2) (mk_and (negate p1) p3) ~info*)
    | Term.LetTerm (var, sort, def, body, info) ->
        LetFormula (var, sort, def, of_neg_bool_term body, info)
    | t -> mk_atom @@ Atom.of_neg_bool_term t

  let and_of phis =
    let rec aux acc = function
      | [] -> ( match acc with None -> mk_true () | Some phi -> phi)
      | Atom (Atom.True _, _) :: phis' -> aux acc phis'
      | Atom (Atom.False _, _) :: _ -> mk_false ()
      | phi :: phis' -> (
          match acc with
          | None -> aux (Some phi) phis'
          | Some phi' -> aux (Some (mk_and phi' phi)) phis')
    in
    aux None phis

  let or_of phis =
    let rec aux acc = function
      | [] -> ( match acc with None -> mk_false () | Some phi -> phi)
      | Atom (Atom.False _, _) :: phis' -> aux acc phis'
      | Atom (Atom.True _, _) :: _ -> mk_true ()
      | phi :: phis' -> (
          match acc with
          | None -> aux (Some phi) phis'
          | Some phi' -> aux (Some (mk_or phi' phi)) phis')
    in
    aux None phis

  let xor_of = function
    | [ Atom (Atom.True _, _); Atom (Atom.True _, _) ]
    | [ Atom (Atom.False _, _); Atom (Atom.False _, _) ] ->
        mk_false ()
    | [ Atom (Atom.True _, _); Atom (Atom.False _, _) ]
    | [ Atom (Atom.False _, _); Atom (Atom.True _, _) ] ->
        mk_true ()
    | [ Atom (Atom.True _, _); phi ] | [ phi; Atom (Atom.True _, _) ] ->
        mk_neg phi
    | [ Atom (Atom.False _, _); phi ] | [ phi; Atom (Atom.False _, _) ] -> phi
    | [ phi1; phi2 ] ->
        mk_or (mk_and (mk_neg phi1) phi2) (mk_and phi1 (mk_neg phi2))
    | _ -> assert false

  let geq t1 t2 =
    mk_atom
      ((if T_int.is_sint t1 && T_int.is_sint t2 then T_int.mk_geq
        else T_real.mk_rgeq)
         t1 t2)

  let gt t1 t2 =
    mk_atom
      ((if T_int.is_sint t1 && T_int.is_sint t2 then T_int.mk_gt
        else T_real.mk_rgt)
         t1 t2)

  let leq t1 t2 =
    mk_atom
      ((if T_int.is_sint t1 && T_int.is_sint t2 then T_int.mk_leq
        else T_real.mk_rleq)
         t1 t2)

  let lt t1 t2 =
    mk_atom
      ((if T_int.is_sint t1 && T_int.is_sint t2 then T_int.mk_lt
        else T_real.mk_rlt)
         t1 t2)

  let eq t1 t2 = mk_atom (T_bool.mk_eq t1 t2)
  let eqs ts = List.map ~f:mk_atom (T_bool.mk_eqs ts)
  let neq t1 t2 = mk_atom (T_bool.mk_neq t1 t2)

  let mk_range v lb ub =
    [ Formula.leq (T_int.mk_int lb) v; Formula.leq v (T_int.mk_int ub) ]

  let mk_range_opt v lb ub =
    match (lb, ub) with
    | None, None -> []
    | None, Some ub -> [ Formula.leq v (T_int.mk_int ub) ]
    | Some lb, None -> [ Formula.leq (T_int.mk_int lb) v ]
    | Some lb, Some ub ->
        [ Formula.leq (T_int.mk_int lb) v; Formula.leq v (T_int.mk_int ub) ]

  let mk_range_real v lb ub =
    [ Formula.leq (T_real.mk_real lb) v; Formula.leq v (T_real.mk_real ub) ]

  let mk_range_real_opt v lb ub =
    match (lb, ub) with
    | None, None -> []
    | None, Some ub -> [ Formula.leq v (T_real.mk_real ub) ]
    | Some lb, None -> [ Formula.leq (T_real.mk_real lb) v ]
    | Some lb, Some ub ->
        [ Formula.leq (T_real.mk_real lb) v; Formula.leq v (T_real.mk_real ub) ]

  let mk_range_bv ~size ~signed v lb ub =
    [
      Formula.mk_atom @@ T_bv.mk_bvleq ~size ~signed (T_bv.mk_bvnum ~size lb) v;
      Formula.mk_atom @@ T_bv.mk_bvleq ~size ~signed v (T_bv.mk_bvnum ~size ub);
    ]

  let mk_range_bv_opt ~size ~signed v lb ub =
    match (lb, ub) with
    | None, None -> []
    | None, Some ub ->
        [
          Formula.mk_atom
          @@ T_bv.mk_bvleq ~size ~signed v (T_bv.mk_bvnum ~size ub);
        ]
    | Some lb, None ->
        [
          Formula.mk_atom
          @@ T_bv.mk_bvleq ~size ~signed (T_bv.mk_bvnum ~size lb) v;
        ]
    | Some lb, Some ub ->
        [
          Formula.mk_atom
          @@ T_bv.mk_bvleq ~size ~signed (T_bv.mk_bvnum ~size lb) v;
          Formula.mk_atom
          @@ T_bv.mk_bvleq ~size ~signed v (T_bv.mk_bvnum ~size ub);
        ]

  (** Destruction *)

  let let_atom = function
    | Atom (atom, info) -> (atom, info)
    | _ -> assert false

  let let_eq = function
    | Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), info) ->
        (t1, t2, info)
    | _ -> assert false

  let let_unop = function
    | UnaryOp (op, phi, info) -> (op, phi, info)
    | _ -> assert false

  let let_neg = function
    | UnaryOp (Not, phi, info) -> (phi, info)
    | _ -> assert false

  let let_binop = function
    | BinaryOp (op, phi1, phi2, info) -> (op, phi1, phi2, info)
    | _ -> assert false

  let let_and = function
    | BinaryOp (And, phi1, phi2, info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_or = function
    | BinaryOp (Or, phi1, phi2, info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_imply = function
    | BinaryOp (Imply, phi1, phi2, info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_iff = function
    | BinaryOp (Iff, phi1, phi2, info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_xor = function
    | BinaryOp (Xor, phi1, phi2, info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_bind = function
    | Bind (binder, params, body, info) -> (binder, params, body, info)
    | _ -> assert false

  let let_forall = function
    | Bind (Forall, params, body, info) -> (params, body, info)
    | _ -> assert false

  let let_exists = function
    | Bind (Exists, params, body, info) -> (params, body, info)
    | _ -> assert false

  let let_forall_or_formula = function
    | Bind (Forall, params, body, info) -> (params, body, info)
    | fml -> ([], fml, Dummy)

  let let_exists_or_formula = function
    | Bind (Exists, params, body, info) -> (params, body, info)
    | fml -> ([], fml, Dummy)

  let let_letrec = function
    | LetRec (funcs, body, info) -> (funcs, body, info)
    | _ -> assert false

  let rec body_of_let = function
    | LetFormula (_, _, _, body, _) -> body_of_let body
    | phi -> phi

  (** Morphism *)

  let map_funcs ~f = List.map ~f:(fun def -> { def with body = f def.body })

  let rec fold ~f = function
    | Atom (atom, _) -> f#fatom atom
    | UnaryOp (Not, phi, _) -> f#fnot (fold ~f phi)
    | BinaryOp (And, phi1, phi2, _) -> f#fand (fold ~f phi1) (fold ~f phi2)
    | BinaryOp (Or, phi1, phi2, _) -> f#for_ (fold ~f phi1) (fold ~f phi2)
    | BinaryOp (Imply, phi1, phi2, _) -> f#fimply (fold ~f phi1) (fold ~f phi2)
    | BinaryOp (Iff, phi1, phi2, _) -> f#fiff (fold ~f phi1) (fold ~f phi2)
    | BinaryOp (Xor, phi1, phi2, _) -> f#fxor (fold ~f phi1) (fold ~f phi2)
    | Bind (binder, senv, phi, _) -> f#fbind binder senv (fold ~f phi)
    | LetRec (funcs, phi, _) ->
        f#fletrec (map_funcs ~f:(fold ~f) funcs) (fold ~f phi)
    | LetFormula (tvar, sort, def, body, _) ->
        f#flet tvar sort def (fold ~f body)

  (* The variables a quantifier of this formula BINDS, with their sorts -- which
     is what a quantifier eliminator would be asked to remove, and the question
     [term_sort_env_of] does not answer: its binder case subtracts exactly these
     and reports the free variables instead.  Nothing returned them before, so a
     guard meant to refuse a binder of some sort, written against the free
     environment, fires on nothing at all; that happened twice in one day.

     A [let] in formula position binds too and is included.  Binders carried
     inside TERMS -- an array lambda, a [let] term -- are not, because no
     eliminator is asked to remove those: they are part of the value. *)
  (* Everything a binder binds anywhere in the formula, which is what a caller
     asking "what would a solver be asked to eliminate here" means.

     It has to walk into TERMS.  Two function symbols in this tree bind -- an
     embedded formula, whose quantifiers are inside the symbol, and an array
     lambda, whose bound variable is -- so a traversal that stops at an atom
     reports fewer binders than the formula has.  That is not academic: the guard
     that decides whether a query may be handed to the solver at all is built on
     this, and while this stopped at an atom the same sequence-quantified formula
     was refused standing alone and accepted once embedded in a term. *)
  let rec quantified_sort_env_of = function
    (* the arguments walked as a list rather than as [Atom.terms_of]'s set:
       the union is the same, and building the set compares the arguments
       structurally, a walk of both sides of every large equation *)
    | Atom (Atom.App (Predicate.(Var _ | Psym _), args, _), _) ->
        Set.Poly.union_list @@ List.map ~f:quantified_sort_env_of_term args
    | Atom (atom, _) ->
        Set.Poly.union_list
        @@ List.map ~f:quantified_sort_env_of_term
        @@ Set.to_list (Atom.terms_of atom)
    | UnaryOp (_, phi, _) -> quantified_sort_env_of phi
    | BinaryOp (_, phi1, phi2, _) ->
        Set.union (quantified_sort_env_of phi1) (quantified_sort_env_of phi2)
    | Bind (_, senv, phi, _) ->
        Set.union (Set.Poly.of_list senv) (quantified_sort_env_of phi)
    | LetRec (_, phi, _) -> quantified_sort_env_of phi
    | LetFormula (x, sort, def, phi, _) ->
        Set.add
          (Set.union (quantified_sort_env_of_term def)
             (quantified_sort_env_of phi))
          (x, sort)

  and quantified_sort_env_of_term = function
    | Term.Var _ -> Set.Poly.empty
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        Set.union (quantified_sort_env_of phi)
          (Set.Poly.union_list
          @@ List.map args ~f:quantified_sort_env_of_term)
    | Term.FunApp (T_array.ALambda ((x, sort), _), args, _) ->
        Set.add
          (Set.Poly.union_list
          @@ List.map args ~f:quantified_sort_env_of_term)
          (x, sort)
    | Term.FunApp (_, args, _) ->
        Set.Poly.union_list @@ List.map args ~f:quantified_sort_env_of_term
    | Term.LetTerm (x, sort, def, body, _) ->
        Set.add
          (Set.union
             (quantified_sort_env_of_term def)
             (quantified_sort_env_of_term body))
          (x, sort)

  (* The same question asked so that it can stop at the first answer: a caller on
     the path every query takes wants a yes or no, not the set.  Kept beside the
     collector so that the two cannot drift about which symbols bind. *)
  and exists_quantified_sort ~f = function
    (* the arguments are walked as a list, not as [Atom.terms_of]'s set: the
       answer is the same (an existence over the same elements), and building
       the set compares the arguments structurally, which on an equation
       between two large terms costs a walk of both *)
    | Atom (Atom.App (Predicate.(Var _ | Psym _), args, _), _) ->
        List.exists args ~f:(exists_quantified_sort_term ~f)
    | Atom (atom, _) ->
        Set.exists (Atom.terms_of atom) ~f:(exists_quantified_sort_term ~f)
    | UnaryOp (_, phi, _) -> exists_quantified_sort ~f phi
    | BinaryOp (_, phi1, phi2, _) ->
        exists_quantified_sort ~f phi1 || exists_quantified_sort ~f phi2
    | Bind (_, senv, phi, _) ->
        List.exists senv ~f:(snd >> f) || exists_quantified_sort ~f phi
    | LetRec (_, phi, _) -> exists_quantified_sort ~f phi
    | LetFormula (_, sort, def, phi, _) ->
        f sort
        || exists_quantified_sort_term ~f def
        || exists_quantified_sort ~f phi

  and exists_quantified_sort_term ~f = function
    | Term.Var _ -> false
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        exists_quantified_sort ~f phi
        || List.exists args ~f:(exists_quantified_sort_term ~f)
    | Term.FunApp (T_array.ALambda ((_, sort), _), args, _) ->
        f sort || List.exists args ~f:(exists_quantified_sort_term ~f)
    | Term.FunApp (_, args, _) ->
        List.exists args ~f:(exists_quantified_sort_term ~f)
    | Term.LetTerm (_, sort, def, body, _) ->
        f sort
        || exists_quantified_sort_term ~f def
        || exists_quantified_sort_term ~f body

  let map_term ~f =
    fold
      ~f:
        (object
           method fatom atom = Formula.mk_atom @@ Atom.map_term ~f atom
           method fnot p1 = mk_neg p1
           method fand p1 p2 = mk_and p1 p2
           method for_ p1 p2 = mk_or p1 p2
           method fimply p1 p2 = mk_imply p1 p2
           method fiff p1 p2 = mk_iff p1 p2
           method fxor p1 p2 = mk_xor p1 p2
           method fbind binder senv p1 =
             let map = Term.map_term true ~f in
             let binder =
               match binder with
               | Random (Rand.Uniform (t1, t2)) ->
                   Random (Rand.Uniform (map t1, map t2))
               | Random (Rand.Gauss (t1, t2)) ->
                   Random (Rand.Gauss (map t1, map t2))
               | Random (Rand.IntUniform (t1, t2)) ->
                   Random (Rand.IntUniform (map t1, map t2))
               | binder -> binder
             in
             mk_bind binder senv p1
           method fletrec funcs p1 = mk_letrec funcs p1

           method flet tvar sort def body =
             mk_let_formula tvar sort (Term.map_term true ~f def) body
        end)

  (* the scope-aware companion of [map_term]: it does not enter a quantifier, a
     [letrec] or a [let], nor -- through [Term.map_term_no_binders] -- an array
     lambda or an embedded formula.  Use it for a rewrite whose justification
     was gathered OUTSIDE the formula, such as a clause's other disjuncts: under
     a binder the same name is a different variable, and the justification does
     not reach there. *)
  let rec map_term_no_binders ~f = function
    | Atom (atom, info) -> mk_atom ~info @@ Atom.map_term_no_binders ~f atom
    | UnaryOp (op, phi, info) -> mk_unop ~info op @@ map_term_no_binders ~f phi
    | BinaryOp (op, phi1, phi2, info) ->
        mk_binop ~info op
          (map_term_no_binders ~f phi1)
          (map_term_no_binders ~f phi2)
    | (Bind _ | LetRec _ | LetFormula _) as phi -> phi

  let iter_term ~f t =
    let _ =
      map_term t ~f:(fun t ->
          f t;
          t)
    in
    ()

  let map_atom ~f =
    fold
      ~f:
        (object
           method fatom atom = f atom
           method fnot p1 = mk_neg p1
           method fand p1 p2 = mk_and p1 p2
           method for_ p1 p2 = mk_or p1 p2
           method fimply p1 p2 = mk_imply p1 p2
           method fiff p1 p2 = mk_iff p1 p2
           method fxor p1 p2 = mk_xor p1 p2
           method fbind binder senv p1 = mk_bind binder senv p1
           method fletrec funcs p1 = mk_letrec funcs p1

           method flet tvar sort def body =
             mk_let_formula tvar sort (Term.map_atom ~f def) body
        end)

  (* [map_atom_shared ?tbl ~f phi]: [map_atom ~f phi] with each node mapped
     once by physical identity, in [tbl] (one table per call when not given;
     a caller mapping several formulas with one pure [f] passes one table for
     all of them), a node's image remembered only when computing it drew no
     fresh name ([PhysMemo.memo]).  The same value: each node is rebuilt from
     the same parts as [map_atom]'s fold rebuilds it, right operand first, and
     a [let] or a [letrec] is handed to [map_atom] whole.  For an [f] that is
     pure, or whose result on an atom is the same each time it is asked while
     [tbl] lives and drew no name (what a hit skips is then only a repeated
     computation of that result).  Why: [map_atom] walks its argument as a
     tree, so a subformula shared on many paths (the muCLP optimizer's
     inlining output) became one copy per path. *)
  let map_atom_shared ?tbl ~f phi =
    let tbl = match tbl with Some t -> t | None -> PhysMemo.create () in
    let rec go phi =
      match phi with
      | Atom (atom, _) -> PhysMemo.memo tbl phi () () (fun () -> f atom)
      | UnaryOp (Not, p, _) ->
          PhysMemo.memo tbl phi () () (fun () -> mk_neg (go p))
      | BinaryOp (op, a, b, _) ->
          PhysMemo.memo tbl phi () () (fun () ->
              let b' = go b in
              let a' = go a in
              mk_binop op a' b')
      | Bind (binder, senv, p, _) ->
          PhysMemo.memo tbl phi () () (fun () -> mk_bind binder senv (go p))
      | LetRec _ | LetFormula _ -> map_atom ~f phi
    in
    go phi

  let map_atom_polarity ~f =
    fold
      ~f:
        (object
           method fatom atom polarity = f polarity atom
           method fnot p1 polarity = mk_neg (p1 @@ not polarity)
           method fand p1 p2 polarity = mk_and (p1 polarity) (p2 polarity)
           method for_ p1 p2 polarity = mk_or (p1 polarity) (p2 polarity)

           method fimply p1 p2 polarity =
             mk_imply (p1 @@ not polarity) (p2 polarity)

           method fiff _p1 _p2 _polarity = failwith "not supported"
           method fxor _p1 _p2 _polarity = failwith "not supported"

           method fbind binder senv p1 polarity =
             mk_bind binder senv (p1 polarity)

           method fletrec funcs p1 polarity =
             mk_letrec (map_funcs funcs ~f:(fun f -> f polarity)) (p1 polarity)

           method flet tvar sort def body polarity =
             mk_let_formula tvar sort
               (Term.map_atom_polarity ~f def polarity)
               (body polarity)
        end)

  let iter_atom ~f phi =
    ignore
    @@ map_atom phi ~f:(fun atm ->
        f atm;
        Formula.mk_atom atm);
    ()

  (** Printing *)

  (* The reference printer: bottom-up, each subformula's string pasted into
     its parent's.  [str_of] below prints the same text in one buffer; this
     one is kept as the specification it is checked against
     ([COAR_STROF_CHECK]) and is still what a [LetRec] or [LetFormula] node is
     printed by. *)
  let str_of_reference ?(priority = Priority.lowest) ?(c_style = false) =
    let rec aux ?(priority = Priority.lowest) ~next = function
      | Atom (atom, _) -> next @@ Atom.str_of ~priority ~c_style atom
      | UnaryOp (Not, phi, _) ->
          aux ~priority:(Priority.fun_app + 1 (*ToDo*)) phi ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.fun_app
              @@ sprintf "%s %s" (if c_style then "!" else "not") s)
      | BinaryOp (And, phi1, phi2, _) ->
          aux ~priority:Priority.binary_and phi1 ~next:(fun s1 ->
              aux ~priority:Priority.binary_and phi2 ~next:(fun s2 ->
                  next
                  @@ Priority.add_paren priority Priority.binary_and
                  @@ sprintf "%s %s %s" s1 (if c_style then "&&" else "/\\") s2))
      | BinaryOp (Or, phi1, phi2, _) ->
          aux ~priority:Priority.binary_or phi1 ~next:(fun s1 ->
              aux ~priority:Priority.binary_or phi2 ~next:(fun s2 ->
                  next
                  @@ Priority.add_paren priority Priority.binary_or
                  @@ sprintf "%s %s %s" s1 (if c_style then "||" else "\\/") s2))
      | BinaryOp (Imply, phi1, phi2, _) ->
          aux phi1 ~priority:Priority.binary_and ~next:(fun s1 ->
              aux phi2 ~priority:Priority.imply_iff_xor ~next:(fun s2 ->
                  next
                  @@ Priority.add_paren priority Priority.imply_iff_xor
                  @@ sprintf "%s => %s" s1 s2))
      | BinaryOp (Iff, phi1, phi2, _) ->
          aux phi1 ~priority:Priority.imply_iff_xor ~next:(fun s1 ->
              aux phi2 ~priority:Priority.imply_iff_xor ~next:(fun s2 ->
                  next
                  @@ Priority.add_paren priority Priority.imply_iff_xor
                  @@ sprintf "%s <=> %s" s1 s2))
      | BinaryOp (Xor, phi1, phi2, _) ->
          aux phi1 ~priority:Priority.imply_iff_xor ~next:(fun s1 ->
              aux phi2 ~priority:Priority.imply_iff_xor ~next:(fun s2 ->
                  next
                  @@ Priority.add_paren priority Priority.imply_iff_xor
                  @@ sprintf "%s xor %s" s1 s2))
      | Bind (Forall, params, phi, _) ->
          aux phi ~priority:Priority.let_forall_exists ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.let_forall_exists
              @@ sprintf "forall %s. %s"
                   (str_of_sort_env_list Term.str_of_sort params)
                   s)
      | Bind (Exists, params, phi, _) ->
          aux phi ~priority:Priority.let_forall_exists ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.let_forall_exists
              @@ sprintf "exists %s. %s"
                   (str_of_sort_env_list Term.str_of_sort params)
                   s)
      | Bind (Random r, params, phi, _) ->
          aux phi ~priority:Priority.let_forall_exists ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.let_forall_exists
              @@ sprintf "%s %s. %s" (Rand.str_of r)
                   (str_of_sort_env_list Term.str_of_sort params)
                   s)
      | LetRec (funcs, body, _) ->
          aux body ~priority:Priority.let_forall_exists ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.let_forall_exists
              @@ sprintf "let rec %s in %s"
                   (String.concat_map_list ~sep:" and " funcs ~f:(fun def ->
                        let var_names =
                          if List.is_empty def.args then [ "()" ]
                          else List.map def.args ~f:(fst >> Ident.name_of_tvar)
                        in
                        aux def.body ~priority:Priority.lowest ~next:(fun s ->
                            sprintf "%s %s =%s %s"
                              (Ident.name_of_pvar def.name)
                              (String.concat ~sep:" " var_names)
                              (Predicate.str_of_fop def.kind)
                              s)))
                   s)
      | LetFormula (var, sort, def, phi, _) ->
          aux phi ~priority:Priority.let_forall_exists ~next:(fun s ->
              next
              @@ Priority.add_paren priority Priority.let_forall_exists
              @@ sprintf "letf %s:%s = %s in %s" (Ident.name_of_tvar var)
                   (Term.short_name_of_sort sort)
                   (Term.str_of ~c_style def) s)
    in
    aux ~priority ~next:Fn.id

  (* [str_of_body phi] is [str_of_reference phi], character for character,
     written left to right into one buffer.  [str_of_reference] builds every
     subformula's string and pastes it into its parent's, so a connective at
     depth [d] copies its text [d] times: quadratic in the nesting, and each
     copy of more than a few kilobytes is a major-heap allocation that drives
     the major collector.  Here each piece is written once.  The work list
     keeps the recursion off the call stack, as the continuation-passing
     reference does.  Parentheses are added exactly where
     [Priority.add_paren] adds them (outer priority above the connective's);
     an atom is printed by [Atom.str_of] and a [LetRec] or [LetFormula] node
     by [str_of_reference] itself, at the priority its position gives it. *)
  type str_item = Text of string | Sub of int * t

  let str_of_body ?(priority = Priority.lowest) ?(c_style = false) phi =
    let buf = Buffer.create 256 in
    let stack = ref [ Sub (priority, phi) ] in
    let push items = stack := items @ !stack in
    let paren outer inner items =
      if outer > inner then push ((Text "(" :: items) @ [ Text ")" ])
      else push items
    in
    let binary outer inner p1 op p2 phi1 phi2 =
      paren outer inner [ Sub (p1, phi1); Text op; Sub (p2, phi2) ]
    in
    let bind outer head params body =
      paren outer Priority.let_forall_exists
        [
          Text
            (sprintf "%s %s. " head
               (str_of_sort_env_list Term.str_of_sort params));
          Sub (Priority.let_forall_exists, body);
        ]
    in
    let rec loop () =
      match !stack with
      | [] -> ()
      | item :: rest ->
          stack := rest;
          (match item with
          | Text s -> Buffer.add_string buf s
          | Sub (pr, f) -> (
              match f with
              | Atom (atom, _) ->
                  Buffer.add_string buf (Atom.str_of ~priority:pr ~c_style atom)
              | UnaryOp (Not, phi1, _) ->
                  paren pr Priority.fun_app
                    [
                      Text (if c_style then "! " else "not ");
                      Sub (Priority.fun_app + 1, phi1);
                    ]
              | BinaryOp (And, phi1, phi2, _) ->
                  binary pr Priority.binary_and Priority.binary_and
                    (if c_style then " && " else " /\\ ")
                    Priority.binary_and phi1 phi2
              | BinaryOp (Or, phi1, phi2, _) ->
                  binary pr Priority.binary_or Priority.binary_or
                    (if c_style then " || " else " \\/ ")
                    Priority.binary_or phi1 phi2
              | BinaryOp (Imply, phi1, phi2, _) ->
                  binary pr Priority.imply_iff_xor Priority.binary_and " => "
                    Priority.imply_iff_xor phi1 phi2
              | BinaryOp (Iff, phi1, phi2, _) ->
                  binary pr Priority.imply_iff_xor Priority.imply_iff_xor
                    " <=> " Priority.imply_iff_xor phi1 phi2
              | BinaryOp (Xor, phi1, phi2, _) ->
                  binary pr Priority.imply_iff_xor Priority.imply_iff_xor
                    " xor " Priority.imply_iff_xor phi1 phi2
              | Bind (Forall, params, body, _) -> bind pr "forall" params body
              | Bind (Exists, params, body, _) -> bind pr "exists" params body
              | Bind (Random r, params, body, _) ->
                  bind pr (Rand.str_of r) params body
              | LetRec _ | LetFormula _ ->
                  Buffer.add_string buf
                    (str_of_reference ~priority:pr ~c_style f)));
          loop ()
    in
    loop ();
    Buffer.contents buf

  (* [COAR_STROF_PROF] (instrument, read once at start-up): each outermost
     call of [str_of] in a domain is timed as the phase [str_of] of the phase
     report, so that the printing (and the major-heap work its string
     allocations start) is attributed to the phase that asked for it.  The
     result is the same either way, and with the variable unset [str_of] costs
     one test of a constant. *)
  let strof_prof = Option.is_some (Stdlib.Sys.getenv_opt "COAR_STROF_PROF")
  let strof_depth = Stdlib.Domain.DLS.new_key (fun () -> ref 0)

  (* [COAR_STROF_CHECK] (self-check, read once at start-up): the contract of
     [str_of_body] is that its text is identical to [str_of_reference]'s for
     every formula, priority and [c_style].  With the variable set, every call
     of [str_of] also prints with [str_of_reference] and the process exits
     with status 97 at the first difference, after writing the first differing
     position and both texts around it to stderr.  Unset, it costs one test of
     a constant. *)
  let strof_check = Option.is_some (Stdlib.Sys.getenv_opt "COAR_STROF_CHECK")

  let str_of_checked ?priority ?c_style phi =
    let s = str_of_body ?priority ?c_style phi in
    (if strof_check then
       let r = str_of_reference ?priority ?c_style phi in
       if not (String.equal s r) then (
         let n = min (String.length s) (String.length r) in
         let rec first i = if i < n && Char.equal s.[i] r.[i] then first (i + 1) else i in
         let i = first 0 in
         let cut x = String.sub x ~pos:(max 0 (i - 80)) ~len:(min 240 (String.length x - max 0 (i - 80))) in
         eprintf "[strof-check] DIFFER at %d (lengths %d/%d)\nnew: %s\nref: %s\n%!" i
           (String.length s) (String.length r) (cut s) (cut r);
         Common.ProcessExit.exit 97));
    s

  let str_of ?priority ?c_style phi =
    if not strof_prof then str_of_checked ?priority ?c_style phi
    else
      let d = Stdlib.Domain.DLS.get strof_depth in
      if !d > 0 then str_of_checked ?priority ?c_style phi
      else (
        incr d;
        Exn.protect
          ~finally:(fun () -> decr d)
          ~f:(fun () ->
            Common.PhaseTime.with_phase "str_of" (fun () ->
                str_of_checked ?priority ?c_style phi)))

  (* A rendering of [phi] cut at about [max_chars] characters, for traces of
     formulas too large to print whole.  It is written left to right into a
     buffer and stopped once the buffer is full, so its cost is bounded by
     the prefix printed and not by the formula ([str_of] builds every
     subformula's string bottom-up, and on a formula of half a million nodes
     the concatenations took over ten seconds per line).  Every binary
     connective is parenthesised; an atom or a let-definition larger than
     [max_atom_nodes] nodes is shown by its size. *)
  let str_of_prefix ?(max_chars = 2000) ?(max_atom_nodes = 200) phi =
    let buf = Buffer.create (max_chars + 64) in
    let exception Full in
    let add s =
      Buffer.add_string buf s;
      if Buffer.length buf >= max_chars then raise Full
    in
    let rec go = function
      | Atom (atom, _) ->
          let n = Atom.ast_size atom in
          add
            (if n > max_atom_nodes then sprintf "<atom of size %d>" n
             else Atom.str_of ~priority:Priority.lowest atom)
      | UnaryOp (Not, phi, _) ->
          add "not (";
          go phi;
          add ")"
      | BinaryOp (op, phi1, phi2, _) ->
          add "(";
          go phi1;
          add
            (match op with
            | And -> " /\\ "
            | Or -> " \\/ "
            | Imply -> " => "
            | Iff -> " <=> "
            | Xor -> " xor ");
          go phi2;
          add ")"
      | Bind (binder, params, phi, _) ->
          add
            (sprintf "%s %s. ("
               (match binder with
               | Forall -> "forall"
               | Exists -> "exists"
               | Random r -> Rand.str_of r)
               (str_of_sort_env_list Term.str_of_sort params));
          go phi;
          add ")"
      | LetRec (_, body, _) ->
          add "let rec ... in (";
          go body;
          add ")"
      | LetFormula (var, sort, def, phi, _) ->
          let n = Term.ast_size def in
          add
            (sprintf "letf %s:%s = %s in (" (Ident.name_of_tvar var)
               (Term.short_name_of_sort sort)
               (if n > max_atom_nodes then sprintf "<term of size %d>" n
                else Term.str_of def));
          go phi;
          add ")"
    in
    match go phi with
    | () -> Buffer.contents buf
    | exception Full -> String.prefix (Buffer.contents buf) max_chars ^ " ..."

  (** Observation *)

  let is_atom = function Atom (_, _) -> true | _ -> false
  let is_true = function Atom (Atom.True _, _) -> true | _ -> false
  let is_false = function Atom (Atom.False _, _) -> true | _ -> false

  let is_eq = function
    | Atom (Atom.App (Predicate.Psym T_bool.Eq, [ _t1; _t2 ], _), _) -> true
    | _ -> false

  let is_unop = function UnaryOp (_, _, _) -> true | _ -> false
  let is_neg = function UnaryOp (Not, _, _) -> true | _ -> false
  let is_binop = function BinaryOp (_, _, _, _) -> true | _ -> false
  let is_and = function BinaryOp (And, _, _, _) -> true | _ -> false
  let is_or = function BinaryOp (Or, _, _, _) -> true | _ -> false
  let is_imply = function BinaryOp (Imply, _, _, _) -> true | _ -> false
  let is_iff = function BinaryOp (Iff, _, _, _) -> true | _ -> false
  let is_xor = function BinaryOp (Xor, _, _, _) -> true | _ -> false
  let is_bind = function Bind (_, _, _, _) -> true | _ -> false
  let is_forall = function Bind (Forall, _, _, _) -> true | _ -> false
  let is_exists = function Bind (Exists, _, _, _) -> true | _ -> false
  let is_random = function Random _ -> true | _ -> false
  let is_letrec = function LetRec _ -> true | _ -> false
  let is_let_formula = function LetFormula _ -> true | _ -> false

  let is_let_free =
    fold
      ~f:
        (object
           method fatom atom = Atom.is_let_free atom
           method fnot r1 = r1
           method fand r1 r2 = r1 && r2
           method for_ r1 r2 = r1 && r2
           method fimply r1 r2 = r1 && r2
           method fiff r1 r2 = r1 && r2
           method fxor r1 r2 = r1 && r2
           method fbind binder _senv r1 =
             r1 &&
             match binder with
             | Random rand -> List.for_all (Rand.terms_of rand) ~f:Term.is_let_free
             | _ -> true
           method fletrec _funcs _r1 = false
           method flet _tvar _sort _def _body = false
        end)

  let is_quantifier_free_tree =
    fold
      ~f:
        (object
           method fatom atom = Atom.is_quantifier_free atom
           method fnot r1 = r1
           method fand r1 r2 = r1 && r2
           method for_ r1 r2 = r1 && r2
           method fimply r1 r2 = r1 && r2
           method fiff r1 r2 = r1 && r2
           method fxor r1 r2 = r1 && r2
           method fbind _ _senv _r1 = false

           method fletrec funcs r1 =
             List.for_all funcs ~f:(fun def -> def.body) && r1

           method flet _tvar _sort def r1 = Term.is_quantifier_free def && r1
        end)

  (* in a scope of [with_shared_quantifier_free], each node answered once;
     the cases are the fold's *)
  let rec is_quantifier_free phi =
    match Stdlib.Domain.DLS.get qf_scope with
    | None -> is_quantifier_free_tree phi
    | Some (_, tf) -> (
        match phi with
        | Atom (atom, _) -> Atom.is_quantifier_free atom
        | _ ->
            PhysMemo.memo tf phi () () (fun () ->
                match phi with
                | Atom (atom, _) -> Atom.is_quantifier_free atom
                | UnaryOp (_, p, _) -> is_quantifier_free p
                | BinaryOp (_, p1, p2, _) ->
                    let r1 = is_quantifier_free p1 in
                    is_quantifier_free p2 && r1
                | Bind _ -> false
                | LetRec (funcs, p, _) ->
                    let bodies =
                      List.map funcs ~f:(fun def -> is_quantifier_free def.body)
                    in
                    let r1 = is_quantifier_free p in
                    List.for_all bodies ~f:Fn.id && r1
                | LetFormula (_, _, def, body, _) ->
                    let r1 = is_quantifier_free body in
                    Term.is_quantifier_free def && r1))

  let is_fun_quantifier_free =
    fold
      ~f:
        (object
           method fatom atom = Atom.is_fun_quantifier_free atom
           method fnot r1 = r1
           method fand r1 r2 = r1 && r2
           method for_ r1 r2 = r1 && r2
           method fimply r1 r2 = r1 && r2
           method fiff r1 r2 = r1 && r2
           method fxor r1 r2 = r1 && r2

           method fbind binder senv r1 =
             r1 && List.for_all senv ~f:(snd >> Sort.is_arrow >> not)
             && (match binder with
                | Random rand ->
                    List.for_all (Rand.terms_of rand)
                      ~f:Term.is_fun_quantifier_free
                | _ -> true)

           method fletrec funcs r1 =
             List.for_all funcs ~f:(fun def -> def.body) && r1

           method flet _tvar _sort def r1 =
             Term.is_fun_quantifier_free def && r1
        end)

  (* A random distribution has outer scope; drawn names bind only its body.
     Keep payload collection outside any removal of those names. *)
  let binder_terms = function Random rand -> Rand.terms_of rand | _ -> []

  let map_binder_terms binder ~f =
    match binder with
    | Random (Rand.Uniform (a, b)) -> Random (Rand.mk_uniform (f a) (f b))
    | Random (Rand.Gauss (a, b)) -> Random (Rand.mk_gauss (f a) (f b))
    | Random (Rand.IntUniform (a, b)) -> Random (Rand.mk_int_uniform (f a) (f b))
    | binder -> binder

  let tvs_of_tree =
    fold
      ~f:
        (object
           method fatom atom = Atom.tvs_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2

           method fbind binder senv r1 =
             Set.Poly.union_list
               (Set.diff r1 (Set.Poly.of_list @@ List.map senv ~f:fst)
                :: List.map (binder_terms binder) ~f:Term.tvs_of)

           method fletrec funcs r1 =
             (* Local predicate names belong to pvs_of. Subtracting them
                here hides independent raw variables with the same spelling. *)
             Set.Poly.union_list
             @@ r1
                :: List.map funcs ~f:(fun def ->
                    Set.diff def.body
                      (Set.Poly.of_list @@ List.map ~f:fst def.args))

           method flet x _ def r1 =
             Set.union (Term.tvs_of def) (Set.remove r1 x)
        end)

  (* [tvs_of_tree] with a node met again by physical identity answered from a
     table that lives for this call; each case computes what [Term.tvs_of],
     [Atom.tvs_of] and [tvs_of_tree] compute at that node (see
     [with_shared_tvs]) *)
  let tvs_of_shared phi =
    let module PT = Stdlib.Hashtbl.Make (struct
      type t = Term.t

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    let module PF = Stdlib.Hashtbl.Make (struct
      type nonrec t = t

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    (* made at the first node with children: most calls are on an atom or a
       small formula, for which making the tables would be the whole cost *)
    let seen_terms = lazy (PT.create 64)
    and seen_formulas = lazy (PF.create 64) in
    let rec term (t : Term.t) =
      match t with
      | Var (tvar, _, _) -> Set.Poly.singleton tvar
      | FunApp (_, [], _) -> term_node t
      | _ -> (
          match PT.find_opt (Lazy.force seen_terms) t with
          | Some r -> r
          | None ->
              let r = term_node t in
              PT.replace (Lazy.force seen_terms) t r;
              r)
    and term_node (t : Term.t) =
      match t with
      | Var (tvar, _, _) -> Set.Poly.singleton tvar
      | FunApp (fsym, args, _) -> (
          let args = List.map args ~f:term in
          Set.Poly.union_list
          @@
          match fsym with
          | FVar (tvar, _, _)
            when not @@ is_defined_fvar tvar ->
              Set.Poly.singleton tvar :: args
          | T_bool.Formula phi -> formula phi :: args
          | T_array.ALambda ((x, _), _) ->
              List.map args ~f:(Fn.flip Set.remove x)
          | _ -> args)
      | LetTerm (tvar, _, def, body, _) ->
          Set.union (term def) (Set.remove (term body) tvar)
    and atom = function
      | Atom.True _ | Atom.False _ -> Set.Poly.empty
      | Atom.App (pred, args, _) ->
          Set.Poly.union_list (Predicate.tvs_of pred :: List.map args ~f:term)
    and formula phi =
      match phi with
      | Atom (a, _) -> atom a
      | _ -> (
          match PF.find_opt (Lazy.force seen_formulas) phi with
          | Some r -> r
          | None ->
              let r = formula_node phi in
              PF.replace (Lazy.force seen_formulas) phi r;
              r)
    and formula_node = function
      | Atom (a, _) -> atom a
      | UnaryOp (Not, phi, _) -> formula phi
      | BinaryOp (_, phi1, phi2, _) ->
          let r1 = formula phi1 in
          Set.union r1 (formula phi2)
      | Bind (binder, senv, phi, _) ->
          let r1 = formula phi in
          Set.Poly.union_list
            (Set.diff r1 (Set.Poly.of_list @@ List.map senv ~f:fst)
            :: List.map (binder_terms binder) ~f:term)
      | LetRec (funcs, phi, _) ->
          let bodies = map_funcs ~f:formula funcs in
          let r1 = formula phi in
          Set.Poly.union_list
          @@ r1
             :: List.map bodies ~f:(fun def ->
                 Set.diff def.body (Set.Poly.of_list @@ List.map ~f:fst def.args))
      | LetFormula (x, _, def, body, _) ->
          let r1 = formula body in
          Set.union (term def) (Set.remove r1 x)
    in
    formula phi

  (* with COAR_SHARE_CHECK set (a check, not a pass), a call in the scope
     also computes [tvs_of_tree] and prints "[share-check] tvs-of DIFF" when
     the two sets differ; agreement prints nothing (calls are many) *)
  let tvs_of phi =
    if Stdlib.Domain.DLS.get tvs_shared then (
      let r = tvs_of_shared phi in
      if share_check && not (Set.equal r (tvs_of_tree phi)) then
        Stdlib.Printf.eprintf "[share-check] tvs-of DIFF\n%!";
      r)
    else tvs_of_tree phi

  (* Free Predicate.Var signatures, before projecting to names. A scalar Bool
     binder binds its nullary alias only; an Arrow-to-Bool binder and a local
     predicate declaration bind only their complete argument signature. Raw
     term variables and FVar heads are deliberately outside this observation.
     No existing pvs_of API is called inside the traversal.
     The free signatures of a node depend on the node alone (the masks are
     applied on the way up), so a node met again, by physical identity, is
     answered from a table that lives for this call: the walk is linear in
     the distinct nodes of a value whose subterms are shared, where the walk
     without the table is linear in its size as a tree -- a bit-vector reading
     that inlines helper calls shares every operand, and one such value took
     over a minute.  Only nodes with children are remembered. *)
  let predicate_signatures_of_term value =
    let module PT = Stdlib.Hashtbl.Make (struct
      type t = Term.t

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    let module PF = Stdlib.Hashtbl.Make (struct
      type nonrec t = t

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    (* made at the first node with children: most calls are on a variable or
       a constant, for which making two tables would be the whole cost *)
    let seen_terms = lazy (PT.create 64)
    and seen_formulas = lazy (PF.create 64) in
    let signature_of_param (x, sort) =
      if Term.is_bool_sort sort then Some (Ident.tvar_to_pvar x, [])
      else if Sort.is_arrow sort && Term.is_bool_sort (Sort.ret_of sort) then
        Some (Ident.tvar_to_pvar x, Sort.args_of sort)
      else None
    in
    let mask_params signatures params =
      List.fold params ~init:signatures ~f:(fun signatures param ->
        match signature_of_param param with
        | Some signature -> Set.remove signatures signature
        | None -> signatures)
    in
    let mask_defs signatures defs =
      List.fold defs ~init:signatures ~f:(fun signatures def ->
        Set.remove signatures (def.name, List.map def.args ~f:snd))
    in
    (* [union r1 r2] is [Set.union r1 r2], returning one of the two
       arguments itself when it already holds the other: the free signatures
       of a node are mostly those of one child, and a fresh union per node,
       kept in the tables below until the call returns, held several
       gigabytes on a formula of a few million nodes (as much as the formula
       itself) *)
    let union r1 r2 =
      if Set.is_empty r2 || phys_equal r1 r2 then r1
      else if Set.is_empty r1 then r2
      else if Set.is_subset r2 ~of_:r1 then r1
      else if Set.is_subset r1 ~of_:r2 then r2
      else Set.union r1 r2
    in
    let rec term t =
      match t with
      | Term.Var _ | Term.FunApp (_, [], _) -> term_node t
      | _ -> (
          match PT.find_opt (Lazy.force seen_terms) t with
          | Some signatures -> signatures
          | None ->
              let signatures = term_node t in
              PT.replace (Lazy.force seen_terms) t signatures;
              signatures)
    and term_node = function
      | Term.Var _ -> Set.Poly.empty
      | Term.FunApp (T_bool.Formula phi, args, _) ->
          union (formula phi) (terms args)
      | Term.FunApp (T_array.ALambda ((x, sort), _), args, _) ->
          mask_params (terms args) [x, sort]
      | Term.FunApp (_, args, _) -> terms args
      | Term.LetTerm (x, sort, def, body, _) ->
          union (term def) (mask_params (term body) [x, sort])
    and terms ts = List.fold ts ~init:Set.Poly.empty ~f:(fun acc t -> union acc (term t))
    and formula phi =
      match phi with
      | Atom _ -> formula_node phi
      | _ -> (
          match PF.find_opt (Lazy.force seen_formulas) phi with
          | Some signatures -> signatures
          | None ->
              let signatures = formula_node phi in
              PF.replace (Lazy.force seen_formulas) phi signatures;
              signatures)
    and formula_node = function
      | Atom (atm, _) -> atom atm
      | UnaryOp (_, phi, _) -> formula phi
      | BinaryOp (_, left, right, _) -> union (formula left) (formula right)
      | Bind (binder, params, phi, _) ->
          union (mask_params (formula phi) params)
            (terms (binder_terms binder))
      | LetFormula (x, sort, def, phi, _) ->
          union (term def) (mask_params (formula phi) [x, sort])
      | LetRec (defs, phi, _) ->
          mask_defs
            (List.fold defs ~init:(formula phi) ~f:(fun acc def ->
                  union acc (mask_params (formula def.body) def.args)))
            defs
    and atom = function
      | Atom.App (pred, args, _) -> union (predicate pred) (terms args)
      | Atom.True _ | Atom.False _ -> Set.Poly.empty
    and predicate = function
      | Predicate.Var (p, sorts) -> Set.Poly.singleton (p, sorts)
      | Predicate.Psym _ -> Set.Poly.empty
      | Predicate.Fixpoint def ->
          mask_defs (mask_params (formula def.body) def.args) [def]
    in
    term value

  let pvs_of_plain phi =
    Set.Poly.map ~f:fst
      (predicate_signatures_of_term
         (Term.mk_fsym_app (T_bool.Formula phi) []))

  (* in a scope of [with_shared_pvs], answered once per formula *)
  let pvs_of phi =
    match Stdlib.Domain.DLS.get pvs_scope with
    | None -> pvs_of_plain phi
    | Some tbl -> PhysMemo.memo tbl phi () () (fun () -> pvs_of_plain phi)

  let fvs_of phi =
    Set.union (tvs_of phi)
    @@ Set.Poly.map ~f:Ident.pvar_to_tvar
    (*ToDo*) @@ pvs_of phi

  let is_ground phi = Set.is_empty @@ fvs_of phi

  let svs_of =
    fold
      ~f:
        (object
           method fatom atom = Atom.svs_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2

           method fbind binder senv r1 =
             Set.Poly.union_list
               (r1
                :: (Set.Poly.of_list
                   @@ List.filter_map ~f:(function
                     | Sort.SVar svar -> Some svar
                     | _ -> None)
                   @@ List.map ~f:snd senv)
                :: List.map (binder_terms binder) ~f:Term.svs_of)

           method fletrec funcs r1 =
             Set.Poly.union_list
             @@ r1
                :: List.map funcs ~f:(fun def ->
                    Set.union
                      (Set.Poly.of_list
                      @@ List.filter_map ~f:(function
                        | Sort.SVar svar -> Some svar
                        | _ -> None)
                      @@ List.map ~f:snd def.args)
                      def.body)

           method flet _ sort def r1 =
             Set.Poly.union_list
               [
                 Term.svs_of def;
                 r1;
                 (match sort with
                 | Sort.SVar svar -> Set.Poly.singleton svar
                 | _ -> Set.Poly.empty);
               ]
        end)

  let term_sort_env_of ?keep ?(bvs = Set.Poly.empty) phi =
    (* One walk with an accumulator, as [Term.term_sort_env_of]: [bound] holds
       the pairs an enclosing binder takes out of its body's result (a
       quantifier's [senv], a recursive definition's arguments, a [let]'s
       variable), [bvs] the variables a [let] above has bound.  The result is
       the set the fold over the formula computed -- unions everywhere, and a
       binder's removal applied to exactly the pairs found below it -- and
       live memory is the result and the recursion's depth, where the fold
       built one closure per node of the formula's tree before applying any
       (a formula whose subformulas are physically shared, as a weakest
       precondition's substitutions make them, paid for each occurrence). *)
    let add bound acc p = if Set.mem bound p then acc else Set.add acc p in
    let union bound acc s =
      if Set.is_empty bound then Set.union acc s
      else Set.fold s ~init:acc ~f:(add bound)
    in
    let rec go bvs bound acc = function
      | Atom (atom, _) -> union bound acc (Atom.term_sort_env_of ?keep ~bvs atom)
      | UnaryOp (Not, phi, _) -> go bvs bound acc phi
      | BinaryOp ((And | Or | Imply | Iff | Xor), phi1, phi2, _) ->
          go bvs bound (go bvs bound acc phi1) phi2
      | Bind (binder, senv, phi, _) ->
          let acc =
            List.fold (binder_terms binder) ~init:acc ~f:(fun acc t ->
                union bound acc (Term.term_sort_env_of ?keep ~bvs t))
          in
          go bvs (Set.union bound (Set.Poly.of_list senv)) acc phi
      | LetRec (funcs, phi, _) ->
          List.fold funcs ~init:(go bvs bound acc phi) ~f:(fun acc def ->
              go bvs (Set.union bound (Set.Poly.of_list def.args)) acc def.body)
      | LetFormula (tvar, sort, def, body, _) ->
          (* the definition is outside [tvar]'s scope, so a [tvar] free in
             it stays; the body is read with [tvar] bound *)
          let acc = union bound acc (Term.term_sort_env_of ?keep ~bvs def) in
          go (Set.add bvs tvar) (Set.add bound (tvar, sort)) acc body
    in
    go bvs Set.Poly.empty Set.Poly.empty phi

  let pred_sort_env_of ?(bpvs = Set.Poly.empty) phi =
    fold
      ~f:
        (object
           method fatom atom bpvs = Atom.pred_sort_env_of ~bpvs atom
           method fnot r1 bpvs = r1 bpvs
           method fand r1 r2 bpvs = Set.union (r1 bpvs) (r2 bpvs)
           method for_ r1 r2 bpvs = Set.union (r1 bpvs) (r2 bpvs)
           method fimply r1 r2 bpvs = Set.union (r1 bpvs) (r2 bpvs)
           method fiff r1 r2 bpvs = Set.union (r1 bpvs) (r2 bpvs)
           method fxor r1 r2 bpvs = Set.union (r1 bpvs) (r2 bpvs)
           method fbind binder _ r1 bpvs =
             Set.Poly.union_list
               (r1 bpvs :: List.map (binder_terms binder)
                  ~f:(Term.pred_sort_env_of ~bpvs))

           method fletrec funcs r1 bpvs =
             let bpvs =
               Set.union bpvs @@ Set.Poly.of_list
               @@ List.map funcs ~f:(fun def -> def.name)
             in
             Set.Poly.union_list
               (r1 bpvs :: List.map funcs ~f:(fun def -> def.body bpvs))

           method flet _ _ def body bpvs =
             Set.union (Term.pred_sort_env_of ~bpvs def) (body bpvs)
        end)
      phi bpvs

  let sort_env_of ?(bpvs = Set.Poly.empty) phi =
    Set.union (term_sort_env_of phi)
      (Term.pred_to_sort_env @@ pred_sort_env_of ~bpvs phi)

  let rec implies_of = function
    | BinaryOp (Imply, phi1, phi2, _) ->
        Set.Poly.map (implies_of phi2) ~f:(fun (lhss, rhs) ->
            (Set.add lhss phi1, rhs))
    | BinaryOp (And, phi1, phi2, _) ->
        Set.union (implies_of phi1) (implies_of phi2)
    | phi -> Set.Poly.singleton (Set.Poly.empty, phi)

  let rec conjuncts_of = function
    | BinaryOp (And, phi1, phi2, _) ->
        Set.union (conjuncts_of phi1) (conjuncts_of phi2)
    | phi -> Set.Poly.singleton phi

  (* Built onto an accumulator: a chain nested to the left, as [and_of] and
     [or_of] build it, made the appending form quadratic in its length. *)
  let conjuncts_list_of phi =
    let rec go phi acc =
      match phi with
      | BinaryOp (And, phi1, phi2, _) -> go phi1 (go phi2 acc)
      | phi -> phi :: acc
    in
    go phi []

  let rec disjuncts_of = function
    | BinaryOp (Or, phi1, phi2, _) ->
        Set.union (disjuncts_of phi1) (disjuncts_of phi2)
    | phi -> Set.Poly.singleton phi

  let disjuncts_list_of phi =
    let rec go phi acc =
      match phi with
      | BinaryOp (Or, phi1, phi2, _) -> go phi1 (go phi2 acc)
      | phi -> phi :: acc
    in
    go phi []

  let funsyms_of =
    fold
      ~f:
        (object
           method fatom atom = Atom.funsyms_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2
           method fbind binder _ r1 =
             Set.Poly.union_list
               (r1 :: List.map (binder_terms binder) ~f:Term.funsyms_of)
           method fletrec _funcs _r1 = failwith "not implemented"
           method flet _ _ def r1 = Set.union (Term.funsyms_of def) r1
        end)

  let predsyms_of =
    fold
      ~f:
        (object
           method fatom atom = Atom.predsyms_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2
           method fbind binder _ r1 =
             Set.Poly.union_list
               (r1 :: List.map (binder_terms binder) ~f:Term.predsyms_of)
           method fletrec _funcs _r1 = failwith "not implemented"
           method flet _ _ def r1 = Set.union (Term.predsyms_of def) r1
        end)

  let rec pathexps_of ?(bvs = Set.Poly.empty) = function
    | Atom (atom, _) -> Atom.pathexps_of ~bvs atom
    | UnaryOp (_, phi, _) -> pathexps_of ~bvs phi
    | BinaryOp (_, phi1, phi2, _) ->
        Set.union (pathexps_of ~bvs phi1) (pathexps_of ~bvs phi2)
    | Bind (binder, senv, phi, _) ->
        Set.Poly.union_list
          (pathexps_of
             ~bvs:(Set.union bvs (Set.Poly.of_list @@ List.map ~f:fst senv)) phi
           :: List.map (binder_terms binder) ~f:(Term.pathexps_of ~bvs))
    | LetRec (funcs, phi, _) ->
        Set.Poly.union_list
        @@ pathexps_of ~bvs phi
           :: List.map funcs ~f:(fun def ->
               let bvs =
                 Set.union bvs (Set.Poly.of_list @@ List.map ~f:fst def.args)
               in
               pathexps_of ~bvs def.body)
    | LetFormula (var, _, def, body, _) ->
        Set.union
          (Term.pathexps_of ~bvs def)
          (pathexps_of ~bvs:(Set.add bvs var) body)

  (* Total over every constructor of this type on purpose.  It used to cover
     only atoms, negation and the binary connectives and raise on the rest, so a
     formula with a quantifier or a [let] in it killed the process from whichever
     of the five callers happened to reach it -- one of them the canonicalisation
     every example atom goes through, which is on the solving path and turned a
     benchmark that used to run out its budget into a four-second crash.  A
     binder contributes the terms of its body: the bound variables are not
     subtracted, because each caller here either asks a yes/no question about the
     shapes present or wants a deterministic set to order names by, and neither
     is served by pretending the body has no terms in it. *)
  let rec terms_of = function
    | Atom (atom, _) -> Atom.terms_of atom
    | UnaryOp (_, phi, _) -> terms_of phi
    | BinaryOp (_, p1, p2, _) -> Set.union (terms_of p1) (terms_of p2)
    | Bind (binder, _, phi, _) ->
        Set.union (terms_of phi) (Set.Poly.of_list @@ binder_terms binder)
    | LetRec (funcs, phi, _) ->
        Set.Poly.union_list
        @@ (terms_of phi :: List.map funcs ~f:(fun def -> terms_of def.body))
    | LetFormula (_, _, def, body, _) -> Set.add (terms_of body) def

  (* Total over all six constructors.  What it collects is the applications of
     FUNCTION variables -- a synthesis template's holes -- and the three binding
     constructors bind ordinary term variables and predicate names, never a
     function variable, so descending into a body without subtracting anything
     is exact rather than an over-approximation.  This covered the atom, the
     negation and the binary connectives and ended in a failwith, which is an
     uncaught Failure on any candidate carrying a quantifier or a let: three
     shipped benchmarks end that way at the template's hole map. *)
  let rec fvar_apps_of = function
    | Atom (atom, _) -> Atom.fvar_apps_of atom
    | UnaryOp (_, phi, _) -> fvar_apps_of phi
    | BinaryOp (_, p1, p2, _) -> Set.union (fvar_apps_of p1) (fvar_apps_of p2)
    | Bind (binder, _, phi, _) ->
        Set.Poly.union_list
          (fvar_apps_of phi
           :: List.map (binder_terms binder) ~f:Term.fvar_apps_of)
    | LetRec (funcs, phi, _) ->
        Set.Poly.union_list
        @@ (fvar_apps_of phi :: List.map funcs ~f:(fun def -> fvar_apps_of def.body))
    | LetFormula (_, _, def, body, _) ->
        Set.union (Term.fvar_apps_of def) (fvar_apps_of body)

  let rec filtered_terms_of ~f = function
    | Atom (atom, _) -> Atom.filtered_terms_of ~f atom
    | UnaryOp (_, phi, _) -> filtered_terms_of ~f phi
    | BinaryOp (_, phi1, phi2, _) ->
        Set.union (filtered_terms_of ~f phi1) (filtered_terms_of ~f phi2)
    | Bind (binder, senv, phi, _) ->
        Set.Poly.union_list
          (Set.diff (filtered_terms_of ~f phi)
             (Set.Poly.of_list @@ Term.of_sort_env senv)
           :: List.map (binder_terms binder) ~f:(Term.filtered_terms_of ~f))
    | LetRec (funcs, phi, _) ->
        Set.Poly.union_list
        @@ filtered_terms_of ~f phi
           :: List.map funcs ~f:(fun def ->
               Set.diff
                 (filtered_terms_of ~f def.body)
                 (Set.Poly.of_list @@ Term.of_sort_env def.args))
    | LetFormula (var, sort, def, body, info) ->
        Term.filtered_terms_of ~f
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  (* [atoms_of ~nrec ~pos phi] is [(p, n)]: the atoms of [phi] by the
     polarity of their occurrence, [p] those occurring positively and [n]
     those occurring negatively when [phi] itself occurs with polarity [pos]
     (positively by default).  An atom occurring in both polarities is in
     both sets.  Polarity is read through [not], [=>] (its premise flipped),
     [and], [or], quantifiers and [let] bodies; an atom under [<=>] or [xor]
     occurs in both polarities, since [a <=> b] is [(not a or b) and (a or not
     b)] and [a xor b] is its negation, so every atom of either side is in
     both [p] and [n].  Without [nrec] an atom's term arguments are read too,
     so an atom of a formula nested in a term (an [ite] condition, a boolean
     argument) is included; the side such an atom lands on is not a
     polarity, since a term's function symbols are not read for one; with
     [nrec] only the atoms of [phi]'s own propositional structure are
     returned.  Bound variables are not renamed: an atom under
     a binder is returned as it stands, mentioning the bound variables.
     Assumes [phi] is let-normalized and contains no [LetRec]. *)
  let rec atoms_of ?(nrec = false) ?(pos = true) = function
    | UnaryOp (Not, phi, _) -> atoms_of ~nrec ~pos:(not pos) phi
    (*| UnaryOp (_, phi, _) -> aux pos phi*)
    | BinaryOp (Imply, phi1, phi2, _) ->
        let pos1, neg1 = atoms_of ~nrec ~pos:(not pos) phi1 in
        let pos2, neg2 = atoms_of ~nrec ~pos phi2 in
        (Set.union pos1 pos2, Set.union neg1 neg2)
    | BinaryOp ((Iff | Xor), phi1, phi2, _) ->
        (* both sides in both polarities, so the two sets are the same *)
        let both phi =
          let p1, n1 = atoms_of ~nrec ~pos phi in
          let p2, n2 = atoms_of ~nrec ~pos:(not pos) phi in
          Set.Poly.union_list [ p1; n1; p2; n2 ]
        in
        let atms = Set.union (both phi1) (both phi2) in
        (atms, atms)
    | BinaryOp ((And | Or), phi1, phi2, _) ->
        let pos1, neg1 = atoms_of ~nrec ~pos phi1 in
        let pos2, neg2 = atoms_of ~nrec ~pos phi2 in
        (Set.union pos1 pos2, Set.union neg1 neg2)
    | Atom (atom, _) ->
        if nrec then
          if pos then (Set.Poly.singleton atom, Set.Poly.empty)
          else (Set.Poly.empty, Set.Poly.singleton atom)
        else Atom.atoms_of ~pos atom
    | Bind (_, _, phi, _) -> atoms_of ~nrec ~pos phi
    | LetRec (_funcs, _body, _) -> assert false
    (*Set.Poly.union_list @@
      aux pos body :: List.map funcs ~f:(Quadruple.fth >> aux pos)*)
    | LetFormula (_, _, def, body, _) ->
        let pos1, neg1 = Term.atoms_of ~pos def in
        let pos2, neg2 = atoms_of ~nrec ~pos body in
        (Set.union pos1 pos2, Set.union neg1 neg2)

  (* assume that the argument is alpha-renamed *)
  let rec let_env_of ?(map = Map.Poly.empty) = function
    | LetFormula (var, _, def, body, _) ->
        let_env_of
          ~map:(Map.Poly.set map ~key:var ~data:(Term.subst map def))
          body
    | UnaryOp (_, phi, _) -> let_env_of phi ~map
    | BinaryOp (_, phi1, phi2, _) -> let_env_of phi2 ~map:(let_env_of phi1 ~map)
    | Bind (_, _, phi, _) -> let_env_of phi ~map
    | Atom (atom, _) -> Atom.let_env_of atom ~map
    | LetRec _ -> map

  (* assume that the argument is alpha-renamed *)
  let rec let_sort_env_of ?(map = Map.Poly.empty) = function
    | LetFormula (var, sort, _, body, _) ->
        let_sort_env_of ~map:(Map.Poly.set map ~key:var ~data:sort) body
    | UnaryOp (_, phi, _) -> let_sort_env_of phi ~map
    | BinaryOp (_, phi1, phi2, _) ->
        let_sort_env_of phi2 ~map:(let_sort_env_of phi1 ~map)
    | Bind (_, _, phi, _) -> let_sort_env_of phi ~map
    | Atom (atom, _) -> Atom.let_sort_env_of atom ~map
    | LetRec _ -> map

  let nesting_level =
    fold
      ~f:
        (object
           method fatom atom = Atom.nesting_level atom
           method fnot r1 = r1
           method fand r1 r2 = max r1 r2
           method for_ r1 r2 = max r1 r2
           method fimply r1 r2 = max r1 r2
           method fiff r1 r2 = max r1 r2
           method fxor r1 r2 = max r1 r2
           method fbind _ _ r1 = r1

           method fletrec funcs r1 =
             Integer.max_list (r1 :: List.map funcs ~f:(fun def -> 1 + def.body))

           method flet _ _ _def _body =
             failwith "[nesting_level] 'LetFormula' not supported"
        end)

  let number_of_quantifiers =
    fold
      ~f:
        (object
           method fatom atom = Atom.number_of_quantifiers atom
           method fnot r1 = r1
           method fand r1 r2 = r1 + r2
           method for_ r1 r2 = r1 + r2
           method fimply r1 r2 = r1 + r2
           method fiff r1 r2 = r1 + r2
           method fxor r1 r2 = r1 + r2
           method fbind _ _ r1 = 1 + r1

           method fletrec funcs r1 =
             Integer.sum_list (r1 :: List.map funcs ~f:(fun def -> def.body))

           method flet _ _ def body = body + Term.number_of_quantifiers def
        end)

  let rec number_of_pvar_apps ?(ex = Map.Poly.empty) is_pos = function
    | Atom (atom, _) -> Atom.number_of_pvar_apps ~ex is_pos atom
    | UnaryOp (Not, phi, _) -> number_of_pvar_apps ~ex (not is_pos) phi
    | BinaryOp (Imply, phi1, phi2, _) ->
        number_of_pvar_apps ~ex (not is_pos) phi1
        + number_of_pvar_apps ~ex is_pos phi2
    | BinaryOp ((Iff | Xor), _, _, _) -> assert false
    | BinaryOp ((And | Or), phi1, phi2, _) ->
        number_of_pvar_apps ~ex is_pos phi1
        + number_of_pvar_apps ~ex is_pos phi2
    | Bind (_, _, phi, _) -> number_of_pvar_apps ~ex is_pos phi
    | LetRec (_, _, _) -> assert false
    | LetFormula (var, sort, def, body, info) ->
        Term.number_of_pvar_apps ~ex is_pos
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  (*List.fold (fun acc (_, _, _, phi) -> acc + number_of_pvar_apps ~ex is_pos phi)
    (number_of_pvar_apps ~ex is_pos body) def*)
  let rec count_pvar_apps = function
    | Atom (atom, _) -> Atom.count_pvar_apps atom
    | UnaryOp (Not, phi, _) ->
        List.Assoc.map (count_pvar_apps phi) ~f:(fun (pc, nc) -> (nc, pc))
    | BinaryOp (Imply, phi1, phi2, _) ->
        let r1 =
          List.Assoc.map (count_pvar_apps phi1) ~f:(fun (pc, nc) -> (nc, pc))
        in
        let r2 = count_pvar_apps phi2 in
        r1 @ r2
        |> List.group ~break:(fun x y -> Stdlib.(fst x <> fst y))
        (* |> Util.List.classify (fun x y -> fst x = fst y) *)
        |> List.map ~f:(function
          | [] -> assert false
          | x :: xs ->
              ( fst x,
                let pcs, ncs = List.unzip (snd x :: List.map ~f:snd xs) in
                (Integer.sum_list pcs, Integer.sum_list ncs) ))
    | BinaryOp ((Iff | Xor), _, _, _) -> assert false
    | BinaryOp ((And | Or), phi1, phi2, _) ->
        let r1 = count_pvar_apps phi1 in
        let r2 = count_pvar_apps phi2 in
        r1 @ r2
        |> List.group ~break:(fun x y -> Stdlib.(fst x <> fst y))
        (* |> Util.List.classify (fun x y -> fst x = fst y) *)
        |> List.map ~f:(function
          | [] -> assert false
          | x :: xs ->
              ( fst x,
                let pcs, ncs = List.unzip (snd x :: List.map ~f:snd xs) in
                (Integer.sum_list pcs, Integer.sum_list ncs) ))
    | Bind (_, _, phi, _) -> count_pvar_apps phi
    | LetRec (_, _, _) -> assert false
    | LetFormula _ ->
        failwith "[count_pvar_apps] 'LetFormula' not supported yet"

  let rec ast_size_raw = function
    | Atom (atom, _) -> Atom.ast_size atom
    | UnaryOp (_, phi, _) -> 1 + ast_size_raw phi
    | BinaryOp (_, phi1, phi2, _) -> 1 + ast_size_raw phi1 + ast_size_raw phi2
    | Bind (_, _, phi, _) -> 1 + ast_size_raw phi
    | LetRec (funcs, phi, _) ->
        1
        + Integer.sum_list
            (ast_size_raw phi :: List.map funcs ~f:(fun def -> ast_size_raw def.body))
    | LetFormula (var, sort, def, body, info) ->
        Term.ast_size
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  (* the expanded count; its contract is [Term.expanded_size]'s.  Unlike
     [ast_size] above (the legacy count, contract at [Term.ast_size]), a
     [let] formula's binding reaches its body. *)
  let rec expanded_size_under env =
    let unbind env bounds =
      List.fold bounds ~init:env ~f:(fun env (x, _) -> Map.Poly.remove env x)
    in
    function
    | Atom (atom, _) -> Atom.expanded_size_under env atom
    | UnaryOp (_, phi, _) -> size_add 1 (expanded_size_under env phi)
    | BinaryOp (_, phi1, phi2, _) ->
        size_add 1
          (size_add (expanded_size_under env phi1) (expanded_size_under env phi2))
    | Bind (_, bounds, phi, _) ->
        size_add 1 (expanded_size_under (unbind env bounds) phi)
    | LetRec (funcs, phi, _) ->
        size_add 1
        @@ size_add (expanded_size_under env phi)
             (size_sum funcs ~f:(fun def ->
                  expanded_size_under (unbind env def.args) def.body))
    | LetFormula (x, _, def, body, _) ->
        expanded_size_under
          (Map.Poly.set env ~key:x ~data:(Term.expansion_sizes env def))
          body

  let expanded_size phi = expanded_size_under Map.Poly.empty phi

  let ast_size phi = AstSizeCensus.wrap "formula" ast_size_raw expanded_size phi
  (* let ast_size =
     Formula.fold
       ~f:
         (object
            method fatom atom = Atom.ast_size atom
            method fnot r1 = 1 + r1
            method fand r1 r2 = 1 + r1 + r2
            method for_ r1 r2 = 1 + r1 + r2
            method fimply r1 r2 = 1 + r1 + r2
            method fiff r1 r2 = 1 + r1 + r2
            method fxor r1 r2 = 1 + r1 + r2
            method fbind _ _ r1 = 1 + r1

            method fletrec funcs r1 =
              1 + Integer.sum_list (r1 :: List.map funcs ~f:(fun def -> def.body))

            method flet _ _ def body = 1 + Term.ast_size def + body
         end) *)

  let rec occur_times ?(map = Map.Poly.empty) x = function
    | Atom (atom, _) -> Atom.occur_times ~map x atom
    | BinaryOp (_, phi1, phi2, _) ->
        occur_times ~map x phi1 + occur_times ~map x phi2
    | UnaryOp (_, phi1, _) -> occur_times ~map x phi1
    | Bind (_, _, phi1, _) -> occur_times ~map x phi1
    | LetRec _ -> failwith "[occur_times_in_formula]unsupported letrec"
    | LetFormula (var, _, def, body, _) ->
        let map =
          Map.Poly.add_exn ~key:var ~data:(Term.occur_times ~map x def) map
        in
        occur_times ~map x body

  let div_rem_of =
    fold
      ~f:
        (object
           method fatom atom = Atom.div_rem_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2
           method fbind _ _ r1 = r1
           method fletrec _funcs _r1 = failwith "not implemented"
           method flet _ _ def r1 = Set.union (Term.div_rem_of def) r1
        end)

  let div_rem_mode_of =
    fold
      ~f:
        (object
           method fatom atom = Atom.div_rem_mode_of atom
           method fnot r1 = r1
           method fand r1 r2 = Set.union r1 r2
           method for_ r1 r2 = Set.union r1 r2
           method fimply r1 r2 = Set.union r1 r2
           method fiff r1 r2 = Set.union r1 r2
           method fxor r1 r2 = Set.union r1 r2
           method fbind _ _ r1 = r1
           method fletrec _funcs _r1 = failwith "not implemented"
           method flet _ _ def r1 = Set.union (Term.div_rem_mode_of def) r1
        end)

  (** Construction *)

  let bind ?(info = Dummy) binder bounds body =
    let ftv = fvs_of body in
    let bounds = List.filter ~f:(fst >> Set.mem ftv) bounds in
    mk_bind_if_bounded binder bounds body ~info

  let forall ?(info = Dummy) bounds body = bind ~info Forall bounds body
  let exists ?(info = Dummy) bounds body = bind ~info Exists bounds body

  (* Binds the free *term* variables of [phi] only.  A predicate variable
     applied in [phi] is not a term variable: [sort_env_of] would list it
     with an arrow sort, and binding it turned a muCLP query's call
     [forall x. I x] into [forall (I: int -> bool) x. I x], whose arrow-sorted
     bound variable then reached Z3 as an argument of integer arithmetic once
     the query was encoded (an uncaught sort-mismatch error). *)
  let bind_fvs binder phi =
    mk_bind_if_bounded binder
      (Set.to_list @@ term_sort_env_of phi)
      phi ~info:Dummy

  let bind_fvs_with_exists = bind_fvs Exists
  let bind_fvs_with_forall = bind_fvs Forall

  let quantify_except ?(exists = true) args phi =
    let senv =
      Set.to_list
      @@ Set.filter ~f:(fst >> Set.mem args >> not)
      @@ Formula.term_sort_env_of phi
    in
    ( List.length senv,
      (if exists then Formula.exists else Formula.forall) senv phi )

  (** Substitution *)

  (* in a scope of [with_shared_rename], a node met again under the same map
     gets its first result; a binder that binds no key of the map keeps the
     map itself (an equal map), so that the nodes below it are met under it *)
  let rec rename map phi =
    match Stdlib.Domain.DLS.get rename_scope with
    | None -> rename_node map phi
    | Some (_, tf) -> PhysMemo.memo tf phi map () (fun () -> rename_node map phi)

  and rename_node map = function
    | Atom (atom, info) -> Atom (Atom.rename map atom, info)
    | UnaryOp (Not, phi, info) -> UnaryOp (Not, rename map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, rename map phi1, rename map phi2, info)
    | Bind (binder, bounds, body, info) -> (
        let map' =
          if List.exists bounds ~f:(fun (x, _) -> Map.Poly.mem map x) then
            Map.remove_keys map (List.map ~f:fst bounds)
          else map
        in
        match binder with
        | Random rand ->
            (* the distribution parameters are outside the binder's scope *)
            Bind (Random (Rand.rename map rand), bounds, rename map' body, info)
        | _ -> Bind (binder, bounds, rename map' body, info))
    | LetRec (funcs, body, info) ->
        let funcs =
          List.map funcs ~f:(fun def ->
              let map' = Map.remove_keys map (List.map ~f:fst def.args) in
              { def with body = rename map' def.body })
        in
        LetRec (funcs, rename map body, info)
    | LetFormula (var, sort, def, body, info) ->
        of_bool_term @@ Term.rename map
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  let rec rename_pvars map = function
    | Atom (atom, info) -> Atom (Atom.rename_pvars map atom, info)
    | UnaryOp (Not, phi, info) -> UnaryOp (Not, rename_pvars map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, rename_pvars map phi1, rename_pvars map phi2, info)
    | Bind (binder, bounds, body, info) ->
        Bind
          ( map_binder_terms binder ~f:(Term.rename_pvars map),
            bounds,
            Formula.rename_pvars_in_scope map bounds body,
            info )
    | LetRec (funcs, body, info) ->
        let map' =
          Map.remove_keys map (List.map funcs ~f:(fun def -> def.name))
        in
        LetRec
          ( List.map funcs ~f:(fun def ->
                {def with body = Formula.rename_pvars_in_scope map' def.args def.body}),
            rename_pvars map' body, info )
    | LetFormula (var, sort, def, body, info) ->
        of_bool_term @@ Term.rename_pvars map
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  let rec rename_sorted_pvars map = function
    | Atom (atom, info) -> Atom (Atom.rename_sorted_pvars map atom, info)
    | UnaryOp (Not, phi, info) ->
        UnaryOp (Not, rename_sorted_pvars map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp
          (op, rename_sorted_pvars map phi1, rename_sorted_pvars map phi2, info)
    | Bind (binder, bounds, body, info) ->
        Bind
          ( map_binder_terms binder ~f:(Term.rename_sorted_pvars map),
            bounds,
            Formula.rename_sorted_pvars_in_scope map bounds body,
            info )
    | LetRec (funcs, body, info) ->
        let map' =
          Map.remove_keys map
            (List.map funcs ~f:(fun def ->
                 (Ident.name_of_pvar def.name, List.map ~f:snd def.args)))
        in
        LetRec
          ( List.map funcs ~f:(fun def ->
                {def with body = Formula.rename_sorted_pvars_in_scope map' def.args def.body}),
            rename_sorted_pvars map' body,
            info )
    | LetFormula (var, sort, def, body, info) ->
        of_bool_term
        @@ Term.rename_sorted_pvars map
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  let rename_sorted_pvars_in_scope map params body =
    let scoped = List.fold params ~init:map ~f:(fun scoped (var, sort) ->
        if Term.is_bool_sort sort then
          Map.Poly.remove scoped (Ident.name_of_tvar var, []) else scoped)
    in
    rename_sorted_pvars scoped body

  let rename_pvars_in_scope map params body =
    if List.exists params ~f:(snd >> Term.is_bool_sort) then
      rename_sorted_pvars
        (Term.sorted_pvar_renaming_for_bool_scope map params
           (pred_sort_env_of body)) body
    else rename_pvars map body

  let rec alpha_rename_let ?spelled ?(map = Map.Poly.empty) t =
    alpha_rename_let_scoped ?spelled (let_alpha_context map) t

  (* [spelled]: see [fresh_scoped_let_binder] and [Term.alpha_rename_let_scoped] *)
  and alpha_rename_let_scoped ?spelled ctx t =
    let spelled =
      match spelled with
      | Some s -> s
      | None -> lazy (spelled_for_alpha_rename ctx (Formula.names_spelled_in t))
    in
    alpha_rename_let_rec ~spelled ctx t

  and alpha_rename_let_rec ~spelled ctx t =
    match Stdlib.Domain.DLS.get let_pass_scope with
    | None -> alpha_rename_let_node ~spelled ctx t
    | Some tb ->
        PhysMemo.memo tb.alpha_fmls t ctx () (fun () ->
            alpha_rename_let_node ~spelled ctx t)

  and alpha_rename_let_node ~spelled ctx = function
    | Atom (atom, info) ->
        Atom (Atom.alpha_rename_let_scoped ~spelled ctx atom, info)
    | UnaryOp (op, phi, info) ->
        UnaryOp (op, alpha_rename_let_rec ~spelled ctx phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, alpha_rename_let_rec ~spelled ctx phi1,
          alpha_rename_let_rec ~spelled ctx phi2, info)
    | Bind (binder, senv, body, info) ->
        let ctx' = List.fold senv ~init:ctx ~f:(fun ctx (x, sort) ->
            let_alpha_mask ctx x (Datatype.structural_sort_key sort)) in
        Bind
          ( map_binder_terms binder ~f:(Term.alpha_rename_let_scoped ~spelled ctx),
            senv, alpha_rename_let_rec ~spelled ctx' body, info )
    | LetFormula (var, sort, def, body, info) ->
        let names = lazy (Set.union (Formula.names_spelled_in body)
            (Formula.names_spelled_in (Formula.eq def def))) in
        let var' = fresh_scoped_let_binder ~spelled ctx
            (lazy (Set.add (Lazy.force names) var)) in
        let ctx' = let_alpha_add ctx var (Datatype.structural_sort_key sort) var' in
        LetFormula
          ( var', sort, Term.alpha_rename_let_scoped ~spelled ctx def,
            alpha_rename_let_rec ~spelled ctx' body, info )
    | LetRec _ as phi -> phi (*ToDo*)

  let refresh_tvar (senv, phi) =
    let occupied = ref (Set.union (Formula.names_spelled_in phi) (Map.key_set senv)) in
    let map = Map.Poly.map senv ~f:(fun _ ->
        let name = Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
            ~taken:(Set.mem !occupied) () in
        occupied := Set.add !occupied name;
        name) in
    let bools = Map.Poly.filter_keys map ~f:(fun x ->
        Term.is_bool_sort (Map.Poly.find_exn senv x)) in
    let calls = Map.Poly.fold senv ~init:Map.Poly.empty
        ~f:(fun ~key:x ~data:sort calls ->
          if Sort.is_arrow sort then Map.Poly.set calls ~key:(x,sort)
              ~data:(Map.Poly.find_exn map x) else calls) in
    let body = Term.mk_fsym_app (T_bool.Formula phi) [] in
    let phi = T_bool.let_formula
        (Formula.alpha_rename_term_vars ~raw_sorts:senv map bools calls body) in
    (Map.rename_keys_map map senv, phi)

  let refresh_except args phi =
    Formula.refresh_tvar
      ( Map.of_set_exn
        @@ Set.filter ~f:(fst >> Set.mem args >> not)
        @@ Formula.term_sort_env_of phi,
        phi )

  (* assume that [phi] is let-normalized *)
  let rec replace_let_body phi new_body =
    match phi with
    | LetFormula (var, sort, def, body, info) ->
        LetFormula (var, sort, def, replace_let_body body new_body, info)
    | _ -> new_body

  (* assume that [term] is let-normalized *)
  let rec replace_let_term_body term new_body =
    match term with
    | Term.LetTerm (var, sort, def, body, info) ->
        LetFormula (var, sort, def, replace_let_term_body body new_body, info)
    | Term.FunApp (T_bool.Formula phi, [], _) when Formula.is_let_formula phi ->
        replace_let_body phi new_body
    | _ -> new_body

  (* substitution for term variable; capture-avoiding, see [Term.subst_rfvs] *)
  let rec subst_rfvs rfvs map phi =
    (* Alpha-renaming must avoid input spellings as well as the substitution:
       a generated name can otherwise capture an unrelated free occurrence,
       or become a key that the following substitution rewrites again. Keep
       this lazy: binder-free substitutions do not need a scope traversal. *)
    let occupied = lazy (ref (Set.Poly.union_list
      [ Formula.names_spelled_in phi; Map.key_set map;
        Set.Poly.union_list (List.map (Map.Poly.data map) ~f:(fun term ->
          Formula.names_spelled_in (Formula.eq term term))) ])) in
    let rec fresh () =
      let name = Ident.mk_fresh_tvar () in
      let taken = Lazy.force occupied in
      if Set.mem !taken name then fresh ()
      else (taken := Set.add !taken name; name)
    in
    let clashing_bounds map' bounds =
      if Map.Poly.is_empty map' then []
      else
        let rf = Lazy.force rfvs in
        List.filter bounds ~f:(fun (x, _) -> Set.mem rf x)
    in
    let refresh clash bounds =
      let ren =
        Map.Poly.of_alist_exn
        @@ List.map clash ~f:(fun (x, sort) -> (x, Term.mk_var (fresh ()) sort))
      in
      ( ren,
        List.map bounds ~f:(fun (x, s) ->
            ((match Map.Poly.find ren x with Some x' -> Term.tvar_of x' | None -> x), s)) )
    in
    (* in a scope of [with_shared_subst], a connective or an atom met again
       under the same map is not rebuilt; the image is stored when its
       continuation is reached, which is when the node's image is complete
       and nothing else has run since its computation started *)
    let scope = Stdlib.Domain.DLS.get subst_scope in
    let rec aux ~next map phi =
      match (scope, phi) with
      | Some tb, (Atom _ | UnaryOp _ | BinaryOp _) -> (
          match PhysMemo.find tb.st_fmls phi map rfvs with
          | Some phi' -> next phi'
          | None ->
              let stamp = Ident.fresh_stamp () in
              aux_node map phi ~next:(fun phi' ->
                  if Ident.fresh_stamp () = stamp then
                    PhysMemo.store tb.st_fmls phi map rfvs phi';
                  next phi'))
      | _ -> aux_node ~next map phi
    and aux_node ~next map = function
      | Atom (Atom.App (Var (pvar, []), [], _), _)
        when Option.exists (Map.Poly.find map (Ident.pvar_to_tvar pvar))
          ~f:(fun value -> Term.is_bool_sort (Term.sort_of value)) -> (
          match Map.Poly.find map (Ident.pvar_to_tvar pvar (*ToDo*)) with
          | Some t ->
              (* Substitution is simultaneous: the range is inserted as-is,
                 just as in Term.subst_rfvs and Atom.subst_rfvs. Revisiting it
                 rewrites overlapping keys and loops on x -> not x. *)
              next @@ of_bool_term t
          | None -> next phi)
      (* a node no key of [map] reaches comes back as itself, so that the
         untouched parts of a substituted formula stay shared with it *)
      | Atom (atom, info) as phi ->
          let atom' = Atom.subst_rfvs rfvs map atom in
          next @@ if phys_equal atom' atom then phi else Atom (atom', info)
      | UnaryOp (Not, phi1, info) as phi ->
          aux map phi1 ~next:(fun phi1' ->
              next @@ if phys_equal phi1' phi1 then phi else UnaryOp (Not, phi1', info))
      | BinaryOp (op, phi1, phi2, info) as phi ->
          aux map phi1 ~next:(fun phi1' ->
              aux map phi2 ~next:(fun phi2' ->
                  next
                  @@
                  if phys_equal phi1' phi1 && phys_equal phi2' phi2 then phi
                  else BinaryOp (op, phi1', phi2', info)))
      | Bind (binder0, bounds, body, info) as phi ->
          (* the distribution parameters of a [Random] binder are outside its
             scope *)
          let binder =
            match binder0 with
            | Random rand -> Random (Rand.subst map rand)
            | binder -> binder
          in
          let map' = Map.remove_keys map (List.map ~f:fst bounds) in
          let clash = clashing_bounds map' bounds in
          if List.is_empty clash then
            aux map' body ~next:(fun body' ->
                next
                @@
                if phys_equal body' body && phys_equal binder binder0 then phi
                else Bind (binder, bounds, body', info))
          else
            let ren, bounds' = refresh clash bounds in
            aux map' (subst_rfvs (Term.range_fvs ren) ren body) ~next:(fun body' ->
                next @@ Bind (binder, bounds', body', info))
      | LetRec (funcs, body, info) ->
          (* the defined predicates are bound in every definition body and in
             the scope; rename them apart from the keys and the range *)
          let ren =
            Formula.term_subst_pred_renaming map
              (List.map funcs ~f:(fun def -> def.name))
              (body :: List.map funcs ~f:(fun def -> def.body))
          in
          let body = rename_pvars ren body in
          let funcs =
            List.map funcs ~f:(fun def ->
                let def =
                  { def with
                    name = Option.value (Map.Poly.find ren def.name) ~default:def.name;
                    body = rename_pvars_in_scope ren def.args def.body }
                in
                let map' = Map.remove_keys map (List.map ~f:fst def.args) in
                let clash = clashing_bounds map' def.args in
                if List.is_empty clash then
                  { def with body = subst_rfvs rfvs map' def.body }
                else
                  let ren, args = refresh clash def.args in
                  {
                    def with
                    args;
                    body = subst_rfvs rfvs map' (subst_rfvs (Term.range_fvs ren) ren def.body);
                  })
          in
          aux map body ~next:(fun body' -> next @@ LetRec (funcs, body', info))
      | LetFormula (var, sort, def, body, info) ->
          let def' = Term.subst_rfvs rfvs map def in
          let map' = Map.Poly.remove map var in
          if List.is_empty @@ clashing_bounds map' [ (var, sort) ] then
            aux map' body ~next:(fun body' ->
                next @@ LetFormula (var, sort, def', body', info))
          else
            let var' = fresh () in
            let alpha = Map.Poly.singleton var (Term.mk_var var' sort) in
            aux map'
              (subst_rfvs (Term.range_fvs alpha) alpha body)
              ~next:(fun body' ->
                next @@ LetFormula (var', sort, def', body', info))
    in
    aux map phi ~next:Fn.id

  let subst map phi = subst_rfvs (Term.range_fvs map) map phi

  let psub_of_sub sub =
    Map.Poly.map_keys_exn ~f:Ident.tvar_to_pvar
    @@ Map.Poly.filter_map sub ~f:(fun t ->
        let s = Term.sort_of t in
        if Sort.is_arrow s then
          let sargs = Sort.args_of s in
          let senv = sort_env_list_of_sorts sargs in
          Some
            ( senv,
              Formula.mk_atom
              @@ Atom.mk_pvar_app
                   (Ident.tvar_to_pvar @@ Term.tvar_of t)
                   (List.map ~f:snd senv)
                   (List.map ~f:(Tuple2.uncurry Term.mk_var) senv) )
        else None)

  let rec subst_preds psub phi =
    match Stdlib.Domain.DLS.get preds_scope with
    | None -> subst_preds_node psub phi
    | Some (_, tf) ->
        PhysMemo.memo tf phi psub () (fun () -> subst_preds_node psub phi)

  and subst_preds_node psub = function
    | Atom (atom, _) -> Atom.subst_preds psub atom
    | UnaryOp (op, body, info) -> UnaryOp (op, subst_preds psub body, info)
    | BinaryOp (op, left, right, info) ->
        BinaryOp (op, subst_preds psub left, subst_preds psub right, info)
    | Bind (binder, params, body, info) ->
        let binder = map_binder_terms binder ~f:(Term.subst_preds psub) in
        let params, body, scoped =
          Term.scope_pred_subst psub params (T_bool.of_formula body)
        in
        mk_bind ~info binder params (subst_preds scoped (of_bool_term body))
    | LetRec (defs, body, info) ->
        let names = List.map defs ~f:(fun def -> def.name) in
        let scoped = Map.remove_keys psub names in
        let ren = Formula.pred_subst_pred_renaming scoped names
          (body :: List.map defs ~f:(fun def -> def.body)) in
        let defs = List.map defs ~f:(fun def ->
          let name = Option.value (Map.Poly.find ren def.name) ~default:def.name in
          let body = rename_pvars_in_scope ren def.args def.body in
          let args, body, scoped =
            Term.scope_pred_subst scoped def.args (T_bool.of_formula body)
          in
          { def with name; args; body = subst_preds scoped (of_bool_term body) })
        in
        mk_letrec ~info defs (subst_preds scoped (rename_pvars ren body))
    | LetFormula (var, sort, def, body, info) ->
        let def = Term.subst_preds psub def in
        let params, body, scoped =
          Term.scope_pred_subst psub [(var, sort)] (T_bool.of_formula body)
        in
        let var, sort = List.hd_exn params in
        mk_let_formula ~info var sort def (subst_preds scoped (of_bool_term body))

  (* Freshen local predicate names before inserting function bodies that
     mention predicates free. Include nested declarations, not just free
     names, so the alpha change cannot collide with an inner local group. *)
  let predicate_names_in ?(terms = []) bodies =
      let add_var acc x = Set.add acc (Ident.tvar_to_pvar x) in
      let add_params acc params = List.fold params ~init:acc ~f:(fun a (x, _) -> add_var a x) in
      let rec term acc (value : Term.t) = match value with
        | Var (x, _, _) -> add_var acc x
        | LetTerm (x, _, def, body, _) -> term (term (add_var acc x) def) body
        | FunApp (sym, args, _) ->
            let acc = match sym with
              | T_bool.Formula phi -> formula acc phi
              | T_array.ALambda ((x, _), _) -> add_var acc x
              | FVar (x, _, _) -> add_var acc x
              | _ -> acc
            in
            List.fold args ~init:acc ~f:term
      and formula acc = function
        | Atom (Atom.App (pred, args, _), _) ->
            let acc = match pred with
              | Predicate.Var (p, _) -> Set.add acc p
              | Predicate.Fixpoint def ->
                  formula (add_params (Set.add acc def.name) def.args) def.body
              | _ -> acc
            in
            List.fold args ~init:acc ~f:term
        | Atom _ -> acc
        | UnaryOp (_, body, _) -> formula acc body
        | BinaryOp (_, left, right, _) -> formula (formula acc left) right
        | Bind (binder, params, body, _) ->
            formula
              (List.fold (binder_terms binder) ~init:(add_params acc params) ~f:term) body
        | LetFormula (x, _, def, body, _) -> formula (term (add_var acc x) def) body
        | LetRec (defs, body, _) ->
            formula
              (List.fold defs ~init:acc ~f:(fun acc def ->
                 formula (add_params (Set.add acc def.name) def.args) def.body)) body
      in
      List.fold bodies
        ~init:(List.fold terms ~init:Set.Poly.empty ~f:term) ~f:formula

  let fresh_pred_renaming free names bodies =
    let clashes = List.filter names ~f:(Set.mem free) in
    if List.is_empty clashes then Map.Poly.empty
    else
      let taken = ref (Set.Poly.union_list
        [free; Set.Poly.of_list names; predicate_names_in bodies]) in
      List.fold clashes ~init:Map.Poly.empty ~f:(fun ren name ->
        let fresh = Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
          ~taken:(fun x -> Set.mem !taken (Ident.tvar_to_pvar x)) ()
          |> Ident.tvar_to_pvar in
        taken := Set.add !taken fresh;
        Map.Poly.set ren ~key:name ~data:fresh)

  (* Collect every syntactic range name, including bound names. This is a
     safe overapproximation: generic free-variable collectors can subtract
     a Boolean formal's spelling and hide another predicate rank. Extra
     clashes cause only harmless alpha changes before insertion. *)
  let pred_subst_pred_renaming psub names bodies =
    let free = predicate_names_in
      (List.map (Map.Poly.data psub) ~f:snd) in
    fresh_pred_renaming (Set.union free (Map.key_set psub)) names bodies

  let func_subst_pred_renaming fsub names bodies =
    (* A formal at one rank must not hide a free predicate at another.
       Bound and scalar names only add harmless alpha changes here. *)
    let free = predicate_names_in
      ~terms:(List.map (Map.Poly.data fsub) ~f:snd) [] in
    let domains = Set.Poly.map (Map.key_set fsub) ~f:Ident.tvar_to_pvar in
    fresh_pred_renaming (Set.union free domains) names bodies

  (* A term substitution rewrites a nullary application [b()] through its
     key [b], and its range can mention a predicate [b] free. A local
     predicate named like either is renamed apart: the key must not reach
     the bound occurrences, and the range must not be captured. *)
  let term_subst_pred_renaming map names bodies =
    let free = predicate_names_in ~terms:(Map.Poly.data map) [] in
    let domains = Set.Poly.map (Map.key_set map) ~f:Ident.tvar_to_pvar in
    fresh_pred_renaming (Set.union free domains) names bodies

  let rec subst_funcs fsub = function
    | Atom (atom, info) -> mk_atom ~info (Atom.subst_funcs fsub atom)
    | UnaryOp (op, body, info) -> UnaryOp (op, subst_funcs fsub body, info)
    | BinaryOp (op, left, right, info) ->
        BinaryOp (op, subst_funcs fsub left, subst_funcs fsub right, info)
    | Bind (binder, params, body, info) ->
        (* A random distribution is evaluated outside its draw binders. *)
        let binder = map_binder_terms binder ~f:(Term.subst_funcs fsub) in
        let params, body, scoped =
          Term.scope_func_subst fsub params (T_bool.of_formula body)
        in
        mk_bind ~info binder params (subst_funcs scoped (of_bool_term body))
    | LetRec (defs, body, info) ->
        let ren = func_subst_pred_renaming fsub (List.map defs ~f:(fun def -> def.name))
          (body :: List.map defs ~f:(fun def -> def.body)) in
        let defs = List.map defs ~f:(fun def ->
          let name = Option.value (Map.Poly.find ren def.name) ~default:def.name in
          let body = rename_pvars_in_scope ren def.args def.body in
          let args, body, scoped =
            Term.scope_func_subst fsub def.args (T_bool.of_formula body)
          in
          { def with name; args; body = subst_funcs scoped (of_bool_term body) })
        in
        mk_letrec ~info defs (subst_funcs fsub (rename_pvars ren body))
    | LetFormula (var, sort, def, body, info) ->
        let def = Term.subst_funcs fsub def in
        let params, body, scoped =
          Term.scope_func_subst fsub [(var, sort)] (T_bool.of_formula body)
        in
        let var, sort = List.hd_exn params in
        mk_let_formula ~info var sort def (subst_funcs scoped (of_bool_term body))

  (* Complement all selected free predicate occurrences in one traversal.
     [blocked] masks only nullary Boolean aliases; local predicate definitions
     mask their names at every rank. No names or binders are allocated. *)
  let rec subst_negs_scoped pvars blocked phi =
    match Stdlib.Domain.DLS.get negs_scope with
    | None -> subst_negs_scoped_node pvars blocked phi
    | Some (_, tf) ->
        PhysMemo.memo tf phi pvars blocked (fun () ->
            subst_negs_scoped_node pvars blocked phi)

  and subst_negs_scoped_node pvars blocked = function
    | Atom (Atom.App (Predicate.Var (pvar, sorts), args, info), info') ->
        let args = List.map args ~f:(Term.subst_negs_scoped pvars blocked) in
        let atom = Atom.mk_app ~info (Predicate.Var (pvar, sorts)) args in
        if Set.mem pvars pvar &&
          not (List.is_empty sorts && Set.mem blocked pvar)
        then UnaryOp (Not, Atom (atom, info), Dummy)
        else Atom (atom, info')
    | Atom (Atom.App (Predicate.Fixpoint def, args, info), info') ->
        let body_pvars = Set.remove pvars def.name in
        let body_blocked = Term.complement_bound_nullaries blocked def.args in
        let def = { def with body = subst_negs_scoped body_pvars body_blocked def.body } in
        Atom (Atom.mk_app ~info (Predicate.Fixpoint def)
          (List.map args ~f:(Term.subst_negs_scoped pvars blocked)), info')
    | Atom (Atom.App (pred, args, info), info') ->
        Atom (Atom.mk_app ~info pred
          (List.map args ~f:(Term.subst_negs_scoped pvars blocked)), info')
    | Atom _ as phi -> phi
    | UnaryOp (Not, phi, info) -> (
        match subst_negs_scoped pvars blocked phi with
        | UnaryOp (Not, phi', _) -> phi'
        | phi' -> UnaryOp (Not, phi', info))
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, subst_negs_scoped pvars blocked phi1,
          subst_negs_scoped pvars blocked phi2, info)
    | Bind (binder, bounds, body, info) ->
        let body_blocked = Term.complement_bound_nullaries blocked bounds in
        Bind
          ( map_binder_terms binder ~f:(Term.subst_negs_scoped pvars blocked),
            bounds,
            subst_negs_scoped pvars body_blocked body,
            info )
    | LetRec (funcs, body, info) ->
        let body_pvars = Set.diff pvars
          (Set.Poly.of_list (List.map funcs ~f:(fun def -> def.name))) in
        let funcs = List.map funcs ~f:(fun def ->
          let body_blocked = Term.complement_bound_nullaries blocked def.args in
          { def with body = subst_negs_scoped body_pvars body_blocked def.body }) in
        LetRec (funcs, subst_negs_scoped body_pvars blocked body, info)
    | LetFormula (var, sort, dec, body, info) ->
        let body_blocked = Term.complement_bound_nullaries blocked [(var, sort)] in
        LetFormula
          (var, sort, Term.subst_negs_scoped pvars blocked dec,
           subst_negs_scoped pvars body_blocked body, info)

  let subst_negs pvars phi = subst_negs_scoped pvars Set.Poly.empty phi
  let subst_neg pvar phi = subst_negs (Set.Poly.singleton pvar) phi

  (* Syntactic names, not just free-variable names: freshness must also avoid
     defined FVar heads and locally bound predicate names and formals.
     [iter_names_spelled_in ~add phi] calls [add] on every such name of
     [phi], each node of [phi] visited once however many paths lead to it:
     the names are a union over the nodes, whatever their scope, so a node
     met again adds nothing.  Why: a formula the optimizer's inlining shares
     on many paths was walked as a tree, which took most of a 900 s SV-COMP
     run (uthash_SAX_test3-2, unreach-call) in the optimizer's quantifier
     erasure. *)
  let iter_names_spelled_in ~add phi =
    let seen = PhysMemo.create_small () in
    let visit node f =
      match PhysMemo.find seen node () () with
      | Some () -> ()
      | None ->
          PhysMemo.store seen node () () ();
          f ()
    in
    let params ps = List.iter ps ~f:(fun (x, _) -> add x) in
    let rec term t =
      visit t (fun () ->
          match t with
          | Term.Var (x, _, _) -> add x
          | Term.FunApp (sym, args, _) -> (
              List.iter args ~f:term;
              match sym with
              | FVar (x, _, _) -> add x
              | T_bool.Formula phi -> formula phi
              | T_array.ALambda ((x, _), _) -> add x
              | _ -> ())
          | Term.LetTerm (x, _, def, body, _) ->
              term def;
              term body;
              add x)
    and formula phi =
      visit phi (fun () ->
          match phi with
          | Atom (atm, _) -> atom atm
          | UnaryOp (_, phi, _) -> formula phi
          | BinaryOp (_, left, right, _) ->
              formula left;
              formula right
          | Bind (binder, ps, phi, _) ->
              params ps;
              formula phi;
              List.iter (binder_terms binder) ~f:term
          | LetFormula (x, _, def, phi, _) ->
              term def;
              formula phi;
              add x
          | LetRec (defs, phi, _) ->
              formula phi;
              List.iter defs ~f:definition)
    and definition def =
      params def.args;
      formula def.body;
      add (Ident.pvar_to_tvar def.name)
    and atom = function
      | Atom.App (pred, args, _) -> (
          List.iter args ~f:term;
          match pred with
          | Predicate.Var (p, _) -> add (Ident.pvar_to_tvar p)
          | Predicate.Fixpoint def -> definition def
          | Predicate.Psym _ -> ())
      | _ -> ()
    in
    formula phi

  (* [names_spelled_in phi]: the set of those names (equal to the union over
     [phi]'s nodes read as a tree) *)
  let names_spelled_in phi =
    let names = ref Set.Poly.empty in
    iter_names_spelled_in ~add:(fun x -> names := Set.add !names x) phi;
    !names

  (* [names_spelled_in_mem phi]: membership in [names_spelled_in phi], read
     with each node of [phi] visited once however many paths lead to it (the
     set is a union over the nodes, whatever their scope, so a node met again
     adds nothing).  For a caller that only asks membership, on a formula
     whose subterms are shared: [names_spelled_in] walks it as a tree. *)
  let names_spelled_in_mem phi =
    let names : Ident.tvar Hash_set.t = Hash_set.Poly.create () in
    iter_names_spelled_in ~add:(Hash_set.add names) phi;
    Hash_set.mem names

  (* Renames every binder of [phi] to a fresh name, bottom-up.  The renaming of
     each body uses the typed scope maps below. To prevent capture, the
     fresh names avoid every name [phi] spells ([names_spelled_in]): inner
     binders already carry fresh names by then, and anything else in a body --
     a free program variable, an enclosing binder not yet renamed, a
     [let]-bound name -- is a name of [phi].  Without the guard a free variable
     spelled like the next draw ([x5] under the prefix [x] with the counter at
     5) became the binder's variable.  The set is computed once per call and
     only when a binder is met; where no draw collides the names and counter
     advances are exactly those of plain [Ident.mk_fresh_tvar] draws. *)
  (* Alpha renaming uses separate raw, Boolean-alias and callable-signature
     namespaces. Scalar binders leave FVar heads independent; arrow binders
     rename only a callable with their exact full signature.
     The caller ensures every range name is absent from the original body.
     With [raw_sorts], raw occurrences and masking are restricted to those
     sorts; without it, the existing name-scoped raw behavior is retained. *)
  let alpha_rename_term_vars ?raw_sorts raw bools calls value =
    let raw_matches x sort =
      match raw_sorts with
      | None -> true
      | Some domains -> (
          match Map.Poly.find domains x with
          | None -> false
          | Some expected ->
              phys_equal expected sort
              || Sexp.equal (Datatype.structural_sort_key expected)
                   (Datatype.structural_sort_key sort))
    in
    let shadow raw bools calls params =
      List.fold params ~init:(raw, bools, calls)
        ~f:(fun (raw, bools, calls) (x, sort) ->
        ((if Map.Poly.mem raw x && raw_matches x sort then Map.Poly.remove raw x
          else raw),
         (if Term.is_bool_sort sort then Map.Poly.remove bools x else bools),
         if Sort.is_arrow sort then Map.Poly.remove calls (x, sort) else calls))
    in
    let local_preds bools calls defs =
      List.fold defs ~init:(bools, calls) ~f:(fun (bools, calls) def ->
        let x = Ident.pvar_to_tvar def.name in
        let full = Sort.mk_fun (List.map def.args ~f:snd @ [T_bool.SBool]) in
        ((if List.is_empty def.args then Map.Poly.remove bools x else bools),
         Map.Poly.remove calls (x, full)))
    in
    (* Every function below returns its argument itself when no name in it is
       renamed, and a list whose elements all come back unchanged is the list
       itself: the result is the same value as a rebuilt copy, but the parts
       the renaming does not reach stay shared with the input instead of being
       copied.  With the three maps empty nothing is walked.  Why: an inlining
       or a resolvent renames the bound variables of a large body, most of
       which never mentions them, and the copies of the untouched parts were
       the largest live allocation (gigabytes) on SV-COMP memory-safety
       inputs. *)
    let unchanged raw bools calls =
      Map.Poly.is_empty raw && Map.Poly.is_empty bools && Map.Poly.is_empty calls
    in
    let map_list l ~f =
      let l' = List.map l ~f in
      if List.for_all2_exn l l' ~f:phys_equal then l else l'
    in
    (* each node's result under the three maps, by physical identity of node
       and maps, so that a node met on many paths is renamed once and its
       result is shared (the result is a function of the node and the maps;
       nothing here draws a name) *)
    let tbl = PhysMemo.create_small () in
    let memo node raw bools calls f =
      match PhysMemo.find tbl node raw bools with
      | Some (calls', r) when phys_equal calls' calls -> r
      | _ ->
          let r = f () in
          PhysMemo.store tbl node raw bools (calls, r);
          r
    in
    let rec term raw bools calls t =
      if unchanged raw bools calls then t
      else
      match t with
      | Term.Var _ -> term_node raw bools calls t
      | _ -> memo t raw bools calls (fun () -> term_node raw bools calls t)
    and term_node raw bools calls t =
      match t with
      | Term.Var (x, sort, info) -> (
          match Map.Poly.find raw x with
          | Some name when raw_matches x sort -> Term.mk_var ~info name sort
          | _ -> t)
      | Term.FunApp (T_bool.Formula phi, args, info) ->
          let phi' = formula raw bools calls phi in
          let args' = map_list args ~f:(term raw bools calls) in
          if phys_equal phi' phi && phys_equal args' args then t
          else Term.mk_fsym_app ~info (T_bool.Formula phi') args'
      | Term.FunApp ((T_array.ALambda ((x, sort), _) as sym), args, info) ->
          let raw, bools, calls = shadow raw bools calls [x, sort] in
          let args' = map_list args ~f:(term raw bools calls) in
          if phys_equal args' args then t else Term.mk_fsym_app ~info sym args'
      | Term.FunApp (sym, args, info) ->
          let sym' = match sym with
            | FVar (x, sargs, sret) when not (List.is_empty sargs) -> (
                let full = Sort.mk_fun (sargs @ [sret]) in
                match Map.Poly.find calls (x, full) with
                | Some y -> FVar (y, sargs, sret)
                | None -> sym)
            | sym -> sym in
          let args' = map_list args ~f:(term raw bools calls) in
          if phys_equal sym' sym && phys_equal args' args then t
          else Term.mk_fsym_app ~info sym' args'
      | Term.LetTerm (x, sort, def, body, info) ->
          let def' = term raw bools calls def in
          let raw, bools, calls = shadow raw bools calls [x, sort] in
          let body' = term raw bools calls body in
          if phys_equal def' def && phys_equal body' body then t
          else Term.mk_let_term ~info x sort def' body'
    and formula raw bools calls phi =
      if unchanged raw bools calls then phi
      else memo phi raw bools calls (fun () -> formula_node raw bools calls phi)
    and formula_node raw bools calls phi =
      match phi with
      | Atom (atm, info) ->
          let atm' = atom raw bools calls atm in
          if phys_equal atm' atm then phi else mk_atom ~info atm'
      | UnaryOp (op, phi1, info) ->
          let phi1' = formula raw bools calls phi1 in
          if phys_equal phi1' phi1 then phi else UnaryOp (op, phi1', info)
      | BinaryOp (op, left, right, info) ->
          let left' = formula raw bools calls left in
          let right' = formula raw bools calls right in
          if phys_equal left' left && phys_equal right' right then phi
          else BinaryOp (op, left', right', info)
      | Bind (binder, params, phi1, info) ->
          let binder' = map_binder_terms binder ~f:(term raw bools calls) in
          let raw, bools, calls = shadow raw bools calls params in
          let phi1' = formula raw bools calls phi1 in
          if phys_equal phi1' phi1 && Stdlib.( = ) binder' binder then phi
          else Bind (binder', params, phi1', info)
      | LetFormula (x, sort, def, phi1, info) ->
          let def' = term raw bools calls def in
          let raw, bools, calls = shadow raw bools calls [x, sort] in
          let phi1' = formula raw bools calls phi1 in
          if phys_equal def' def && phys_equal phi1' phi1 then phi
          else LetFormula (x, sort, def', phi1', info)
      | LetRec (defs, phi1, info) ->
          let bools, calls = local_preds bools calls defs in
          let defs = List.map defs ~f:(fun def ->
            let raw, bools, calls = shadow raw bools calls def.args in
            {def with body = formula raw bools calls def.body}) in
          LetRec (defs, formula raw bools calls phi1, info)
    and atom raw bools calls atm =
      match atm with
      | Atom.App (pred, args, info) ->
          let pred' = match pred with
            | Predicate.Var (p, []) when List.is_empty args -> (
                match Map.Poly.find bools (Ident.pvar_to_tvar p) with
                | Some x -> Predicate.Var (Ident.tvar_to_pvar x, [])
                | None -> pred)
            | Predicate.Var (p, sorts) when not (List.is_empty sorts) -> (
                let x = Ident.pvar_to_tvar p in
                let full = Sort.mk_fun (sorts @ [T_bool.SBool]) in
                match Map.Poly.find calls (x, full) with
                | Some x -> Predicate.Var (Ident.tvar_to_pvar x, sorts)
                | None -> pred)
            | Predicate.Fixpoint def ->
                let bools, calls = local_preds bools calls [def] in
                let raw, bools, calls = shadow raw bools calls def.args in
                Predicate.Fixpoint {def with body = formula raw bools calls def.body}
            | pred -> pred
          in
          let args' = map_list args ~f:(term raw bools calls) in
          if phys_equal pred' pred && phys_equal args' args then atm
          else Atom.mk_app ~info pred' args'
      | atm -> atm
    in
    term raw bools calls value

  (* [alpha_rename_vars raw bools calls phi]: [phi] with the renaming of
     [alpha_rename_term_vars] applied, as a formula.  Total on every formula:
     the formula is wrapped as the term [Formula phi] with no arguments, which
     the renaming maps to a term of the same shape, so the unwrapping cannot
     fail.  A caller that wraps [phi] with [T_bool.of_formula] instead and
     unwraps the result with [T_bool.let_formula] is not total: [of_formula]
     returns the Boolean term [t] itself for the atom [t = true] (and
     [t != false]), which is no [Formula] application, and the unwrapping
     raises an assertion failure. *)
  let alpha_rename_vars ?raw_sorts raw bools calls phi =
    T_bool.let_formula
      (alpha_rename_term_vars ?raw_sorts raw bools calls
         (Term.mk_fsym_app (T_bool.Formula phi) []))

  let alpha_maps params renamed =
    List.fold2_exn params renamed
      ~init:(Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
      ~f:(fun (raw, bools, calls) (x, sort) (y, _) ->
        (Map.Poly.set raw ~key:x ~data:y,
         (if Term.is_bool_sort sort then Map.Poly.set bools ~key:x ~data:y
          else bools),
         if Sort.is_arrow sort then Map.Poly.set calls ~key:(x, sort) ~data:y
         else calls))

  (* Whether [rename] acts on [phi] as a map on names alone: no [let] in formula
     position, no recursive definition, no sampling binder and no fixpoint
     predicate, at any depth, embedded formulas in terms included.  On such a
     formula [rename] rebuilds every node as it is with only the variable names
     changed (keys bound by a quantifier left alone below it), so applying [r1]
     and then [r2], where no name [r1] produces is a key of [r2], is applying
     once the map that sends a key of [r1] where [r1] does and anything else
     where [r2] does.  A [let] in formula position is renamed by converting it
     to a term and back, which may reshape an equation with a Boolean constant,
     so it is outside the class. *)
  let rec renames_by_names_only = function
    | Atom (Atom.App (Predicate.(Var _ | Psym _), args, _), _) ->
        List.for_all args ~f:renames_by_names_only_term
    | Atom (Atom.App (Predicate.Fixpoint _, _, _), _) -> false
    | Atom ((Atom.True _ | Atom.False _), _) -> true
    | UnaryOp (_, phi, _) -> renames_by_names_only phi
    | BinaryOp (_, phi1, phi2, _) ->
        renames_by_names_only phi1 && renames_by_names_only phi2
    | Bind ((Forall | Exists), _, phi, _) -> renames_by_names_only phi
    | Bind (Random _, _, _, _) | LetRec _ | LetFormula _ -> false

  and renames_by_names_only_term = function
    | Term.Var _ -> true
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        renames_by_names_only phi
        && List.for_all args ~f:renames_by_names_only_term
    | Term.FunApp (_, args, _) -> List.for_all args ~f:renames_by_names_only_term
    | Term.LetTerm (_, _, def, body, _) ->
        renames_by_names_only_term def && renames_by_names_only_term body

  (* The renaming of [aconv_tvar] below, kept for the formulas outside the class
     [renames_by_names_only] admits: each binder renames its whole body, so a
     body under [d] nested binders is rebuilt [d] times. *)
  let aconv_tvar_by_binder ~prefix phi =
    let taken = lazy (names_spelled_in phi) in
    let taken x = Set.mem (Lazy.force taken) x in
    fold phi
      ~f:
        (object
           method fatom atom = mk_atom (Atom.aconv_tvar ~prefix atom)
           method fnot phi1 = mk_neg phi1
           method fand phi1 phi2 = mk_and phi1 phi2
           method for_ phi1 phi2 = mk_or phi1 phi2
           method fimply phi1 phi2 = mk_imply phi1 phi2
           method fiff phi1 phi2 = mk_iff phi1 phi2
           method fxor phi1 phi2 = mk_xor phi1 phi2

           method fbind binder senv phi1 =
             let senv', _ = refresh_sort_env_list ~prefix ~taken senv in
             let raw, bools, calls = alpha_maps senv senv' in
             mk_bind binder senv' (alpha_rename_vars raw bools calls phi1)

           method fletrec funcs phi1 =
             let funcs' =
               List.map funcs ~f:(fun def ->
                   let args, _ =
                     refresh_sort_env_list ~prefix ~taken def.args
                   in
                   let raw, bools, calls = alpha_maps def.args args in
                   { def with args; body = alpha_rename_vars raw bools calls def.body })
             in
             mk_letrec funcs' phi1

           method flet x sort def body =
             mk_let_formula x sort (Term.aconv_tvar ~prefix def) body
        end)

  (* The ordinary scalar fast path retains the legacy bottom-up fresh draws,
     then carries three lexical maps to each atom in one pass. Raw variables,
     nullary Boolean aliases and exact callable signatures shadow separately:
     an Int binder never shadows an outer Boolean alias or function head.
     The fallback and normalised drivers use the same namespace-aware walker
     for a binder's body. The caller's freshness condition prevents capture;
     none of these scope maps draws an additional global name. *)
  let aconv_tvar ?(prefix = None) phi =
    if not (renames_by_names_only phi) then aconv_tvar_by_binder ~prefix phi
    else
      let taken = lazy (names_spelled_in phi) in
      let taken x = Set.mem (Lazy.force taken) x in
      let k =
        fold phi
          ~f:
            (object
               method fatom atom =
                 let atom = Atom.aconv_tvar ~prefix atom in
                 fun (raw, bools, calls) ->
                   if Map.Poly.is_empty raw && Map.Poly.is_empty bools
                      && Map.Poly.is_empty calls then mk_atom atom
                   else alpha_rename_vars raw bools calls (mk_atom atom)

               method fnot k1 ren = mk_neg (k1 ren)
               method fand k1 k2 ren = mk_and (k1 ren) (k2 ren)
               method for_ k1 k2 ren = mk_or (k1 ren) (k2 ren)
               method fimply k1 k2 ren = mk_imply (k1 ren) (k2 ren)
               method fiff k1 k2 ren = mk_iff (k1 ren) (k2 ren)
               method fxor k1 k2 ren = mk_xor (k1 ren) (k2 ren)

               method fbind binder senv k1 =
                 let senv', _ = refresh_sort_env_list ~prefix ~taken senv in
                 let raw1, bools1, calls1 = alpha_maps senv senv' in
                 fun (raw, bools, calls) ->
                   let merge outer inner = Map.Poly.merge_skewed outer inner
                     ~combine:(fun ~key:_ _ inner -> inner) in
                   mk_bind binder senv'
                     (k1 (merge raw raw1, merge bools bools1, merge calls calls1))

               (* outside the class, never reached *)
               method fletrec _ _ = assert false
               method flet _ _ _ _ = assert false
            end)
      in
      k (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)

  (* [aconv_tvar_shared phi] returns what [aconv_tvar phi] returns, value for
     value and draw for draw, but a part of [phi] that holds no binder and that
     no renaming reaches is returned as itself, and a binder-free part under a
     renaming is renamed once per renaming however many paths lead to it.
     Why: [aconv_tvar] rebuilds every node of a formula as a tree, so a body
     whose argument terms an earlier substitution shared (the pass-through
     inlining of the muCLP optimizer) was copied once per path, per
     occurrence.  How it stays exact: a binder-free subformula ([binder_free]:
     no quantifier, [let], recursive definition, fixpoint predicate or array
     lambda, in a formula or in a term, embedded formulas included) draws no
     name in [aconv_tvar] and is rebuilt there with the same parts and the
     only [info] there is, so it is equal to itself; the other nodes are
     handled as [aconv_tvar]'s ordinary path handles them, in the order its
     fold evaluates them (a connective's right operand before its left, a
     quantifier's body before its own fresh names), so the draws come in the
     same order with the same names to avoid.  Outside the class
     [renames_by_names_only] it is [aconv_tvar]. *)
  let aconv_tvar_shared phi =
    let names_only_tbl = PhysMemo.create () in
    let rec names_only phi =
      PhysMemo.memo names_only_tbl phi () () (fun () ->
          match phi with
          | Atom (Atom.App (Predicate.(Var _ | Psym _), args, _), _) ->
              List.for_all args ~f:names_only_term
          | Atom (Atom.App (Predicate.Fixpoint _, _, _), _) -> false
          | Atom ((Atom.True _ | Atom.False _), _) -> true
          | UnaryOp (_, phi, _) -> names_only phi
          | BinaryOp (_, phi1, phi2, _) -> names_only phi1 && names_only phi2
          | Bind ((Forall | Exists), _, phi, _) -> names_only phi
          | Bind (Random _, _, _, _) | LetRec _ | LetFormula _ -> false)
    and names_only_term t =
      PhysMemo.memo names_only_tbl t () () (fun () ->
          match t with
          | Term.Var _ -> true
          | Term.FunApp (T_bool.Formula phi, args, _) ->
              names_only phi && List.for_all args ~f:names_only_term
          | Term.FunApp (_, args, _) -> List.for_all args ~f:names_only_term
          | Term.LetTerm (_, _, def, body, _) ->
              names_only_term def && names_only_term body)
    in
    if not (names_only phi) then aconv_tvar phi
    else
      (* the names [aconv_tvar] avoids, asked by membership only *)
      let taken = lazy (names_spelled_in_mem phi) in
      let taken x = (Lazy.force taken) x in
      let free_tbl = PhysMemo.create () in
      let rec free phi =
        PhysMemo.memo free_tbl phi () () (fun () ->
            match phi with
            | Atom (atm, _) -> free_atom atm
            | UnaryOp (_, phi1, _) -> free phi1
            | BinaryOp (_, phi1, phi2, _) -> free phi1 && free phi2
            | Bind _ | LetRec _ | LetFormula _ -> false)
      and free_atom = function
        | Atom.True _ | Atom.False _ -> true
        | Atom.App (Predicate.Fixpoint _, _, _) -> false
        | Atom.App (_, args, _) -> List.for_all args ~f:free_term
      and free_term t =
        PhysMemo.memo free_tbl t () () (fun () ->
            match t with
            | Term.Var _ -> true
            | Term.FunApp (T_bool.Formula phi, args, _) ->
                free phi && List.for_all args ~f:free_term
            | Term.FunApp (T_array.ALambda _, _, _) -> false
            | Term.FunApp (_, args, _) -> List.for_all args ~f:free_term
            | Term.LetTerm _ -> false)
      in
      (* a binder-free [phi] under the renaming [ren], as [aconv_tvar]'s fold
         rebuilds it: each atom renamed by [alpha_rename_vars], the
         connectives rebuilt; remembered per node and renaming *)
      let ren_tbl = PhysMemo.create () in
      let rec apply_free ((raw, bools, calls) as ren) phi =
        if Map.Poly.is_empty raw && Map.Poly.is_empty bools
           && Map.Poly.is_empty calls
        then phi
        else
          PhysMemo.memo ren_tbl phi ren () (fun () ->
              match phi with
              | Atom _ -> alpha_rename_vars raw bools calls phi
              | UnaryOp (Not, phi1, _) -> mk_neg (apply_free ren phi1)
              | BinaryOp (op, phi1, phi2, _) ->
                  let phi2' = apply_free ren phi2 in
                  let phi1' = apply_free ren phi1 in
                  mk_binop op phi1' phi2'
              | _ -> assert false (* not binder-free *))
      in
      let rec go phi =
        if free phi then fun ren -> apply_free ren phi
        else
          match phi with
          | Atom (atom, _) ->
              let atom = Atom.aconv_tvar ~prefix:None atom in
              fun (raw, bools, calls) ->
                if Map.Poly.is_empty raw && Map.Poly.is_empty bools
                   && Map.Poly.is_empty calls then mk_atom atom
                else alpha_rename_vars raw bools calls (mk_atom atom)
          | UnaryOp (Not, phi1, _) ->
              let k1 = go phi1 in
              fun ren -> mk_neg (k1 ren)
          | BinaryOp (op, phi1, phi2, _) ->
              let k2 = go phi2 in
              let k1 = go phi1 in
              fun ren -> mk_binop op (k1 ren) (k2 ren)
          | Bind (binder, senv, phi1, _) ->
              let k1 = go phi1 in
              let senv', _ = refresh_sort_env_list ~prefix:None ~taken senv in
              let raw1, bools1, calls1 = alpha_maps senv senv' in
              fun (raw, bools, calls) ->
                let merge outer inner = Map.Poly.merge_skewed outer inner
                  ~combine:(fun ~key:_ _ inner -> inner) in
                mk_bind binder senv'
                  (k1 (merge raw raw1, merge bools bools1, merge calls calls1))
          (* outside the class, never reached *)
          | LetRec _ | LetFormula _ -> assert false
      in
      (go phi) (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)

  (* [aconv_tvar_norm next phi] renames every quantifier, [let] and
     [define-fun-rec] argument binder of [phi] to names drawn from [next], with
     the contract of [Term.aconv_tvar_norm]: the result is alpha-equivalent to
     [phi] provided no name [next] returns occurs in [phi], and alpha-variants
     give the same result from the same state of [next]; an array lambda's
     binder is not renamed. *)
  let aconv_tvar_norm next =
    fold
      ~f:
        (object
           method fatom atom = mk_atom (Atom.aconv_tvar_norm next atom)
           method fnot phi1 = mk_neg phi1
           method fand phi1 phi2 = mk_and phi1 phi2
           method for_ phi1 phi2 = mk_or phi1 phi2
           method fimply phi1 phi2 = mk_imply phi1 phi2
           method fiff phi1 phi2 = mk_iff phi1 phi2
           method fxor phi1 phi2 = mk_xor phi1 phi2

           method fbind binder senv phi1 =
             let senv', _ = refresh_sort_env_list_norm next senv in
             let raw, bools, calls = alpha_maps senv senv' in
             mk_bind binder senv' (alpha_rename_vars raw bools calls phi1)

           method fletrec funcs phi1 =
             let funcs' =
               List.map funcs ~f:(fun def ->
                   let args, _ = refresh_sort_env_list_norm next def.args in
                   let raw, bools, calls = alpha_maps def.args args in
                   { def with args; body = alpha_rename_vars raw bools calls def.body })
             in
             mk_letrec funcs' phi1

           (* the definition is outside the binder's scope: normalised on
              its own, and not renamed with the binder *)
           method flet x sort def body =
             let def = Term.aconv_tvar_norm next def in
             let x' = next () in
             let raw, bools, calls = alpha_maps [x, sort] [x', sort] in
             mk_let_formula x' sort def (alpha_rename_vars raw bools calls body)
        end)

  (* [aconv_tvar_norm_scoped next phi] renames every quantifier, [let] and
     recursive-definition argument binder of [phi], embedded formulas
     included, to names drawn from [next], in one top-down pass that carries
     the renaming of the enclosing binders in the three namespaces of
     [alpha_rename_term_vars] (raw variables, nullary Boolean aliases, exact
     callable signatures); a binder rebinds in the namespaces its sort puts
     it in, as [alpha_maps] does.  Each node is visited once, whereas
     [aconv_tvar_norm] renames the whole body at every binder, which is
     quadratic in the length of a [let] chain.
     Assumes: no name [next] returns occurs in [phi], free or bound.
     Guarantees: the result is alpha-equivalent to [phi] (every binder gets a
     name occurring nowhere else, so nothing is captured); the draws are made
     in pre-order, a [let]'s definition before its binder, so two
     alpha-variants give the same result from the same state of [next].  The
     names and their order differ from [aconv_tvar_norm]'s, so the results of
     the two are not interchangeable as keys.  Unlike [aconv_tvar_norm], no
     node is reshaped: a [let] in formula position stays one.
     Left as they are: the binder of [T_array.ALambda] (kept globally fresh;
     it only shadows) and the name of a recursive definition (it only
     shadows). *)
  let aconv_tvar_norm_scoped next phi =
    let rebind (raw, bools, calls) params =
      let params', _ = refresh_sort_env_list_norm next params in
      let raw1, bools1, calls1 = alpha_maps params params' in
      let over outer inner =
        Map.Poly.merge_skewed outer inner ~combine:(fun ~key:_ _ inner -> inner)
      in
      (params', (over raw raw1, over bools bools1, over calls calls1))
    in
    let shadow (raw, bools, calls) params =
      List.fold params ~init:(raw, bools, calls)
        ~f:(fun (raw, bools, calls) (x, sort) ->
        (Map.Poly.remove raw x,
         (if Term.is_bool_sort sort then Map.Poly.remove bools x else bools),
         if Sort.is_arrow sort then Map.Poly.remove calls (x, sort) else calls))
    in
    let local_preds (raw, bools, calls) defs =
      List.fold defs ~init:(raw, bools, calls) ~f:(fun (raw, bools, calls) def ->
        let x = Ident.pvar_to_tvar def.name in
        let full = Sort.mk_fun (List.map def.args ~f:snd @ [T_bool.SBool]) in
        (raw,
         (if List.is_empty def.args then Map.Poly.remove bools x else bools),
         Map.Poly.remove calls (x, full)))
    in
    let rec term ((raw, _, calls) as env) = function
      | Term.Var (x, sort, info) ->
          Term.mk_var ~info (Option.value (Map.Poly.find raw x) ~default:x) sort
      | Term.FunApp (T_bool.Formula phi, args, info) ->
          let phi = formula env phi in
          Term.mk_fsym_app ~info (T_bool.Formula phi) (List.map args ~f:(term env))
      | Term.FunApp ((T_array.ALambda ((x, sort), _) as sym), args, info) ->
          let env = shadow env [x, sort] in
          Term.mk_fsym_app ~info sym (List.map args ~f:(term env))
      | Term.FunApp (sym, args, info) ->
          let sym = match sym with
            | FVar (x, sargs, sret) when not (List.is_empty sargs) ->
                let full = Sort.mk_fun (sargs @ [sret]) in
                FVar ((Option.value (Map.Poly.find calls (x, full)) ~default:x), sargs, sret)
            | sym -> sym in
          Term.mk_fsym_app ~info sym (List.map args ~f:(term env))
      | Term.LetTerm (x, sort, def, body, info) ->
          let def = term env def in
          let params, env = rebind env [x, sort] in
          Term.mk_let_term ~info (fst (List.hd_exn params)) sort def (term env body)
    and formula env = function
      | Atom (atm, info) -> mk_atom ~info (atom env atm)
      | UnaryOp (op, phi, info) -> UnaryOp (op, formula env phi, info)
      | BinaryOp (op, left, right, info) ->
          let left = formula env left in
          BinaryOp (op, left, formula env right, info)
      | Bind (binder, params, phi, info) ->
          let binder = map_binder_terms binder ~f:(term env) in
          let params, env = rebind env params in
          Bind (binder, params, formula env phi, info)
      | LetFormula (x, sort, def, phi, info) ->
          let def = term env def in
          let params, env = rebind env [x, sort] in
          LetFormula (fst (List.hd_exn params), sort, def, formula env phi, info)
      | LetRec (defs, phi, info) ->
          let env = local_preds env defs in
          let defs = List.map defs ~f:(definition env) in
          LetRec (defs, formula env phi, info)
    and definition env def =
      let args, env = rebind env def.args in
      { def with args; body = formula env def.body }
    and atom ((_, bools, calls) as env) = function
      | Atom.App (pred, args, info) ->
          let pred = match pred with
            | Predicate.Var (p, []) when List.is_empty args ->
                Predicate.Var
                  ((match Map.Poly.find bools (Ident.pvar_to_tvar p) with
                    | Some x -> Ident.tvar_to_pvar x | None -> p), [])
            | Predicate.Var (p, sorts) when not (List.is_empty sorts) ->
                let x = Ident.pvar_to_tvar p in
                let full = Sort.mk_fun (sorts @ [T_bool.SBool]) in
                Predicate.Var
                  ((match Map.Poly.find calls (x, full) with
                    | Some x -> Ident.tvar_to_pvar x | None -> p), sorts)
            | Predicate.Fixpoint def ->
                Predicate.Fixpoint (definition (local_preds env [def]) def)
            | pred -> pred
          in
          Atom.mk_app ~info pred (List.map args ~f:(term env))
      | atm -> atm
    in
    formula (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty) phi

  let aconv_pvar =
    fold
      ~f:
        (object
           method fatom atom = mk_atom (Atom.aconv_pvar atom)
           method fnot phi1 = mk_neg phi1
           method fand phi1 phi2 = mk_and phi1 phi2
           method for_ phi1 phi2 = mk_or phi1 phi2
           method fimply phi1 phi2 = mk_imply phi1 phi2
           method fiff phi1 phi2 = mk_iff phi1 phi2
           method fxor phi1 phi2 = mk_xor phi1 phi2

           method fbind binder senv phi1 =
             mk_bind binder senv phi1 (* ToDo: fix bug? *)

           method fletrec funcs phi1 =
             let ren =
               Map.Poly.of_alist_exn
               @@ List.map funcs ~f:(fun def ->
                   (def.name, Ident.mk_fresh_pvar ()))
             in
             let funcs' =
               List.map funcs ~f:(fun def ->
                   {
                     def with
                     name = Map.Poly.find_exn ren def.name;
                     body = rename_pvars ren def.body;
                   })
             in
             mk_letrec funcs' @@ rename_pvars ren phi1

           method flet x sort def body =
             mk_let_formula x sort (Term.aconv_pvar def) body
        end)

  let rec subst_sorts map = function
    | Atom (atom, info) -> Atom (Atom.subst_sorts map atom, info)
    | UnaryOp (op, phi, info) -> UnaryOp (op, subst_sorts map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, subst_sorts map phi1, subst_sorts map phi2, info)
    | Bind (Random rand, bounds, phi, info) ->
        Bind
          ( Random (Rand.subst_sorts map rand),
            subst_sorts_bounds map bounds,
            subst_sorts map phi,
            info )
    | Bind (binder, bounds, phi, info) ->
        Bind (binder, subst_sorts_bounds map bounds, subst_sorts map phi, info)
    | LetRec (funcs, phi, info) ->
        let funcs' =
          List.map funcs ~f:(fun def ->
              {
                def with
                args = subst_sorts_bounds map def.args;
                body = subst_sorts map def.body;
              })
        in
        LetRec (funcs', subst_sorts map phi, info)
    | LetFormula (var, sort, def, body, info) ->
        LetFormula
          ( var,
            Term.subst_sorts_sort map sort,
            Term.subst_sorts map def,
            subst_sorts map body,
            info )

  let rec subst_conts map = function
    | Atom (atom, info) -> Atom (Atom.subst_conts map atom, info)
    | UnaryOp (op, phi, info) -> UnaryOp (op, subst_conts map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, subst_conts map phi1, subst_conts map phi2, info)
    | Bind (Random rand, bounds, phi, info) ->
        let bounds' =
          List.map bounds ~f:(fun (x, s) -> (x, Term.subst_conts_sort map s))
        in
        Bind
          ( Random (Rand.subst_conts map rand),
            bounds',
            subst_conts map phi,
            info )
    | Bind (binder, bounds, phi, info) ->
        Bind (binder, subst_conts_bounds map bounds, subst_conts map phi, info)
    | LetRec (funcs, phi, info) ->
        let funcs' =
          List.map funcs ~f:(fun def ->
              {
                def with
                args = subst_conts_bounds map def.args;
                body = subst_conts map def.body;
              })
        in
        LetRec (funcs', subst_conts map phi, info)
    | LetFormula (var, sort, def, body, info) ->
        LetFormula
          ( var,
            Term.subst_conts_sort map sort,
            Term.subst_conts map def,
            subst_conts map body,
            info )

  let rec subst_opsigs map = function
    | Atom (atom, info) -> Atom (Atom.subst_opsigs map atom, info)
    | UnaryOp (op, phi, info) -> UnaryOp (op, subst_opsigs map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, subst_opsigs map phi1, subst_opsigs map phi2, info)
    | Bind (Random rand, bounds, phi, info) ->
        let bounds' =
          List.map bounds ~f:(fun (x, s) -> (x, Term.subst_opsigs_sort map s))
        in
        Bind
          ( Random (Rand.subst_opsigs map rand),
            bounds',
            subst_opsigs map phi,
            info )
    | Bind (binder, bounds, phi, info) ->
        Bind (binder, subst_opsigs_bounds map bounds, subst_opsigs map phi, info)
    | LetRec (funcs, phi, info) ->
        let funcs' =
          List.map funcs ~f:(fun def ->
              {
                def with
                args = subst_opsigs_bounds map def.args;
                body = subst_opsigs map def.body;
              })
        in
        LetRec (funcs', subst_opsigs map phi, info)
    | LetFormula (var, sort, def, body, info) ->
        LetFormula
          ( var,
            Term.subst_opsigs_sort map sort,
            Term.subst_opsigs map def,
            subst_opsigs map body,
            info )

  let subst_sorts_pred sub (x, phi) = (x, subst_sorts sub phi)
  let apply_pred (x, phi) t = subst (Map.Poly.singleton x t) phi

  (** Construction *)

  let insert_let_formula var sort def info phi =
    let occupied = names_spelled_in phi in
    if Set.mem occupied var then
      let occupied = Set.union occupied (names_spelled_in (eq def def)) in
      let var' = Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
          ~taken:(Set.mem occupied) () in
      let raw = Map.Poly.singleton var var' in
      let bools = if Term.is_bool_sort sort then raw else Map.Poly.empty in
      let calls = if Sort.is_arrow sort then
          Map.Poly.singleton (var, sort) var' else Map.Poly.empty in
      LetFormula (var', sort, def,
        alpha_rename_vars ~raw_sorts:(Map.Poly.singleton var sort)
          raw bools calls phi, info)
    else phi

  (** Transformation *)

  let reduce_sort_map (senv, phi) =
    let fvs = fvs_of phi in
    (Map.Poly.filter_keys senv ~f:(Set.mem fvs), phi)
  (*let refresh_tvar (phi: Formula.t) =
    let map =
      Map.of_set_exn @@
      Set.Poly.map ~f:(fun (t, s) -> (t, Term.mk_fresh_var s)) @@
      term_sort_env_of phi in
    Formula.subst map phi*)

  let complete_psort map = map_atom ~f:(Atom.complete_psort map >> mk_atom)
  (*ToDo:support LetRec*)

  (* In a scope of [with_shared_subst], a node met again under the same map
     (both physically the same) is not rebuilt: [complete_tsort] of a node is
     a function of the node and the map, and a result is remembered only when
     computing it drew no fresh name ([PhysMemo.memo]), so the values and the
     draws are those without the scope; only the sharing differs.  Without it
     the connectives above the atoms of a body the optimizer's inlining shares
     on many paths were rebuilt once per path, a tree of the shared body. *)
  let rec complete_tsort map phi =
    match Stdlib.Domain.DLS.get subst_scope with
    | None -> complete_tsort_node map phi
    | Some tb ->
        PhysMemo.memo tb.st_tsort phi map () (fun () ->
            complete_tsort_node map phi)

  and complete_tsort_node map = function
    | Atom (atom, info) -> Atom (Atom.subst map atom, info)
    | UnaryOp (op, phi, info) -> UnaryOp (op, complete_tsort map phi, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp (op, complete_tsort map phi1, complete_tsort map phi2, info)
    | Bind (binder, args, phi, info) ->
        let map' =
          Set.fold ~init:map (Set.Poly.of_list args) ~f:(fun map (x, sort) ->
              Map.Poly.update map x ~f:(fun _ -> Term.mk_var x sort))
        in
        Bind
          ( map_binder_terms binder ~f:(Term.subst map),
            args,
            complete_tsort map' phi,
            info )
    | LetRec _ -> failwith "LetRec in this position is not supported."
    | LetFormula (var, sort, def, body, info) ->
        of_bool_term @@ Term.complete_tsort map
        @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

  let rec rm_quant ?(forall = true) = function
    | Atom (atom, info) -> (Set.Poly.empty, Atom (atom, info))
    | UnaryOp (Not, phi, info) ->
        let senv, phi' = rm_quant ~forall:(not forall) phi in
        (senv, UnaryOp (Not, phi', info))
    | BinaryOp (((And | Or) as op), phi1, phi2, info) ->
        let senv1, phi1' = rm_quant ~forall phi1 in
        let senv2, phi2' = rm_quant ~forall phi2 in
        (Set.union senv1 senv2, BinaryOp (op, phi1', phi2', info))
    | BinaryOp (Imply, phi1, phi2, info) ->
        let senv1, phi1' = rm_quant ~forall:(not forall) phi1 in
        let senv2, phi2' = rm_quant ~forall phi2 in
        (Set.union senv1 senv2, BinaryOp (Imply, phi1', phi2', info))
    | BinaryOp ((Xor | Iff), _phi1, _phi2, _info) ->
        failwith "not supported @ 1"
    | Bind (Forall, senv, phi, _) ->
        if forall then
          let senv', phi' = rm_quant ~forall phi in
          (Set.union (Set.Poly.of_list senv) senv', phi')
        else
          (Set.Poly.empty, mk_forall senv phi (*failwith "not supported @ 2"*))
    | Bind (Exists, senv, phi, _) ->
        if not forall then
          let senv', phi' = rm_quant ~forall phi in
          (Set.union (Set.Poly.of_list senv) senv', phi')
        else
          (Set.Poly.empty, mk_exists senv phi (*failwith "not supported @ 3"*))
    | Bind (_, _, _, _) -> failwith "unimplemented"
    | LetRec (_, _, _) -> failwith "unimplemented"
    | LetFormula (var, sort, def, body, info) ->
        (* ToDo: assume there is no quantifiers in def *)
        let senv, body' = rm_quant ~forall body in
        (senv, LetFormula (var, sort, def, body', info))

  (* [rm_quant_shared ?forall phi]: [rm_quant ?forall phi] with each
     connective's result computed once by physical identity in [tbl]
     ([PhysMemo.memo], keyed by the node with the polarity as its context: a
     node met under both polarities keeps the latest one's result; one table
     per call when not given, and a caller may pass one table for several
     formulas).  The same value: [rm_quant] of a node is a function of the
     node and the polarity (it draws no name and reads no state), and each
     node is rebuilt from the same parts in the same way.  An atom is
     returned as it is, not copied ([rm_quant] rebuilds it from its own
     fields, an equal value) and not entered in the table, whose entry would
     cost more words than the copy it saves.  Why: [rm_quant] walks its
     argument as a tree and rebuilds a shared node once per path, so its
     result shares nothing with its input and can be larger than the input's
     graph: the muCLP reduction asks it of every body, which the optimizer's
     inlining shares on many paths, and the predicate eliminator of every
     formula of a round, where one SV-COMP input's copy took 132.7 M words
     against an input graph of 83.1 M. *)
  let rm_quant_shared ?tbl ?(forall = true) phi =
    let tbl = match tbl with Some t -> t | None -> PhysMemo.create () in
    let rec go forall phi =
      match phi with
      | Atom _ -> (Set.Poly.empty, phi)
      | _ -> PhysMemo.memo tbl phi forall () (fun () -> node forall phi)
    and node forall = function
      | Atom (atom, info) -> (Set.Poly.empty, Atom (atom, info))
      | UnaryOp (Not, phi, info) ->
          let senv, phi' = go (not forall) phi in
          (senv, UnaryOp (Not, phi', info))
      | BinaryOp (((And | Or) as op), phi1, phi2, info) ->
          let senv1, phi1' = go forall phi1 in
          let senv2, phi2' = go forall phi2 in
          (Set.union senv1 senv2, BinaryOp (op, phi1', phi2', info))
      | BinaryOp (Imply, phi1, phi2, info) ->
          let senv1, phi1' = go (not forall) phi1 in
          let senv2, phi2' = go forall phi2 in
          (Set.union senv1 senv2, BinaryOp (Imply, phi1', phi2', info))
      | phi -> (
          match phi with
          | Bind (Forall, senv, phi1, _) when forall ->
              let senv', phi' = go forall phi1 in
              (Set.union (Set.Poly.of_list senv) senv', phi')
          | Bind (Exists, senv, phi1, _) when not forall ->
              let senv', phi' = go forall phi1 in
              (Set.union (Set.Poly.of_list senv) senv', phi')
          | LetFormula (var, sort, def, body, info) ->
              let senv, body' = go forall body in
              (senv, LetFormula (var, sort, def, body', info))
          | phi -> rm_quant ~forall phi)
    in
    go forall phi

  let rec move_to_front = function
    | Atom (atom, info) -> (mk_atom (Atom.move_to_front atom) ~info, [])
    | UnaryOp (Not, fml, info) ->
        let fml, boundss = move_to_front fml in
        ( mk_neg fml ~info,
          List.map boundss ~f:(fun (bind, bounds) ->
              (flip_quantifier bind, bounds)) )
    | BinaryOp (((And | Or) as binop), phi1, phi2, info) ->
        let phi1, boundss1 = move_to_front phi1 in
        let phi2, boundss2 = move_to_front phi2 in
        let rec merge = function
          | [], boundss | boundss, [] -> boundss
          | (binder1, bounds1) :: rest1, (binder2, bounds2) :: rest2 -> (
              match (binder1, binder2) with
              | Forall, Forall | Exists, Exists ->
                  (binder1, bounds1 @ bounds2) :: merge (rest1, rest2)
              | Forall, Exists | Exists, Forall ->
                  if List.length rest1 < List.length rest2 then
                    (binder2, bounds2)
                    :: merge ((binder1, bounds1) :: rest1, rest2)
                  else if List.length rest1 > List.length rest2 then
                    (binder1, bounds1)
                    :: merge (rest1, (binder2, bounds2) :: rest2)
                  else if Stdlib.(binder1 = Exists) then
                    (binder1, bounds1)
                    :: merge (rest1, (binder2, bounds2) :: rest2)
                  else
                    (binder2, bounds2)
                    :: merge ((binder1, bounds1) :: rest1, rest2)
              | _ ->
                  failwith
                  @@ sprintf
                       "cannot build one quantifier prefix for this formula: a \
                        %s quantifier and a %s quantifier meet under the same \
                        connective, and a probabilistic quantifier cannot be \
                        moved past a universal or an existential one, so no \
                        order of the two is equivalent to the original. \
                        Rewrite the input so that every probabilistic \
                        quantifier is innermost"
                       (str_of_binder binder1) (str_of_binder binder2))
        in
        (mk_binop binop phi1 phi2 ~info, merge (boundss1, boundss2))
    | BinaryOp (Imply, _phi1, _phi2, _info) -> failwith "imply not supported"
    | BinaryOp ((Xor | Iff), _phi1, _phi2, _info) ->
        failwith "xor/iff not supported"
    | Bind (binder, bounds, phi, _) ->
        let fml, boundss = move_to_front phi in
        let boundss =
          match (binder, boundss) with
          | _, [] -> [ (binder, bounds) ]
          | (Forall | Exists), (binder', bounds') :: boundss' ->
              if Stdlib.(binder = binder') then
                (binder, bounds @ bounds') :: boundss'
              else (binder, bounds) :: (binder', bounds') :: boundss'
          (* A probabilistic binder keeps its place.  Nothing is moved here:
             the quantifiers in [boundss] all came from *inside* this binder's
             body, so putting this block in front of them restores exactly the
             nesting the input had.  That matters because a probabilistic
             quantifier is a threshold on a probability rather than an ordinary
             quantifier, so it does not commute with a universal or an
             existential one, and any prefix that reordered it would mean
             something else.  Two adjacent probabilistic blocks are kept apart
             for the same reason: each carries its own distribution.
             This used to be a bare [assert false], on the assumption that a
             probabilistic quantifier is always innermost; it is not, and the
             inputs where it is outermost need no rewrite at all, only to be
             recorded in the order they are already in. *)
          | Random _, _ -> (binder, bounds) :: boundss
        in
        (fml, boundss)
    | LetRec (_, _, _) -> failwith "unimplemented"
    | LetFormula (_var, _sort, _def, _body, _info) -> failwith "unimplemented"

  (* Prenexing pulls each binder over the connectives above it, which is
     exact only when no two binders share a name and no binder's name occurs
     free elsewhere: [(exists y. A y) /\ (exists y. B y)] would otherwise
     become [exists y. A y /\ B y], and [C y /\ exists y. B y] would capture
     the free [y].  So every binder is first renamed apart to a fresh name. *)
  let move_quantifiers_to_front fml =
    let fml, boundss = move_to_front @@ aconv_tvar fml in
    List.fold_right boundss ~init:fml ~f:(fun (bind, bounds) ->
        mk_bind_if_bounded bind bounds)

  let elim_neq = map_atom ~f:Atom.elim_neq
  let elim_ite = map_atom ~f:Atom.elim_ite
  let elim_min_max idx = map_atom ~f:(Atom.elim_min_max idx >> mk_atom)

  (* [elim_min_max_list_at ~pos ~neg phi]: the formulas obtained from [phi] by
     replacing every application of [min] or [max] by one of its arguments,
     over every combination ([Term.elim_min_max_list] for each atom, products
     across connectives), without duplicates.  [pos] says that [phi] may be
     read positively (its truth is what is wanted), [neg] that it may be read
     negatively (under a negation, on the left of an implication, under [<=>]
     or exclusive or).
     GUARANTEES, for every valuation of [phi]'s free variables: with [pos],
     the conjunction of the list implies [phi]; with [neg], [phi] implies the
     disjunction of the list.  With both, [phi] is equivalent to one of them at
     each valuation, which is what a formula used as a value (a conditional's
     guard) needs.  Why the polarity: without a binder each application
     attains one of its arguments, so [phi] is one combination at each
     valuation and both properties hold.  A binder whose truth is a
     conjunction over its range -- [forall] read positively, [exists] read
     negatively -- commutes with the conjunction of the combinations, so the
     split under it stays sound.  An [exists] read positively (a [forall] read
     negatively) does not: each combination may take its own witness, and
     [exists y. max y (1 - y) <= 1/4] is false (the maximum is at least
     [1/2]) while [exists y. y <= 1/4] and [exists y. 1 - y <= 1/4] both hold.
     There, and under a probabilistic binder, every application that mentions
     a bound variable is first written as the conditional it equals
     ([Term.ite_of_min_max_on]) and is not split; an application that does
     not mention one attains the same argument across the whole range and is
     split as before.  The same rule as for an array lambda in
     [Term.elim_min_max_list]. *)
  let elim_min_max_list_at ~pos ~neg phi =
    let rec all ~pos ~neg = function
      | Atom (atm, info) ->
          List.map (Atom.elim_min_max_list atm) ~f:(fun atm -> Atom (atm, info))
      | UnaryOp ((Not as op), phi, info) ->
          List.map (all ~pos:neg ~neg:pos phi) ~f:(fun phi ->
              UnaryOp (op, phi, info))
      | BinaryOp (op, phi1, phi2, info) ->
          let (pos1, neg1), (pos2, neg2) =
            match op with
            | And | Or -> ((pos, neg), (pos, neg))
            | Imply -> ((neg, pos), (pos, neg))
            | Iff | Xor -> ((true, true), (true, true))
          in
          List.concat_map (all ~pos:pos1 ~neg:neg1 phi1) ~f:(fun phi1 ->
              List.map (all ~pos:pos2 ~neg:neg2 phi2) ~f:(fun phi2 ->
                  BinaryOp (op, phi1, phi2, info)))
      | Bind (b, senv, phi, info) ->
          let one_witness_per_combination =
            match b with Forall -> neg | Exists -> pos | Random _ -> true
          in
          let phi =
            if one_witness_per_combination then
              map_term phi
                ~f:
                  (Term.ite_of_min_max_on
                     (Set.Poly.of_list (List.map senv ~f:fst)))
            else phi
          in
          List.map (all ~pos ~neg phi) ~f:(fun phi -> Bind (b, senv, phi, info))
      | LetFormula (var, sort, def, body, info) ->
          List.concat_map (Term.elim_min_max_list def) ~f:(fun def ->
              List.map (all ~pos ~neg body) ~f:(fun body ->
                  LetFormula (var, sort, def, body, info)))
      | LetRec _ as phi -> [ phi ]
    in
    List.dedup_and_sort ~compare:Stdlib.compare (all ~pos ~neg phi)

  (* [phi] read positively: the conjunction of the list implies [phi] (an
     obligation to be proved valid, such as a bound query) *)
  let elim_min_max_list phi = elim_min_max_list_at ~pos:true ~neg:false phi

  let elim_pvars unknowns =
    map_atom ~f:(function
      | Atom.App (Predicate.Var (pvar, []), [], _) as atom ->
          if Set.mem unknowns (Ident.pvar_to_tvar pvar) then mk_atom atom
          else of_bool_term (Term.mk_var (Ident.pvar_to_tvar pvar) T_bool.SBool)
      | Atom.App (pred, args, _) ->
          mk_atom @@ Atom.mk_app pred
          @@ List.map args ~f:(Term.elim_pvars unknowns)
      | (Atom.True _ | Atom.False _) as atom -> mk_atom atom)

  let rec elim_redundant_quantifiers = function
    | LetFormula (var, sort, def, body, info) ->
        LetFormula (var, sort, def, elim_redundant_quantifiers body, info)
    | UnaryOp (op, phi1, info) ->
        UnaryOp (op, elim_redundant_quantifiers phi1, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp
          ( op,
            elim_redundant_quantifiers phi1,
            elim_redundant_quantifiers phi2,
            info )
    | Bind (binder, bounds, phi1, info) ->
        let phi1 = elim_redundant_quantifiers phi1 in
        let ftv = fvs_of phi1 in
        let bounds = List.filter ~f:(fst >> Set.mem ftv) bounds in
        mk_bind_if_bounded binder bounds phi1 ~info
    | Atom (_, _) as phi -> phi (* TODO *)
    | LetRec _ -> failwith "unimplemented"

  (* [elim_redundant_quantifiers_in tbl phi]: [elim_redundant_quantifiers
     phi] with each node's result remembered in [tbl] by physical identity
     ([PhysMemo.memo]), so a node met again, in [phi] or in another formula
     given the same table, is not rebuilt.  The same value: the result of a
     node is a function of the node alone (the pass reads only the node's
     free variables and draws no name), and each node is rebuilt from the
     same parts.  Why: the pass walks its argument as a tree, and on the
     problem MuVal's second optimizer round starts from (a dual whose bodies
     share the inlined parts) it turned 42,854 blocks into 16.6 million. *)
  let elim_redundant_quantifiers_in tbl phi =
    let rec go phi =
      match phi with
      | Atom (_, _) -> phi
      | _ -> PhysMemo.memo tbl phi () () (fun () -> node phi)
    and node = function
      | LetFormula (var, sort, def, body, info) ->
          LetFormula (var, sort, def, go body, info)
      | UnaryOp (op, phi1, info) -> UnaryOp (op, go phi1, info)
      | BinaryOp (op, phi1, phi2, info) ->
          BinaryOp (op, go phi1, go phi2, info)
      | Bind (binder, bounds, phi1, info) ->
          let phi1 = go phi1 in
          let ftv = fvs_of phi1 in
          let bounds = List.filter ~f:(fst >> Set.mem ftv) bounds in
          mk_bind_if_bounded binder bounds phi1 ~info
      | Atom (_, _) as phi -> phi
      | LetRec _ -> failwith "unimplemented"
    in
    go phi

  (* inlining let-definitions under a binder must not let a definition's free
     variable be captured by that binder:
     rename the clashing bound variables to fresh names *)

  (** eliminate let-binding that contains an unknown to be synthesized *)
  (* as [Term]'s *)
  let same_let_sort left right =
    phys_equal left right
    || sort_keys_meet (Datatype.structural_sort_key left)
         (Datatype.structural_sort_key right)

  let prepare_let_binding map ((var, sort) as bind) body =
    match Map.Poly.find map var with
    | Some value when not (same_let_sort sort (Term.sort_of value)) ->
        let bind, body, map =
          Term.scope_let_defs map bind (T_bool.of_formula body) in
        (bind, of_bool_term body, map)
    | _ -> (bind, body, map)

  let avoid_capture_by_let_defs map senv phi =
    let map = Map.Poly.filteri map ~f:(fun ~key ~data ->
        not (List.exists senv ~f:(fun (var, sort) ->
            Ident.tvar_equal var key && same_let_sort sort (Term.sort_of data)))) in
    if Map.Poly.is_empty map then (senv, phi, map)
    else
      let rf =
        Set.Poly.union_list @@ List.map (Map.Poly.data map) ~f:Term.fvs_of
      in
      let clash = List.filter senv ~f:(fun (x, _) ->
          Set.mem rf x || Map.Poly.mem map x) in
      if List.is_empty clash then (senv, phi, map)
      else
        let occupied = ref
          (Set.Poly.union_list
             (names_spelled_in phi :: rf :: Map.key_set map
              :: Set.Poly.of_list (List.map senv ~f:fst)
              :: List.map (Map.Poly.data map) ~f:(fun term ->
                   names_spelled_in (eq term term)))) in
        let rec fresh () =
          let x = Ident.mk_fresh_tvar () in
          if Set.mem !occupied x then fresh ()
          else (occupied := Set.add !occupied x; x)
        in
        let ren =
          Map.Poly.of_alist_exn
          @@ List.map clash ~f:(fun (x, _) -> (x, fresh ()))
        in
        let bools, calls = List.fold clash
            ~init:(Map.Poly.empty, Map.Poly.empty)
            ~f:(fun (bools, calls) (x, sort) ->
              let target = Map.Poly.find_exn ren x in
              ((if Term.is_bool_sort sort then
                  Map.Poly.set bools ~key:x ~data:target else bools),
               if Sort.is_arrow sort then
                 Map.Poly.set calls ~key:(x, sort) ~data:target else calls))
        in
        ( List.map senv ~f:(fun (x, s) ->
              ((match Map.Poly.find ren x with Some x' -> x' | None -> x), s)),
          alpha_rename_vars ~raw_sorts:(Map.Poly.of_alist_exn clash)
            ren bools calls phi,
          map )

  let rec elim_let_with_unknowns ?(map = Map.Poly.empty) unknowns t =
    match Stdlib.Domain.DLS.get let_pass_scope with
    | None -> elim_let_with_unknowns_node ~map unknowns t
    | Some tb ->
        PhysMemo.memo tb.elu_fmls t map unknowns (fun () ->
            elim_let_with_unknowns_node ~map unknowns t)

  and elim_let_with_unknowns_node ~map unknowns = function
    | LetFormula (var, sort, def, body, info) ->
        let def' = Term.elim_let_with_unknowns ~map unknowns def in
        if Set.are_disjoint (Term.fvs_of def') unknowns then
          let (var, sort), body, map =
            Term.scope_let_defs map (var, sort) (T_bool.of_formula body)
          in
          LetFormula
            (var, sort, def',
             elim_let_with_unknowns ~map unknowns (of_bool_term body), info)
        else
          let (var, _), body, map =
            prepare_let_binding map (var, sort) body in
          elim_let_with_unknowns
            ~map:(Map.Poly.set map ~key:var ~data:def')
            unknowns body
    | UnaryOp (op, phi1, info) ->
        UnaryOp (op, elim_let_with_unknowns ~map unknowns phi1, info)
    | BinaryOp (op, phi1, phi2, info) ->
        BinaryOp
          ( op,
            elim_let_with_unknowns ~map unknowns phi1,
            elim_let_with_unknowns ~map unknowns phi2,
            info )
    | Bind (binder, senv, phi1, info) ->
        let senv, phi1, map' = avoid_capture_by_let_defs map senv phi1 in
        (* an empty map as the one constant empty map: the same lookups,
           and one memo context for every binder that empties it *)
        let map' = if Map.Poly.is_empty map' then Map.Poly.empty else map' in
        Bind
          ( map_binder_terms binder
              ~f:(Term.elim_let_with_unknowns ~map unknowns),
            senv,
            elim_let_with_unknowns ~map:map' unknowns phi1,
            info )
    | Atom (Atom.App (Predicate.Var (Ident.Pvar var, []), [], _), _) as phi -> (
        match Map.Poly.find map (Ident.Tvar var) with
        | Some t when same_let_sort (Term.sort_of t) T_bool.SBool -> of_bool_term t
        | _ -> phi)
    | Atom (Atom.App (pred, args, info), info') ->
        let args' =
          List.map args ~f:(Term.elim_let_with_unknowns ~map unknowns)
        in
        Atom (Atom.mk_app ~info pred args', info')
    | Atom ((Atom.(True _ | False _) as atom), info) -> Atom (atom, info)
    | LetRec _ -> failwith "unimplemented"

  (* as [Term.elim_let], with the table [el_fmls] *)
  let rec elim_let ?(map = Map.Poly.empty) phi =
    match
      if Atomic.get share_elim_let then Stdlib.Domain.DLS.get let_pass_scope
      else None
    with
    | None -> elim_let_node ~map phi
    | Some tb ->
        PhysMemo.memo tb.el_fmls phi map () (fun () -> elim_let_node ~map phi)

  and elim_let_node ~map = function
    | LetFormula (var, sort, def, body, _) ->
        let def' = Term.elim_let ~map def in
        let (var, _), body, map =
          prepare_let_binding map (var, sort) body in
        elim_let ~map:(Map.Poly.set map ~key:var ~data:def') body
    (* as [Term.elim_let_node]: a node whose parts all come back physically
       unchanged is returned itself *)
    | UnaryOp (op, phi1, info) as phi ->
        let phi1' = elim_let ~map phi1 in
        if phys_equal phi1' phi1 then phi else UnaryOp (op, phi1', info)
    | BinaryOp (op, phi1, phi2, info) as phi ->
        (* right operand first, the order in which the constructor's
           arguments were evaluated before, so the draws come in that order *)
        let phi2' = elim_let ~map phi2 in
        let phi1' = elim_let ~map phi1 in
        if phys_equal phi1' phi1 && phys_equal phi2' phi2 then phi
        else BinaryOp (op, phi1', phi2', info)
    | Bind (binder, senv, phi1, info) as phi ->
        let senv', phi1', map' = avoid_capture_by_let_defs map senv phi1 in
        let phi1'' = elim_let ~map:map' phi1' in
        let binder' = map_binder_terms binder ~f:(Term.elim_let ~map) in
        if phys_equal senv' senv && phys_equal phi1'' phi1
           && List.for_all2_exn (binder_terms binder') (binder_terms binder)
                ~f:phys_equal
        then phi
        else Bind (binder', senv', phi1'', info)
    | Atom (Atom.App (Predicate.Var (Ident.Pvar var, []), [], _), _) as phi -> (
        match Map.Poly.find map (Ident.Tvar var) with
        | Some t when same_let_sort (Term.sort_of t) T_bool.SBool -> of_bool_term t
        | _ -> phi)
    | Atom (Atom.App (pred, args, info), info') as phi ->
        let args' = List.map args ~f:(Term.elim_let ~map) in
        if List.for_all2_exn args' args ~f:phys_equal then phi
        else Atom (Atom.mk_app ~info pred (*ToDo*) args', info')
    | Atom ((Atom.(True _ | False _) as atom), info) -> Atom (atom, info)
    | LetRec _ -> failwith "unimplemented"

  let rec has_no_let = function
    | LetFormula _ -> false
    | UnaryOp (_, phi1, _) -> has_no_let phi1
    | BinaryOp (_, phi1, phi2, _) -> has_no_let phi1 && has_no_let phi2
    | Bind (binder, _, phi1, _) ->
        has_no_let phi1
        && List.for_all (binder_terms binder) ~f:Term.has_no_let
    | Atom (atom, _) -> Atom.has_no_let atom
    | LetRec _ -> failwith "unimplemented"

  (* assume that the argument is normalized and alpha-renamed *)
  let rec elim_let_equisat = function
    | LetFormula (var, sort, def, body, _) ->
        let senv, body = elim_let_equisat body in
        ( Map.Poly.add_exn senv ~key:var ~data:sort,
          mk_and (eq (Term.mk_var var sort) def) body )
    | UnaryOp (Not, phi1, info) ->
        let senv, phi1 = elim_let_equivalid phi1 in
        (senv, UnaryOp (Not, phi1, info))
    | BinaryOp (Imply, phi1, phi2, info) ->
        let senv1, phi1 = elim_let_equivalid phi1 in
        let senv2, phi2 = elim_let_equisat phi2 in
        (Map.force_merge senv1 senv2, BinaryOp (Imply, phi1, phi2, info))
    | BinaryOp ((Iff | Xor), phi1, phi2, _info) as phi ->
        (* assume that phi does not contain a let-expression *)
        assert (has_no_let phi1 && has_no_let phi2);
        (Map.Poly.empty, phi)
    | BinaryOp (((And | Or) as op), phi1, phi2, info) ->
        let senv1, phi1 = elim_let_equisat phi1 in
        let senv2, phi2 = elim_let_equisat phi2 in
        (Map.force_merge senv1 senv2, BinaryOp (op, phi1, phi2, info))
    (* A binding may be lifted out through an existential only: under any
       other binder its definition may read the bound variables, and an
       existential lifted past a universal fixes one value for every instance
       ([exists v. forall x. v = d(x) /\ B] is not [forall x. let v = d(x) in
       B]; it is unsatisfiable as soon as [d] varies with [x]).  There the
       bindings are eliminated in place, as a universal block merged into the
       universal binder ([let v = d in B] is [forall v. v <> d \/ B]), or as
       an existential just inside a probabilistic one; either is exact. *)
    | Bind (Exists, bounds, phi1, info) ->
        let senv, phi1 = elim_let_equisat phi1 in
        (senv, mk_bind_if_bounded Exists bounds phi1 ~info)
    | Bind (Forall, bounds, phi1, info) ->
        let senv, phi1 = elim_let_equivalid phi1 in
        ( Map.Poly.empty,
          mk_bind_if_bounded Forall (bounds @ Map.Poly.to_alist senv) phi1 ~info
        )
    | Bind ((Random _ as binder), bounds, phi1, info) ->
        let senv, phi1 = elim_let_equisat phi1 in
        ( Map.Poly.empty,
          mk_bind_if_bounded binder bounds ~info
          @@ mk_bind_if_bounded Exists (Map.Poly.to_alist senv) phi1 )
    | Atom (_, _) as phi ->
        assert (has_no_let phi);
        (Map.Poly.empty, phi)
    | LetRec _ -> failwith "unimplemented"

  (* assume that the argument is normalized and alpha-renamed *)
  and elim_let_equivalid = function
    | LetFormula (var, sort, def, body, _) ->
        let senv, body = elim_let_equivalid body in
        ( Map.Poly.add_exn senv ~key:var ~data:sort,
          mk_or (neq (Term.mk_var var sort) def) body )
    | UnaryOp (Not, phi1, info) ->
        let senv, phi1 = elim_let_equisat phi1 in
        (senv, UnaryOp (Not, phi1, info))
    | BinaryOp (Imply, phi1, phi2, info) ->
        let senv1, phi1 = elim_let_equisat phi1 in
        let senv2, phi2 = elim_let_equivalid phi2 in
        (Map.force_merge senv1 senv2, BinaryOp (Imply, phi1, phi2, info))
    | BinaryOp ((Iff | Xor), phi1, phi2, _info) as phi ->
        (* assume that phi does not contain a let-expression *)
        assert (has_no_let phi1 && has_no_let phi2);
        (Map.Poly.empty, phi)
    | BinaryOp (((And | Or) as op), phi1, phi2, info) ->
        let senv1, phi1 = elim_let_equivalid phi1 in
        let senv2, phi2 = elim_let_equivalid phi2 in
        (Map.force_merge senv1 senv2, BinaryOp (op, phi1, phi2, info))
    (* the dual of [elim_let_equisat]'s binder cases: a universal binding is
       lifted out through a universal only, and eliminated in place under an
       existential (merged into it as [exists v. v = d /\ B]) or a
       probabilistic binder *)
    | Bind (Forall, bounds, phi1, info) ->
        let senv, phi1 = elim_let_equivalid phi1 in
        (senv, mk_bind_if_bounded Forall bounds phi1 ~info)
    | Bind (Exists, bounds, phi1, info) ->
        let senv, phi1 = elim_let_equisat phi1 in
        ( Map.Poly.empty,
          mk_bind_if_bounded Exists (bounds @ Map.Poly.to_alist senv) phi1 ~info
        )
    | Bind ((Random _ as binder), bounds, phi1, info) ->
        let senv, phi1 = elim_let_equivalid phi1 in
        ( Map.Poly.empty,
          mk_bind_if_bounded binder bounds ~info
          @@ mk_bind_if_bounded Forall (Map.Poly.to_alist senv) phi1 )
    | Atom (_, _) as phi ->
        assert (has_no_let phi);
        (Map.Poly.empty, phi)
    | LetRec _ -> failwith "unimplemented"

  (* assume that [phi] is normalized and alpha-renamed *)
  let elim_let_equi is_forall phi =
    if is_forall then
      let senv, phi = elim_let_equivalid phi in
      forall (Map.Poly.to_alist senv) phi
    else
      let senv, phi = elim_let_equisat phi in
      exists (Map.Poly.to_alist senv) phi

  let extend_pred_params pvar extended_params =
    map_atom ~f:(Atom.extend_pred_params pvar extended_params >> mk_atom)

  let instantiate_div0_mod0 = map_atom ~f:(Atom.instantiate_div0_mod0 >> mk_atom)
  let replace_div_mod map = map_atom ~f:(Atom.replace_div_mod map >> mk_atom)

  (* [div_mod_axioms mode e n d m]: for [n <> 0], the formula holds exactly when
     [d = e div_mode n] and [m = e rem_mode n] as [Value.div_of mode] and
     [Value.rem_of mode] compute them; it is [n <> 0 => ...], so it says nothing
     when [n = 0], where the quotient is unspecified.  Every mode shares
     [e = n * d + m] and [|m| < |n|]; the modes differ only in the sign the
     remainder takes, which determines the quotient:
       Euclidean  [0 <= m]                              (SMT-LIB [div]/[mod])
       Truncated  sign of the dividend: [e >= 0 => 0 <= m], [e < 0 => m <= 0]
       Flooring   sign of the divisor:  [n > 0 => 0 <= m],  [n < 0 => m <= 0]
       Ceiling    opposite to the divisor: [n > 0 => m <= 0], [n < 0 => 0 <= m]
     Exactness: [m] is congruent to [e] modulo [n], and [|m| < |n|] leaves at
     most two such values, one in [(-|n|, 0]] and one in [[0, |n|)] (both 0
     when [n] divides [e]), so each sign condition picks exactly one, and [d]
     follows from [e = n * d + m].  [e] and [n] are copied into several atoms;
     [rm_div_mod] passes them with every inner [div]/[rem] already replaced by
     its variable.  [|m| < |n|] is written per sign without [abs] on [m]. *)
  let div_mod_axioms mode e n d m =
    let open Formula in
    let zero = T_int.zero () in
    (* [|m| < |n|] with the remainder's sign fixed, written without [abs] on
       [m]: the remainder variable is what a projection eliminates, and an
       [abs] over it is a case split the projection would have to undo *)
    let nonneg bound = [ leq zero m; lt m bound ] in
    let nonpos bound = [ lt (T_int.mk_neg bound) m; leq m zero ] in
    let case cond bounds = mk_imply cond (and_of bounds) in
    let sign =
      match mode with
      | Value.Euclidean -> nonneg (T_int.mk_abs n)
      | Truncated ->
          [
            case (leq zero e) (nonneg (T_int.mk_abs n));
            case (lt e zero) (nonpos (T_int.mk_abs n));
          ]
      | Flooring ->
          [
            case (lt zero n) (nonneg n);
            case (lt n zero) (nonpos (T_int.mk_neg n));
          ]
      | Ceiling ->
          [
            case (lt zero n) (nonpos n);
            case (lt n zero) (nonneg (T_int.mk_neg n));
          ]
    in
    mk_imply (neq n zero)
      (and_of (eq e (T_int.mk_add (T_int.mk_mul n d) m) :: sign))

  (* Prerequisites of rm_div_mod f
     f is normalized and a-converted, and there are no free variables in f
     there are some unsupported forms such as:
       (exists x. x=0 and z = x mod 0) and (exists y. y=0 and z = y mod 0)
     if f is prenex normal form there is no problem *)
  (* simplify assumes that rm_div_mod is already applied *)
  (* Guarantees: the result is [f] with every integer [div]/[rem] replaced by
     a fresh quotient or remainder variable, existentially bound (at the
     outermost binder whose scope covers the operands' variables) together
     with [div_mod_axioms] of that operation's own rounding mode, so the
     result is equivalent to [f] for every nonzero divisor whatever mode each
     operation carries.  A [div] and a [rem] of the same mode and operands
     share one pair of variables; the same operands under two modes get two
     pairs.  For a zero divisor the variables are unconstrained except that
     two occurrences with equal operands and the same mode get equal values.
     With [~universal_under_forall:true], the variables introduced at a
     universal binder are bound universally instead, as
     [forall d m. A /\ (axioms => B)], where [B] is the conjuncts of the
     body that mention [d] or [m] (the whole body if it is a binder) and [A]
     the others, when every operation introduced there
     divides by a nonzero numeral.  Then the axioms have exactly one solution
     for given operands, so [exists d m. axioms /\ body] and
     [forall d m. axioms => body] are equivalent, and the result is equivalent
     to [f] as before; what changes is the prefix after prenexing: the
     existential form puts a new existential block below the universal one
     (one more quantifier alternation than [f] has), the universal form
     merges the variables into the universal block.  A binder where some
     divisor is not a nonzero numeral keeps the existential form (for a zero
     divisor the two forms differ). *)
  (* [rm_div_mod_defs f] is [(rm_div_mod f, defs)], where [defs] maps each
     quotient and remainder variable introduced to the variables of its
     operation's dividend and divisor (after the replacement, so an operation
     nested in another's operand gives the outer pair a dependency on the
     inner pair's variables).  The map is acyclic: an operand never mentions
     its own operation's variables.
     With [~drop_implied_pairs:true], the consistency implication
     [e1 = e2 /\ n1 = n2 => d1 = d2 /\ m1 = m2] is left out for two
     operations of the same mode introduced at the same binder when either
     divisor is a nonzero numeral.  Under its premise both divisors are that
     numeral, so both operations' axioms are in force, and they have exactly
     one solution for given operands ([div_mod_axioms]); the implication
     follows from the two axioms, which are conjoined at the same place (and,
     in the universal form, in the same hypothesis), so the result is
     equivalent.  The implications are quadratic in the number of operations
     of one binder: a prenexed input with a few hundred operations in one
     block gets tens of thousands of them.  Pairs with an operation of an
     enclosing binder are kept: they relate the quantifier blocks, and the
     projection was seen to use them. *)
  let rm_div_mod_defs ?(universal_under_forall = false)
      ?(drop_implied_pairs = false) f =
    let divmod = div_rem_mode_of f in
    if Set.is_empty divmod then (f, Map.Poly.empty)
    else
      let map =
        Set.to_map divmod
          ~f:Ident.(fun _ -> (mk_fresh_tvar (), mk_fresh_tvar ()))
      in
      let f = replace_div_mod map f in
      let newmap =
        Map.rename_keys map ~f:(fun (mode, t1, t2) ->
            Some
              ( mode,
                Term.replace_div_mod map t1,
                Term.replace_div_mod map t2 ))
      in
      let make_check_zero ((mode1, e1, n1), (d1, m1))
          ((mode2, e2, n2), (d2, m2)) =
        if Stdlib.(mode1 <> mode2) then Formula.mk_true ()
        else
        let atom1 = Formula.mk_and (Formula.eq e1 e2) (Formula.eq n1 n2) in
        let atom2 =
          Formula.mk_and
            (Formula.eq (Term.mk_var d1 T_int.SInt) (Term.mk_var d2 T_int.SInt))
            (Formula.eq (Term.mk_var m1 T_int.SInt) (Term.mk_var m2 T_int.SInt))
        in
        Formula.mk_imply atom1 atom2
      in
      let nonzero_numeral = function
        | Term.FunApp (T_int.Int k, [], _) -> not (Z.equal k Z.zero)
        | _ -> false
      in
      let check_zero outerlist innerlist =
        (* [same] is the operations of this binder taken so far *)
        List.fold innerlist
          ~init:(Formula.mk_true (), outerlist, [])
          ~f:(fun (acc, outerlist, same) a ->
            let ((_, _, na), _) = a in
            let partners =
              if drop_implied_pairs && nonzero_numeral na then
                List.filter outerlist ~f:(fun b ->
                    not (List.mem same b ~equal:Stdlib.( == )))
              else if drop_implied_pairs then
                List.filter outerlist ~f:(fun b ->
                    let ((_, _, nb), _) = b in
                    not
                      (nonzero_numeral nb
                      && List.mem same b ~equal:Stdlib.( == )))
              else outerlist
            in
            (* with the phase-time account on, one [quotient-pair-dropped]
               per implication left out; observation only *)
            (if drop_implied_pairs then
               for _ = 1 to List.length outerlist - List.length partners do
                 Common.PhaseTime.event "quotient-pair-dropped"
               done);
            ( Formula.and_of (acc :: List.map partners ~f:(make_check_zero a)),
              a :: outerlist,
              a :: same ))
        |> fun (acc, outerlist, _) -> (acc, outerlist)
      in
      let make_restriction mapouter mapinner =
        let outerlist = Map.Poly.to_alist mapouter in
        let innerlist = Map.Poly.to_alist mapinner in
        let f1 =
          Formula.and_of
          @@ List.map innerlist ~f:(fun ((mode, e, n), (d, m)) ->
              div_mod_axioms mode e n
                (Term.mk_var d T_int.SInt)
                (Term.mk_var m T_int.SInt))
        in
        let f2, newlist = check_zero outerlist innerlist in
        (Formula.mk_and f1 f2, Map.Poly.of_alist_exn newlist)
      in
      let rec divide_map map1 map2 vars =
        let map21, map22 =
          Map.Poly.partitioni_tf map2 ~f:(fun ~key:(_, t1, t2) ~data:_ ->
              let varset = Set.union (Term.tvs_of t1) (Term.tvs_of t2) in
              Set.is_subset varset ~of_:vars)
        in
        if Map.Poly.is_empty map21 then (map1, map2, vars)
        else
          let newvars =
            Map.Poly.fold map21 ~init:Set.Poly.empty
              ~f:(fun ~key:_ ~data:(d, m) newvars ->
                Set.add (Set.add newvars d) m)
          in
          divide_map (Map.force_merge map1 map21) map22 (Set.union vars newvars)
      in
      let rec add_restriction mapouter mapinner vars = function
        | Atom (atom, info) -> Atom (atom, info)
        | UnaryOp (op, phi, info) ->
            UnaryOp (op, add_restriction mapouter mapinner vars phi, info)
        | BinaryOp (op, phi1, phi2, info) ->
            BinaryOp
              ( op,
                add_restriction mapouter mapinner vars phi1,
                add_restriction mapouter mapinner vars phi2,
                info )
        | Bind (binder, bounds, phi, info) ->
            let newvars, _ = List.unzip bounds in
            let newvars = Set.union vars (Set.Poly.of_list newvars) in
            let map1, map2, newvars =
              divide_map Map.Poly.empty mapinner newvars
            in
            let restriction, newmap = make_restriction mapouter map1 in
            let sortenv =
              Map.Poly.fold map1 ~init:[] ~f:(fun ~key:_ ~data:(d, m) l ->
                  (d, T_int.SInt) :: (m, T_int.SInt) :: l)
            in
            let body = add_restriction newmap map2 newvars phi in
            let numeral_divisors =
              Map.Poly.for_alli map1 ~f:(fun ~key:(_, _, n) ~data:_ ->
                  match n with
                  | Term.FunApp (T_int.Int k, [], _) -> not (Z.equal k Z.zero)
                  | _ -> false)
            in
            let f =
              if
                universal_under_forall
                && (match binder with Forall -> true | _ -> false)
                && (not (Map.Poly.is_empty map1))
                && numeral_divisors
              then
                (* Only the conjuncts of the body that mention the new
                   variables go under the implication; the others stay
                   conjuncts of the matrix.  [forall d m. axioms => A /\ B]
                   and [forall d m. A /\ (axioms => B)] are equivalent when [A]
                   does not mention [d], [m] and the axioms are satisfiable
                   (they are: one solution).  Under the implication, [A]
                   would hold only where the axioms do, so a solver choosing
                   values for the whole matrix could satisfy it by violating
                   the axioms and ignore [A] altogether. *)
                let ds = Set.Poly.of_list (List.map sortenv ~f:fst) in
                let inside, outside =
                  if Formula.is_bind body then ([ body ], [])
                  else
                    List.partition_tf (Formula.conjuncts_list_of body)
                      ~f:(fun c ->
                        not (Set.is_empty (Set.inter (Formula.tvs_of c) ds)))
                in
                Formula.mk_forall sortenv
                @@ Formula.and_of
                     (outside
                     @ [ Formula.mk_imply restriction (Formula.and_of inside) ])
              else Formula.mk_exists sortenv @@ Formula.mk_and restriction body
            in
            Bind (binder, bounds, f, info)
        | LetFormula (var, sort, def, body, info) ->
            LetFormula
              (var, sort, def, add_restriction mapouter mapinner vars body, info)
        | LetRec (_, _, _) -> failwith "unimplemented"
      in
      let map1, map2, vars = divide_map Map.Poly.empty newmap Set.Poly.empty in
      let init, _ = make_restriction Map.Poly.empty map1 in
      let sortenv =
        Map.Poly.fold map1 ~init:[] ~f:(fun ~key:_ ~data:(d, m) l ->
            (d, T_int.SInt) :: (m, T_int.SInt) :: l)
      in
      let defs =
        Map.Poly.fold newmap ~init:Map.Poly.empty
          ~f:(fun ~key:(_, t1, t2) ~data:(d, m) defs ->
            let operands = Set.union (Term.tvs_of t1) (Term.tvs_of t2) in
            Map.Poly.set (Map.Poly.set defs ~key:d ~data:operands)
              ~key:m ~data:operands)
      in
      ( Formula.mk_exists sortenv
        @@ Formula.mk_and init (add_restriction map1 map2 vars f),
        defs )

  let rm_div_mod ?(universal_under_forall = false) f =
    fst (rm_div_mod_defs ~universal_under_forall f)

  let rec rm_atom ?(polarity = true) ?(is_and = true) ~f = function
    | Atom (atom, info) ->
        let polarity = if is_and then polarity else not polarity in
        if f atom then if polarity then mk_true () else mk_false ()
        else Atom (atom, info)
    | UnaryOp (Not, phi, info) ->
        UnaryOp (Not, rm_atom ~polarity:(not polarity) ~is_and ~f phi, info)
    | BinaryOp (And, phi1, phi2, info) ->
        BinaryOp
          ( And,
            rm_atom ~polarity ~is_and:true ~f phi1,
            rm_atom ~polarity ~is_and:true ~f phi2,
            info )
    | BinaryOp (Or, phi1, phi2, info) ->
        BinaryOp
          ( Or,
            rm_atom ~polarity ~is_and:false ~f phi1,
            rm_atom ~polarity ~is_and:false ~f phi2,
            info )
    | Bind (binder, bounded, phi, info) ->
        Bind (binder, bounded, rm_atom ~polarity ~is_and ~f phi, info)
    | phi -> phi

  let rec to_atom = function
    | Atom (atom, _) -> atom
    | UnaryOp (Not, Atom (atom, _), _) -> (
        match Atom.negate atom with
        | None -> failwith "to_atom"
        | Some atm -> atm)
    | UnaryOp (Not, UnaryOp (Not, phi', _), _) -> to_atom phi'
    | phi -> failwith (Formula.str_of phi ^ " is not atomic formula")

  let univ_clos phi =
    let bounds = Set.to_list @@ term_sort_env_of phi in
    if List.is_empty bounds then phi else mk_forall bounds phi

  (* assume the input is alpha-converted *)
  let rec split_exists = function
    | Bind (Exists, senv1, phi, _) ->
        let senv2, phi = split_exists phi in
        (senv1 @ senv2, phi)
    | phi -> ([], phi)

  (* assume the input is alpha-converted and in NNF *)
  let rec split_quantifiers = function
    | Atom (App (pred, tl, _), _) ->
        let qs, termlist =
          (* ToDo: the following seems not correct *)
          List.fold tl ~init:([], []) ~f:(fun (qs, terms) -> function
            | FunApp (T_bool.Formula phi, [], _) ->
                let q, phi = split_quantifiers phi in
                (qs @ q, terms @ [ T_bool.of_formula phi ])
            | term -> (qs, terms @ [ term ]))
        in
        (qs, mk_atom @@ Atom.mk_app pred termlist)
    | Atom (_, _) as phi -> ([], phi)
    | UnaryOp (unop, phi, _) ->
        (* ToDo: correct? *)
        let qs, phi = split_quantifiers phi in
        (qs, mk_unop unop phi)
    | BinaryOp (binop, phi1, phi2, _) ->
        let qs1, phi1 = split_quantifiers phi1 in
        let qs2, phi2 = split_quantifiers phi2 in
        (qs1 @ qs2, mk_binop binop phi1 phi2)
    | Bind (binder, sortenv, phi, _) ->
        let qs, phi = split_quantifiers phi in
        ((binder, sortenv) :: qs, phi)
    | LetRec (_, _, _) -> assert false
    | LetFormula _ -> failwith @@ "'LetFormula' is not supported yet" (* TODO *)

  let rec nnf_of = function
    | Atom (_, _) as phi -> phi
    | UnaryOp (Not, Atom (Atom.True _, _), _) -> mk_false ()
    | UnaryOp (Not, Atom (Atom.False _, _), _) -> mk_true ()
    | UnaryOp (Not, atom, _) when is_atom atom -> mk_neg atom
    | UnaryOp (Not, UnaryOp (Not, phi, _), _) -> nnf_of phi
    | UnaryOp (Not, BinaryOp (And, phi1, phi2, _), _) ->
        mk_or (nnf_of @@ mk_neg phi1) (nnf_of @@ mk_neg phi2)
    | UnaryOp (Not, BinaryOp (Or, phi1, phi2, _), _) ->
        mk_and (nnf_of @@ mk_neg phi1) (nnf_of @@ mk_neg phi2)
    | UnaryOp (Not, BinaryOp (Imply, phi1, phi2, _), _) ->
        mk_and (nnf_of phi1) (nnf_of @@ mk_neg phi2)
    | UnaryOp (Not, BinaryOp (Iff, phi1, phi2, _), _) ->
        mk_xor (nnf_of phi1) (nnf_of phi2)
    | UnaryOp (Not, BinaryOp (Xor, phi1, phi2, _), _) ->
        mk_iff (nnf_of phi1) (nnf_of phi2)
    | UnaryOp (Not, Bind (Forall, params, phi, _), _) ->
        mk_bind Exists params (nnf_of @@ mk_neg phi)
    | UnaryOp (Not, Bind (Exists, params, phi, _), _) ->
        mk_bind Forall params (nnf_of @@ mk_neg phi)
    | UnaryOp (Not, LetFormula (var, sort, def, body, _), _) ->
        mk_let_formula var sort def @@ nnf_of @@ mk_neg body
    | UnaryOp (Not, LetRec ([], phi, _), _) -> nnf_of (mk_neg phi)
    | BinaryOp (And, phi1, phi2, _) -> mk_and (nnf_of phi1) (nnf_of phi2)
    | BinaryOp (Or, phi1, phi2, _) -> mk_or (nnf_of phi1) (nnf_of phi2)
    | BinaryOp (Imply, phi1, phi2, _) ->
        mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2)
    | BinaryOp (Iff, phi1, phi2, _) -> mk_iff (nnf_of phi1) (nnf_of phi2)
    | BinaryOp (Xor, phi1, phi2, _) -> mk_xor (nnf_of phi1) (nnf_of phi2)
    | Bind (b, params, phi, _) -> mk_bind b params (nnf_of phi)
    | LetRec ([], phi, _) -> nnf_of phi
    | LetFormula (var, sort, def, body, info) ->
        LetFormula (var, sort, def, nnf_of body, info)
    | phi -> failwith ("Unexpected formula in nnf_of: " ^ Formula.str_of phi)

  (* [nnf_of_shared phi]: [nnf_of phi], each node of [phi] put in negation
     normal form once per call and per polarity (tables keyed by physical
     identity), so a shared input gives a shared output.  [pos psi] is
     [nnf_of psi]; [neg psi] is [nnf_of (mk_neg psi)], case by case the
     clause [nnf_of] reaches on that node; [not_node psi] is [nnf_of] of an
     explicit [UnaryOp (Not, psi, _)] in the input, which differs from
     [neg psi] only on a [let] ([mk_neg] keeps the let's info, the explicit
     case rebuilds it with [mk_let_formula]).  Every case that [nnf_of]
     rejects is passed to [nnf_of] itself, so it raises as before.  Exact:
     [nnf_of] is pure, so a remembered result is the value a recomputation
     would build.  Why: the quantifier erasure puts each predicate body in
     negation normal form first, and a body whose parts the inlining shared
     came back as its tree. *)
  let nnf_of_shared phi =
    let t_pos = PhysMemo.create () and t_neg = PhysMemo.create () in
    let rec pos psi = PhysMemo.memo t_pos psi () () (fun () -> pos_node psi)
    and pos_node = function
      | Atom (_, _) as phi -> phi
      | UnaryOp (Not, psi, _) as phi -> not_node phi psi
      | BinaryOp (And, phi1, phi2, _) -> mk_and (pos phi1) (pos phi2)
      | BinaryOp (Or, phi1, phi2, _) -> mk_or (pos phi1) (pos phi2)
      | BinaryOp (Imply, phi1, phi2, _) -> mk_or (neg phi1) (pos phi2)
      | BinaryOp (Iff, phi1, phi2, _) -> mk_iff (pos phi1) (pos phi2)
      | BinaryOp (Xor, phi1, phi2, _) -> mk_xor (pos phi1) (pos phi2)
      | Bind (b, params, phi, _) -> mk_bind b params (pos phi)
      | LetRec ([], phi, _) -> pos phi
      | LetFormula (var, sort, def, body, info) ->
          LetFormula (var, sort, def, pos body, info)
      | phi -> nnf_of phi
    (* [nnf_of (UnaryOp (Not, psi, _))]; [whole] is that node, for the
       cases [nnf_of] rejects *)
    and not_node whole = function
      | Atom (Atom.True _, _) -> mk_false ()
      | Atom (Atom.False _, _) -> mk_true ()
      | atom when is_atom atom -> mk_neg atom
      | UnaryOp (Not, phi, _) -> pos phi
      | BinaryOp (And, phi1, phi2, _) -> mk_or (neg phi1) (neg phi2)
      | BinaryOp (Or, phi1, phi2, _) -> mk_and (neg phi1) (neg phi2)
      | BinaryOp (Imply, phi1, phi2, _) -> mk_and (pos phi1) (neg phi2)
      | BinaryOp (Iff, phi1, phi2, _) -> mk_xor (pos phi1) (pos phi2)
      | BinaryOp (Xor, phi1, phi2, _) -> mk_iff (pos phi1) (pos phi2)
      | Bind (Forall, params, phi, _) -> mk_bind Exists params (neg phi)
      | Bind (Exists, params, phi, _) -> mk_bind Forall params (neg phi)
      | LetFormula (var, sort, def, body, _) ->
          mk_let_formula var sort def @@ neg body
      | LetRec ([], phi, _) -> neg phi
      | _ -> nnf_of whole
    and neg psi = PhysMemo.memo t_neg psi () () (fun () -> neg_node psi)
    and neg_node = function
      | LetFormula (var, sort, def, body, info) ->
          (* [mk_neg] goes under the let and keeps its info *)
          LetFormula (var, sort, def, neg body, info)
      | psi -> not_node (mk_neg psi) psi
    in
    pos phi

  let rec dnf_of_aux ?(process_pure = false) exi_senv senv = function
    | Atom (Atom.True _, _) | UnaryOp (Not, Atom (Atom.False _, _), _) ->
        Set.Poly.singleton (Set.Poly.empty, Set.Poly.empty, Set.Poly.empty)
    | Atom (Atom.False _, _) | UnaryOp (Not, Atom (Atom.True _, _), _) ->
        Set.Poly.empty
    | phi
      when (not process_pure)
           && Set.are_disjoint (fvs_of phi) (Map.key_set exi_senv) ->
        Set.Poly.singleton
          (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi)
    | Atom ((Atom.App (Predicate.Var (Ident.Pvar name, _), _, _) as atom), _)
      -> (
        let tvar = Ident.Tvar name in
        match (Map.Poly.find exi_senv tvar, Map.Poly.find senv tvar) with
        | Some _, None ->
            Set.Poly.singleton
              (Set.Poly.singleton atom, Set.Poly.empty, Set.Poly.empty)
        | None, Some _ ->
            Set.Poly.singleton
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton (mk_atom atom))
        | _ -> failwith "dnf_of")
    | UnaryOp
        ( Not,
          Atom ((Atom.App (Predicate.Var (Ident.Pvar name, _), _, _) as atom), _),
          _ ) -> (
        let tvar = Ident.Tvar name in
        match (Map.Poly.find exi_senv tvar, Map.Poly.find senv tvar) with
        | Some _, None ->
            Set.Poly.singleton
              (Set.Poly.empty, Set.Poly.singleton atom, Set.Poly.empty)
        | None, Some _ ->
            Set.Poly.singleton
              ( Set.Poly.empty,
                Set.Poly.empty,
                Set.Poly.singleton (mk_neg (mk_atom atom)) )
        | _ -> failwith "cnf_of")
    | Atom ((Atom.App (Predicate.Psym _, _, _) as atom), _) ->
        (* not reachable *)
        Set.Poly.singleton
          (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton (mk_atom atom))
    | UnaryOp (Not, Atom ((Atom.App (Predicate.Psym _, _, _) as atom), _), _) ->
        (* not reachable *)
        Set.Poly.singleton
          ( Set.Poly.empty,
            Set.Poly.empty,
            Set.Poly.singleton (mk_neg (mk_atom atom)) )
    | UnaryOp (Not, _, _) -> assert false
    | Atom (Atom.App (Predicate.Fixpoint _, _, _), _) ->
        failwith "not supported"
    | BinaryOp (And, phi1, phi2, _) ->
        let cls1 = dnf_of_aux ~process_pure exi_senv senv phi1 in
        let cls2 = dnf_of_aux ~process_pure exi_senv senv phi2 in
        Set.cartesian_map cls1 cls2
          ~f:(fun (ps1, ns1, phis1) (ps2, ns2, phis2) ->
            (Set.union ps1 ps2, Set.union ns1 ns2, Set.union phis1 phis2))
    | BinaryOp (Or, phi1, phi2, _) ->
        let cls1 = dnf_of_aux ~process_pure exi_senv senv phi1 in
        let cls2 = dnf_of_aux ~process_pure exi_senv senv phi2 in
        let phis, cls =
          Set.union cls1 cls2
          |> Set.partition_tf ~f:(fun (ps, ns, phis) ->
              Set.is_empty ps && Set.is_empty ns
              && Set.is_empty
                 @@ Set.inter (Map.key_set exi_senv)
                      (fvs_of @@ and_of @@ Set.to_list phis))
          |> Tuple2.map_both
               ~f1:(Set.Poly.map ~f:(trd3 >> Set.to_list >> and_of))
               ~f2:Fn.id
        in
        if Set.is_empty phis then cls
        else if process_pure then
          Set.union cls
          @@ Set.Poly.map phis ~f:(fun phi ->
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi))
        else
          Set.add cls
            ( Set.Poly.empty,
              Set.Poly.empty,
              Set.Poly.singleton @@ or_of @@ Set.to_list phis )
    | BinaryOp (Imply, phi1, phi2, _) ->
        dnf_of_aux ~process_pure exi_senv senv
        @@ mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2)
    | BinaryOp (Iff, phi1, phi2, _) ->
        (* t1 <=> t2 -> (t1 and t2) or (not t1 and not t2) *)
        dnf_of_aux ~process_pure exi_senv senv
        @@ mk_or
             (mk_and (nnf_of phi1) (nnf_of phi2))
             (mk_and (nnf_of @@ mk_neg phi1) (nnf_of @@ mk_neg phi2))
    | BinaryOp (Xor, phi1, phi2, _) ->
        (* t1 xor t2 -> (t1 and not t2) or (not t1 and t2) *)
        dnf_of_aux ~process_pure exi_senv senv
        @@ mk_or
             (mk_and (nnf_of phi1) (nnf_of @@ mk_neg phi2))
             (mk_and (nnf_of @@ mk_neg phi1) (nnf_of phi2))
    | Bind (binder, _, _, _) as phi ->
        (* the dual of [cnf_of_aux]'s binder case: a quantified subformula in
           which only function unknowns occur free is one conjunct of the pure
           part, unchanged, hence exact; one over a predicate unknown is
           refused *)
        if
          Set.exists (pvs_of phi) ~f:(fun pvar ->
              Map.Poly.mem exi_senv (Ident.pvar_to_tvar pvar))
        then
          failwith
          @@ sprintf "[dnf_of_aux] %s over a predicate unknown not supported"
               (Formula.str_of_binder binder)
        else
          Set.Poly.singleton
            (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi)
    | LetRec (_, _, _) -> assert false
    | LetFormula (var, sort, def, body, info) ->
        let senv' = Map.Poly.set senv ~key:var ~data:sort in
        Set.Poly.map (dnf_of_aux ~process_pure exi_senv senv' body)
          ~f:(fun (ps, ns, phis) ->
            ( Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ps,
              Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ns,
              Set.Poly.singleton
              @@ insert_let_formula var sort def info
              @@ and_of @@ Set.to_list phis ))

  (* outputs the DNF formula represented by a list of clauses where a clause is represented by a triple [(ps,ns,phi')] consisting of
     [ps]: predicate variable applications,
     [ns] negated predicate variable applications, and
     [phi']: a pure formula *)
  (* assume that [phi] is in NNF and let-normalized *)
  (* assume that [phi1] and [phi2] in [phi1 = phi2] and [phi1 <> phi2] do not contain a predicate variable application *)
  let dnf_of ?(process_pure = false) exi_senv phi =
    phi
    |> dnf_of_aux ~process_pure exi_senv Map.Poly.empty
    |> Set.Poly.map ~f:(fun (ps, ns, phis) ->
        (ps, ns, and_of @@ Set.to_list phis))

  (* [unknowns] is [Map.key_set exi_senv], passed in rather than recomputed:
     the guard below and the conjunction case each used to rebuild that set --
     one entry per predicate of the signature -- at every node of the
     recursion. *)
  (* Does [phi] mention one of [unknowns] freely?  [fvs_of] answers that by
     folding the term variables and the predicate variables into two sets,
     unioning them and handing the result to a disjointness test -- two
     traversals of the subformula and a set that is thrown away.  Disjointness
     distributes over the union, so the two halves can be asked separately and
     the second skipped when the first already decides it; and the predicate
     half needs no set of its own, only a membership test per predicate.  This
     matters because the guard below is evaluated at *every* node of the
     recursion, and the predicate half both costs about a third of the term
     half per call and settles the question on the great majority of nodes. *)
  (* with no unknown the answer is [true] without reading [phi] (both tests
     are vacuous): [to_cnf] asks with none, at the root of every formula *)
  let mentions_none_of_node unknowns phi =
    Set.is_empty unknowns
    || Set.for_all (pvs_of phi) ~f:(fun pvar ->
        not @@ Set.mem unknowns (Ident.pvar_to_tvar pvar))
    && Set.are_disjoint (tvs_of phi) unknowns

  (* In a [mentions_scope] (opened by [cnf_of]) the answer is remembered per
     node and unknown set, and a connective's answer is its operands': a
     negation or a binary connective binds nothing, so its free term and
     predicate variables are the union of its operands', and a set is disjoint
     from a union iff it is disjoint from each part.  Other nodes are answered
     as outside the scope.  So the answer is the same; what changes is that
     [cnf_of_aux], which asks at every node on its way down, no longer walks
     each subtree once per node above it (most of an SV-COMP run of
     uthash_SAX_test3-2, unreach-call, in the reduction's clausal form of a
     greatest fixpoint's body). *)
  let mentions_none_of unknowns phi =
    match Stdlib.Domain.DLS.get mentions_scope with
    | None -> mentions_none_of_node unknowns phi
    | Some tbl ->
        let rec go phi =
          PhysMemo.memo tbl phi unknowns () (fun () ->
              match phi with
              | UnaryOp (Not, phi1, _) -> go phi1
              | BinaryOp (_, phi1, phi2, _) -> go phi1 && go phi2
              | _ -> mentions_none_of_node unknowns phi)
        in
        go phi

  (* With COAR_CNF_PRODUCT_CENSUS set, [cnf_of_plain] counts the work of
     [cnf_of_aux] per domain -- disjunction nodes, the pairs their products
     form, the clauses they return, conjunction nodes -- prints one stderr
     line every 30 s while it runs, and, for a call whose products formed
     more than 10^5 pairs, a line at its end with those counts and, over the
     returned clauses, how many atom sets and pure sets are equal in content
     to an earlier clause's without being physically the same value (the
     polymorphic order compares such values element by element).
     Diagnostics, read by nothing.  Read at start-up. *)
  let cnf_census_on =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_PRODUCT_CENSUS")

  (* A safe point of the clausal form's products, called once per pair a
     disjunction's product forms ([cnf_of_aux] and [cnf_deferred]).  The
     product of a disjunction's clause sets has no bound of its own -- a
     disjunction of [k] conjunctions over unknowns has [2^k] clauses, and one
     formula of a TLA+ transition system predicted 5.6 x 10^11 -- so a worker
     domain of a decided race ([Common.ForkGuard.park_if_stopped]) would
     otherwise keep building it, allocating beside the winner, until the
     product ends or the process dies.  Safe here: the clausal form is a pure
     computation that holds no lock (its memo tables are domain-local), which
     is what a parking point needs.  A [Common.Timer] timeout needs no call:
     every pair allocates, the signal is taken at an allocation, and no
     handler between here and [cnf_of]'s callers catches it ([Exn.protect]
     re-raises).  Cost: one domain-local read and one atomic read per
     enclosing race per pair, beside the three set unions of the pair. *)
  let cnf_product_safe_point () = Common.ForkGuard.park_if_stopped ()

  type cnf_census = {
    mutable cc_or : int;
    mutable cc_pairs : int;
    mutable cc_out : int;
    mutable cc_max_out : int;
    mutable cc_and : int;
    mutable cc_single_pure : int;
        (** pairs of disjunctions one side of which is one clause with no
            application *)
    mutable cc_single_app : int;
        (** pairs of disjunctions one side of which is one clause with an
            application *)
    mutable cc_defer : int;
        (** disjunctions whose single pure clause was deferred
            ([cnf_deferred]) instead of formed into products *)
    mutable cc_defer_clauses : int;
        (** the clauses those deferrals did not rebuild *)
    mutable cc_defer_app : int;
        (** disjunctions whose single clause with an application was
            deferred ([cnf_deferred], [LApp]) instead of formed into
            products *)
    mutable cc_defer_app_clauses : int;
        (** the clauses those deferrals did not rebuild *)
    cc_start : float;
    mutable cc_last : float;
  }

  let cnf_census_key : cnf_census option Stdlib.Domain.DLS.key =
    Stdlib.Domain.DLS.new_key (fun () -> None)

  let cc_print what c extra =
    let now = Core_unix.gettimeofday () in
    c.cc_last <- now;
    Stdlib.Printf.eprintf
      "[cnf-products] %s t=%.2f or_nodes=%d pairs=%d out=%d max_out=%d \
       and_nodes=%d single_pure_pairs=%d single_app_pairs=%d deferred=%d \
       deferred_clauses=%d deferred_app=%d deferred_app_clauses=%d%s\n%!"
      what (now -. c.cc_start) c.cc_or c.cc_pairs c.cc_out c.cc_max_out c.cc_and
      c.cc_single_pure c.cc_single_app c.cc_defer c.cc_defer_clauses
      c.cc_defer_app c.cc_defer_app_clauses extra

  let cc_or cls1 cls2 out =
    match Stdlib.Domain.DLS.get cnf_census_key with
    | None -> ()
    | Some c ->
        let n1 = Set.length cls1 and n2 = Set.length cls2 in
        let single cls =
          if Set.length cls <> 1 then None
          else
            let ps, ns, _ = Set.min_elt_exn cls in
            Some (Set.is_empty ps && Set.is_empty ns)
        in
        (match (single cls1, single cls2) with
        | Some true, _ | _, Some true ->
            c.cc_single_pure <- c.cc_single_pure + (n1 * n2)
        | Some false, _ | _, Some false ->
            c.cc_single_app <- c.cc_single_app + (n1 * n2)
        | None, None -> ());
        c.cc_or <- c.cc_or + 1;
        c.cc_pairs <- c.cc_pairs + (n1 * n2);
        c.cc_out <- c.cc_out + out;
        c.cc_max_out <- Int.max c.cc_max_out out;
        if Float.(Core_unix.gettimeofday () -. c.cc_last >= 30.) then
          cc_print "progress" c ""

  let cc_and () =
    match Stdlib.Domain.DLS.get cnf_census_key with
    | None -> ()
    | Some c -> c.cc_and <- c.cc_and + 1

  let cc_defer k =
    match Stdlib.Domain.DLS.get cnf_census_key with
    | None -> ()
    | Some c ->
        c.cc_defer <- c.cc_defer + 1;
        c.cc_defer_clauses <- c.cc_defer_clauses + k;
        if Float.(Core_unix.gettimeofday () -. c.cc_last >= 30.) then
          cc_print "progress" c ""

  let cc_defer_app k =
    match Stdlib.Domain.DLS.get cnf_census_key with
    | None -> ()
    | Some c ->
        c.cc_defer_app <- c.cc_defer_app + 1;
        c.cc_defer_app_clauses <- c.cc_defer_app_clauses + k;
        if Float.(Core_unix.gettimeofday () -. c.cc_last >= 30.) then
          cc_print "progress" c ""

  (* over clauses [cls]: per component, how many are equal in content (as
     lists) to an earlier clause's and not physically the same value *)
  let cc_sharing cls =
    let count proj =
      let tbl = Stdlib.Hashtbl.create 1024 in
      let distinct = ref 0 and unshared = ref 0 in
      Set.iter cls ~f:(fun cl ->
          let st = proj cl in
          let key = Set.to_list st in
          let h = Stdlib.Hashtbl.hash_param 100 1000 key in
          let bucket = Option.value ~default:[] (Stdlib.Hashtbl.find_opt tbl h) in
          match
            List.find bucket ~f:(fun (k, _) -> Stdlib.compare k key = 0)
          with
          | Some (_, rep) -> if not (phys_equal rep st) then incr unshared
          | None ->
              incr distinct;
              Stdlib.Hashtbl.replace tbl h ((key, st) :: bucket))
      ;
      (!distinct, !unshared)
    in
    let pd, pu = count (fun (ps, _, _) -> ps) in
    let nd, nu = count (fun (_, ns, _) -> ns) in
    let fd, fu = count (fun (_, _, phis) -> phis) in
    Stdlib.Printf.sprintf
      " clauses=%d ps_distinct=%d ps_equal_unshared=%d ns_distinct=%d \
       ns_equal_unshared=%d pure_distinct=%d pure_equal_unshared=%d"
      (Set.length cls) pd pu nd nu fd fu

  (* A clause set kept in pieces, for [cnf_deferred]: [LSet cls] is the
     clauses [cls] (never empty), [LCat (k, a, b)] the clauses of [a] and of
     [b], [LTag (k, phis, a)] the clauses of [a], each with the pure disjuncts
     [phis] added to its pure part; [LApp (k, left, ps1, ns1, phis1, a)] the
     clauses of [a], each [(ps, ns, phis)] made [(ps1 U ps, ns1 U ns, phis U
     phis1)] when [left] and [(ps U ps1, ns U ns1, phis U phis1)] otherwise,
     the atom sets formed by [Set.union] with exactly these operands in this
     order (the product with the single clause [(ps1, ns1, phis1)] as the
     left or the right side of a disjunction); [LEmpty] none.  [k] counts the
     clauses with repetition. *)
  type cnf_pieces =
    | LEmpty
    | LSet of (Atom.t Set.Poly.t * Atom.t Set.Poly.t * t Set.Poly.t) Set.Poly.t
    | LCat of int * cnf_pieces * cnf_pieces
    | LTag of int * t Set.Poly.t * cnf_pieces
    | LApp of
        int
        * bool
        * Atom.t Set.Poly.t
        * Atom.t Set.Poly.t
        * t Set.Poly.t
        * cnf_pieces

  let rec cnf_of_aux ?(process_pure = false) ?(by_parts = true) exi_senv
      unknowns senv = function
    | Atom (Atom.True _, _) | UnaryOp (Not, Atom (Atom.False _, _), _) ->
        Set.Poly.empty
    | Atom (Atom.False _, _) | UnaryOp (Not, Atom (Atom.True _, _), _) ->
        Set.Poly.singleton (Set.Poly.empty, Set.Poly.empty, Set.Poly.empty)
    | phi when (not process_pure) && mentions_none_of unknowns phi ->
        Set.Poly.singleton
          (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi)
    | Atom ((Atom.App (Predicate.Var (Ident.Pvar name, _), _, _) as atom), _)
      -> (
        let tvar = Ident.Tvar name in
        match (Map.Poly.find exi_senv tvar, Map.Poly.find senv tvar) with
        | Some _, None ->
            Set.Poly.singleton
              (Set.Poly.singleton atom, Set.Poly.empty, Set.Poly.empty)
        | None, Some _ ->
            Set.Poly.singleton
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton (mk_atom atom))
        | _ -> failwith "cnf_of")
    | UnaryOp
        ( Not,
          Atom ((Atom.App (Predicate.Var (Ident.Pvar name, _), _, _) as atom), _),
          _ ) -> (
        let tvar = Ident.Tvar name in
        match (Map.Poly.find exi_senv tvar, Map.Poly.find senv tvar) with
        | Some _, None ->
            Set.Poly.singleton
              (Set.Poly.empty, Set.Poly.singleton atom, Set.Poly.empty)
        | None, Some _ ->
            Set.Poly.singleton
              ( Set.Poly.empty,
                Set.Poly.empty,
                Set.Poly.singleton (mk_neg (mk_atom atom)) )
        | _ -> failwith "cnf_of")
    | Atom ((Atom.App (Predicate.Psym _, _, _) as atom), _) ->
        (* not reachable? *)
        Set.Poly.singleton
          (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton (mk_atom atom))
    | UnaryOp (Not, Atom ((Atom.App (Predicate.Psym _, _, _) as atom), _), _) ->
        (* not reachable? *)
        Set.Poly.singleton
          ( Set.Poly.empty,
            Set.Poly.empty,
            Set.Poly.singleton (mk_neg (mk_atom atom)) )
    | UnaryOp (Not, _, _) -> assert false
    | Atom (Atom.App (Predicate.Fixpoint _, _, _), _) ->
        failwith "not supported"
    | BinaryOp (And, phi1, phi2, _) when by_parts ->
        let s, m, n =
          cnf_and_parts ~process_pure exi_senv unknowns senv phi1 phi2
        in
        Set.union s (Set.union m n)
    | BinaryOp (And, phi1, phi2, _) ->
        let phis, cls =
          let cls1 =
            cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv phi1
          in
          let cls2 =
            cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv phi2
          in
          Set.union cls1 cls2
          |> Set.partition_map ~f:(fun (ps, ns, phis) ->
              if Set.is_empty ps && Set.is_empty ns then
                (* the disjunction was built twice, once to test its free
                   variables and once to keep it *)
                let phi = or_of @@ Set.to_list phis in
                if mentions_none_of unknowns phi then First phi
                else Second (ps, ns, phis)
              else Second (ps, ns, phis))
        in
        if Set.is_empty phis then cls
        else if process_pure then
          Set.union cls
          @@ Set.Poly.map phis ~f:(fun phi ->
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi))
        else
          Set.add cls
            ( Set.Poly.empty,
              Set.Poly.empty,
              Set.Poly.singleton @@ and_of @@ Set.to_list phis )
    | BinaryOp (Or, phi1, phi2, _) ->
        let cls1 = cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv phi1 in
        let cls2 = cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv phi2 in
        let cls =
          Set.cartesian_map cls1 cls2
            ~f:(fun (ps1, ns1, phis1) (ps2, ns2, phis2) ->
              cnf_product_safe_point ();
              (Set.union ps1 ps2, Set.union ns1 ns2, Set.union phis1 phis2))
        in
        if cnf_census_on then
          cc_or cls1 cls2 (Set.length cls);
        cls
    | BinaryOp (Imply, phi1, phi2, _) ->
        cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv
        @@ mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2)
    | BinaryOp (Iff, phi1, phi2, _) ->
        (* t1 <=> t2 -> (not t1 or t2) and (t1 or not t2) *)
        cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv
        @@ mk_and
             (mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2))
             (mk_or (nnf_of phi1) (nnf_of @@ mk_neg phi2))
    | BinaryOp (Xor, phi1, phi2, _) ->
        (* t1 xor t2 -> (t1 or t2) and (not t1 or not t2) *)
        cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv
        @@ mk_and
             (mk_or (nnf_of phi1) (nnf_of phi2))
             (mk_or (nnf_of @@ mk_neg phi1) (nnf_of @@ mk_neg phi2))
    | Bind (binder, _, _, _) as phi ->
        (* A quantified subformula reaches this case only when an unknown
           occurs free in it (or with [process_pure]).  When every such
           unknown is a function -- a Skolem witness applied as a term, as a
           reading that turns head existentials into functions rather than
           functional predicates makes it -- the subformula is kept whole as
           one disjunct of the pure part, exactly as an atom whose terms apply
           such a function is kept in the quantifier-free cases above.  This is
           exact: the clause is the disjunction of its parts and the
           subformula is one of them, unchanged.  It is what the accounting
           expects, too, since that counts only predicate applications, never
           function applications inside terms.  A predicate unknown under the
           binder could not be put there without hiding it from that
           accounting, and it is refused.  Without this case, a resolvent
           whose pure part holds [exists i. ... f(x) ...] -- a quantified
           formula embedded in a Boolean equality that mentions [f], which the
           predicate eliminator expands into formula position -- stopped the
           whole preprocessing. *)
        if
          Set.exists (pvs_of phi) ~f:(fun pvar ->
              Set.mem unknowns (Ident.pvar_to_tvar pvar))
        then
          failwith
          @@ sprintf "[cnf_of_aux] %s over a predicate unknown not supported"
               (Formula.str_of_binder binder)
        else
          Set.Poly.singleton
            (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi)
    | LetRec (_, _, _) -> assert false
    | LetFormula (var, sort, def, body, info) ->
        let senv' = Map.Poly.set senv ~key:var ~data:sort in
        Set.Poly.map (cnf_of_aux ~process_pure ~by_parts exi_senv unknowns senv' body)
          ~f:(fun (ps, ns, phis) ->
            ( Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ps,
              Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ns,
              Set.Poly.singleton
              @@ insert_let_formula var sort def info
              @@ or_of @@ Set.to_list phis ))

  (* [cnf_and_parts ~process_pure exi_senv unknowns senv phi1 phi2], for a
     conjunction [phi1 /\ phi2] that reaches the conjunction case of
     [cnf_of_aux] (it is not a constant, and with [process_pure] unset it
     mentions an unknown), returns [(s, m, n)] whose union is what that case
     returns ([cnf_of_aux ~by_parts:false], the definition): [s] its clauses
     with a predicate application, [m] the others whose pure disjunction
     mentions an unknown, [n] the others (those mention none).

     The definition, at every conjunction node, unions its operands' clause
     sets and splits the union again into [n] and the rest, rebuilding the
     rest element by element; it then replaces [n] by one clause, the
     conjunction of [n]'s disjunctions (or, with [process_pure], one clause
     per disjunction).  Which part a clause falls in is a function of the
     clause alone, so the split of a union is the union of the operands'
     splits; and the rest of the union is [s1 U s2] and [m1 U m2], with
     nothing to rebuild.  So only [n1 U n2] is read at each node, and the
     clauses that replace it are split by the same test.  The three sets are
     the definition's elements; their union is the same set (a set's value is
     its elements: [cnf_of_plain] rebuilds it in order by [Set.Poly.map]).

     Why: [and_of] nests to the left, so a conjunction of [k] parts is a spine
     of [k] nodes, and the definition rebuilt every clause of the spine below
     a node at that node: on SV-COMP's memory-model 4SB one formula of about
     10^6 clauses spent over 580 s there without finishing.  Here a node costs
     a union of its operands' parts. *)
  and cnf_and_parts ~process_pure exi_senv unknowns senv phi1 phi2 =
    if cnf_census_on then cc_and ();
    let split cls =
      let pure =
        Set.filter cls ~f:(fun (ps, ns, _) -> Set.is_empty ps && Set.is_empty ns)
      in
      let s = Set.fold pure ~init:cls ~f:Set.remove in
      let n, m =
        Set.partition_tf pure ~f:(fun (_, _, phis) ->
            mentions_none_of unknowns (or_of @@ Set.to_list phis))
      in
      (s, m, n)
    in
    let parts phi =
      match phi with
      | BinaryOp (And, a, b, _)
        when process_pure || not (mentions_none_of unknowns phi) ->
          cnf_and_parts ~process_pure exi_senv unknowns senv a b
      | _ -> split (cnf_of_aux ~process_pure exi_senv unknowns senv phi)
    in
    let s1, m1, n1 = parts phi1 in
    let s2, m2, n2 = parts phi2 in
    let s = Set.union s1 s2 and m = Set.union m1 m2 in
    let n = Set.union n1 n2 in
    if Set.is_empty n then (s, m, n)
    else
      let phis =
        Set.Poly.map n ~f:(fun (_, _, phis) -> or_of @@ Set.to_list phis)
      in
      let added =
        if process_pure then
          Set.Poly.map phis ~f:(fun phi ->
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi))
        else
          Set.Poly.singleton
            ( Set.Poly.empty,
              Set.Poly.empty,
              Set.Poly.singleton @@ and_of @@ Set.to_list phis )
      in
      let s', m', n' = split added in
      (Set.union s s', Set.union m m', n')

  (* [cnf_deferred ~process_pure exi_senv unknowns senv phi] returns
     [cnf_of_aux]'s clauses of [phi] up to the shape of each pure part: the
     same set once every clause [(ps, ns, phis)] is read as
     [(ps, ns, elements of phis)].  It assumes what [cnf_of_aux] assumes
     ([phi] in NNF, let-normalised).  Its readers read a pure part only
     through its elements ([cnf_of_plain] makes it [or_of] of the ascending
     element list; the conjunction case tests [or_of] of that list and
     conjoins the resulting formulas), so they compute the same values from
     either.

     How.  A disjunction one side of which is a single clause with no
     application, [(empty, empty, Phi)], has as its clauses the other side's,
     each with [Phi] added to its pure part ([Set.union] with an empty atom
     set returns the other operand, so the atom sets are the same values).
     The definition rebuilds the other side for it, clause by clause, into a
     new set; here its clauses with an application are kept in pieces
     ([LTag (_, Phi, _)]), its pure clauses are rebuilt (adding [Phi] can
     change whether one mentions an unknown, which the conjunction case
     tests), and a conjunction joins its operands' pieces ([LCat]).  The
     pieces are rebuilt into one set, each clause with the union of the
     tags above it, only where a reader needs the set: a disjunction of two
     sides neither of which is such a clause (the definition's product), a
     [let], and the end.  Any other disjunction, conjunction and leaf is the
     definition's case on the same values ([cnf_and_parts]'s split of the
     conjunction: applied clauses, pure clauses that mention an unknown,
     pure clauses that mention none, the last merged into one).

     A disjunction one side of which is a single clause with an application,
     [(ps1, ns1, Phi1)], is carried the same way ([LApp]), with one more
     constraint: atom sets are values compared by their tree shape (the
     clause sets compare them by the polymorphic order), and [Set.union]'s
     result shape depends on its operands' shapes and order.  So the atom
     sets are formed exactly as the definition forms them: [Set.union ps1 ps]
     when the single clause is the left side, [Set.union ps ps1] when it is
     the right, each tag applied to the atom sets the tags below it produced,
     innermost first, and never merged with another tag.  The side's pure
     clauses get the atoms at once and so become applied, as in the
     definition.  Only the pure parts are read by their elements, so only
     their tags may be merged.

     Why: on SV-COMP's memory-model 4SB every product pair of the primal's
     clausal form came from a disjunction with a single pure side, a guard
     beside the rest of the formula, and each of about 25 nested guards
     rebuilt the rest's (up to about 10^6) clauses again; here each clause
     is rebuilt once.  With those carried, the one product left there had a
     single applied side against about 10^6 clauses.

     With COAR_CNF_DEFER_APP_OFF set, a single applied side is formed into
     the definition's product as before [LApp] existed: a diagnostic arm, so
     that one binary runs both.  Read at start-up. *)
  let cnf_defer_app_off =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_DEFER_APP_OFF")

  let rec cnf_deferred ~process_pure exi_senv unknowns senv phi =
    let pure_free (_, _, phis) =
      mentions_none_of unknowns (or_of @@ Set.to_list phis)
    in
    (* the definition's leaf cases, split as [cnf_and_parts] splits *)
    let of_set cls =
      let pure =
        Set.filter cls ~f:(fun (ps, ns, _) -> Set.is_empty ps && Set.is_empty ns)
      in
      let s = Set.fold pure ~init:cls ~f:Set.remove in
      let n, m = Set.partition_tf pure ~f:pure_free in
      ((if Set.is_empty s then LEmpty else LSet s), m, n)
    in
    match phi with
    | Atom (Atom.True _, _)
    | UnaryOp (Not, Atom (Atom.False _, _), _)
    | Atom (Atom.False _, _)
    | UnaryOp (Not, Atom (Atom.True _, _), _) ->
        of_set (cnf_of_aux ~process_pure exi_senv unknowns senv phi)
    | phi when (not process_pure) && mentions_none_of unknowns phi ->
        of_set (cnf_of_aux ~process_pure exi_senv unknowns senv phi)
    | BinaryOp (And, phi1, phi2, _) ->
        if cnf_census_on then cc_and ();
        let s1, m1, n1 = cnf_deferred ~process_pure exi_senv unknowns senv phi1 in
        let s2, m2, n2 = cnf_deferred ~process_pure exi_senv unknowns senv phi2 in
        let s = pieces_cat s1 s2 and m = Set.union m1 m2 in
        let n = Set.union n1 n2 in
        if Set.is_empty n then (s, m, n)
        else
          (* the definition's merge, as in [cnf_and_parts] *)
          let phis =
            Set.Poly.map n ~f:(fun (_, _, phis) -> or_of @@ Set.to_list phis)
          in
          let added =
            if process_pure then
              Set.Poly.map phis ~f:(fun phi ->
                  (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton phi))
            else
              Set.Poly.singleton
                ( Set.Poly.empty,
                  Set.Poly.empty,
                  Set.Poly.singleton @@ and_of @@ Set.to_list phis )
          in
          let s', m', n' = of_set added in
          (pieces_cat s s', Set.union m m', n')
    | BinaryOp (Or, phi1, phi2, _) -> (
        let ((s1, m1, n1) as r1) =
          cnf_deferred ~process_pure exi_senv unknowns senv phi1
        in
        let ((s2, m2, n2) as r2) =
          cnf_deferred ~process_pure exi_senv unknowns senv phi2
        in
        let single_pure (s, m, n) =
          match s with
          | LEmpty when Set.length m + Set.length n = 1 ->
              let _, _, phis = Set.min_elt_exn (Set.union m n) in
              Some phis
          | _ -> None
        in
        let tag phis (s, m, n) =
          if cnf_census_on then cc_defer (pieces_size s);
          if Set.is_empty phis then (s, m, n)
          else
            let s =
              match s with
              | LEmpty -> LEmpty
              | LTag (k, phis', a) -> LTag (k, Set.union phis' phis, a)
              | _ -> LTag (pieces_size s, phis, s)
            in
            let add (ps, ns, phis') = (ps, ns, Set.union phis' phis) in
            let pure = Set.union (Set.Poly.map m ~f:add) (Set.Poly.map n ~f:add) in
            let n, m = Set.partition_tf pure ~f:pure_free in
            (s, m, n)
        in
        (* a side that is one clause with an application *)
        let single_app (s, m, n) =
          if cnf_defer_app_off then None
          else if Set.is_empty m && Set.is_empty n && pieces_size s = 1 then
            Set.min_elt (pieces_set s)
          else None
        in
        (* the product with the single applied clause [(ps1, ns1, phis1)]
           as the left side ([left]) or the right, each atom set formed by
           the definition's [Set.union] with its operands in its order *)
        let tag_app left (ps1, ns1, phis1) (s, m, n) =
          if cnf_census_on then
            cc_defer_app (pieces_size s + Set.length m + Set.length n);
          let s =
            match s with
            | LEmpty -> LEmpty
            | _ -> LApp (pieces_size s, left, ps1, ns1, phis1, s)
          in
          let add (ps, ns, phis) =
            if left then (Set.union ps1 ps, Set.union ns1 ns, Set.union phis phis1)
            else (Set.union ps ps1, Set.union ns ns1, Set.union phis phis1)
          in
          (* [ps1] or [ns1] is not empty, so these clauses are applied *)
          let pure = Set.union (Set.Poly.map m ~f:add) (Set.Poly.map n ~f:add) in
          ( pieces_cat s (if Set.is_empty pure then LEmpty else LSet pure),
            Set.Poly.empty,
            Set.Poly.empty )
        in
        match (single_pure r1, single_pure r2) with
        | Some phis, _ -> tag phis r2
        | None, Some phis -> tag phis r1
        | None, None -> (
        match (single_app r1, single_app r2) with
        | Some cl, _ -> tag_app true cl r2
        | None, Some cl -> tag_app false cl r1
        | None, None ->
            (* the definition's product, on the rebuilt sets *)
            let cls1 = Set.union (pieces_set s1) (Set.union m1 n1) in
            let cls2 = Set.union (pieces_set s2) (Set.union m2 n2) in
            let cls =
              Set.cartesian_map cls1 cls2
                ~f:(fun (ps1, ns1, phis1) (ps2, ns2, phis2) ->
                  cnf_product_safe_point ();
                  (Set.union ps1 ps2, Set.union ns1 ns2, Set.union phis1 phis2))
            in
            if cnf_census_on then cc_or cls1 cls2 (Set.length cls);
            of_set cls))
    | BinaryOp (Imply, phi1, phi2, _) ->
        cnf_deferred ~process_pure exi_senv unknowns senv
        @@ mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2)
    | BinaryOp (Iff, phi1, phi2, _) ->
        cnf_deferred ~process_pure exi_senv unknowns senv
        @@ mk_and
             (mk_or (nnf_of @@ mk_neg phi1) (nnf_of phi2))
             (mk_or (nnf_of phi1) (nnf_of @@ mk_neg phi2))
    | BinaryOp (Xor, phi1, phi2, _) ->
        cnf_deferred ~process_pure exi_senv unknowns senv
        @@ mk_and
             (mk_or (nnf_of phi1) (nnf_of phi2))
             (mk_or (nnf_of @@ mk_neg phi1) (nnf_of @@ mk_neg phi2))
    | LetFormula (var, sort, def, body, info) ->
        let senv' = Map.Poly.set senv ~key:var ~data:sort in
        let cls =
          cnf_deferred_set ~process_pure exi_senv unknowns senv' body
        in
        of_set
        @@ Set.Poly.map cls ~f:(fun (ps, ns, phis) ->
            ( Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ps,
              Set.Poly.map ~f:(Atom.insert_let_pvar_app var sort def info) ns,
              Set.Poly.singleton
              @@ insert_let_formula var sort def info
              @@ or_of @@ Set.to_list phis ))
    | _ -> of_set (cnf_of_aux ~process_pure exi_senv unknowns senv phi)

  (* [cnf_deferred]'s pieces rebuilt into one set: every clause of an [LSet]
     with the union of the pure tags above it added to its pure part, and the
     atom tags above it ([LApp]) applied to its atom sets one at a time,
     innermost first ([apps] lists them innermost first), each by the union
     its side prescribes *)
  and pieces_set pieces =
    let apply apps (ps, ns) =
      List.fold apps ~init:(ps, ns) ~f:(fun (ps, ns) (left, ps1, ns1) ->
          if left then (Set.union ps1 ps, Set.union ns1 ns)
          else (Set.union ps ps1, Set.union ns ns1))
    in
    let rec go d apps acc = function
      | LEmpty -> acc
      | LSet cls ->
          if Set.is_empty d && List.is_empty apps then Set.union acc cls
          else
            Set.fold cls ~init:acc ~f:(fun acc (ps, ns, phis) ->
                let ps, ns = apply apps (ps, ns) in
                Set.add acc (ps, ns, Set.union phis d))
      | LCat (_, a, b) -> go d apps (go d apps acc a) b
      | LTag (_, phis, a) -> go (Set.union d phis) apps acc a
      | LApp (_, left, ps1, ns1, phis1, a) ->
          go (Set.union d phis1) ((left, ps1, ns1) :: apps) acc a
    in
    go Set.Poly.empty [] Set.Poly.empty pieces

  and pieces_size = function
    | LEmpty -> 0
    | LSet cls -> Set.length cls
    | LCat (k, _, _) | LTag (k, _, _) | LApp (k, _, _, _, _, _) -> k

  and pieces_cat a b =
    match (a, b) with
    | LEmpty, x | x, LEmpty -> x
    | _ -> LCat (pieces_size a + pieces_size b, a, b)

  (* [cnf_deferred] as one set *)
  and cnf_deferred_set ~process_pure exi_senv unknowns senv phi =
    let s, m, n = cnf_deferred ~process_pure exi_senv unknowns senv phi in
    Set.union (pieces_set s) (Set.union m n)

  (* outputs the CNF formula represented by a list of clauses where a clause is represented by a triple [(ps,ns,phi')] consisting of
     [ps]: predicate variable applications,
     [ns] negated predicate variable applications, and
     [phi']: a pure formula *)
  (* assume that [phi] is in NNF and let-normalized *)
  (* assume that [phi1] and [phi2] in [phi1 = phi2] and [phi1 <> phi2] do not contain a predicate variable application *)
  (* With COAR_CNF_AND_PLAIN set, [cnf_of_plain] runs the definition's
     conjunction case ([cnf_of_aux ~by_parts:false]) instead of
     [cnf_and_parts] (the same value): a diagnostic arm, so that one binary
     times both.  With COAR_CNF_DEFER_PLAIN set it runs [cnf_of_aux] (by
     parts) as before [cnf_deferred] existed, and with COAR_SHARE_CHECK
     compares that with the definition ("[share-check] cnf-and").  Otherwise
     it runs [cnf_deferred], and with COAR_SHARE_CHECK compares it with
     [cnf_of_aux] by parts ("[share-check] cnf-defer").  Read at start-up. *)
  let cnf_and_plain_arm =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_AND_PLAIN")

  let cnf_defer_plain_arm =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_DEFER_PLAIN")

  (* [factor_shared_conjuncts unknowns phi] rewrites every
     disjunction of [phi] that [cnf_of_aux] would multiply out, taking a
     conjunct shared by several of its disjuncts out of the disjunction:

       (c /\ Q1) \/ ... \/ (c /\ Qk) \/ R1 \/ ... \/ Rm
         ==  (c \/ R1 \/ ... \/ Rm) /\ (Q1 \/ ... \/ Qk \/ R1 \/ ... \/ Rm)

     where each [Qi] is the conjunction of the other conjuncts of its
     disjunct, and the [Rj] are the disjuncts that do not carry [c].  When
     some [Qi] is empty (a disjunct is [c] itself) the second conjunct is
     [true] and only the first is kept (absorption).  Both sides of the
     rewrite are applied again, until no disjunction has a conjunct to share.

     Contract.  Assumes what [cnf_of_aux] assumes ([phi] in NNF and
     let-normalised).  Returns a formula equivalent to [phi] in every
     interpretation of its predicate and term variables (the identity above
     is distributivity of disjunction over conjunction, with no premise), in
     NNF, with the same free variables and the same [let]s, binders and
     non-[And]/[Or] connectives as subformulas: it rearranges only the
     [And]/[Or] nodes above them and never looks inside a [let], a binder, a
     negation or an implication.  A disjunction is rewritten only when it
     mentions an unknown, and a shared conjunct is taken out only when one of
     the disjuncts carrying it is a conjunction that mentions an unknown,
     whatever [cnf_of]'s [process_pure]: without it [cnf_of_aux] keeps an
     unknown-free subformula whole as one pure disjunct, so taking a conjunct
     out of unknown-free disjuncts saves nothing, and a disjunct that is not a
     conjunction adds no factor to the product; with it, the unknown-free case is left as it was on purpose, so
     that [to_cnf] (no unknowns) keeps its clauses -- its callers read them as
     the clauses of the formula they built.  So a formula that is one clause
     already -- a disjunction of unknown-free subformulas and (negated)
     unknown applications, [cnf_of_clause_tree]'s input -- is returned
     physically unchanged, and so is any formula in which nothing is
     rewritten.  Conjuncts are compared structurally.  Each step strictly
     lowers the number of conjunct occurrences on each side (the shared
     conjunct occurs in at least two disjuncts), so it terminates.

     Why: [cnf_of_aux]'s clauses of a disjunction are the product of its
     disjuncts' clauses, so [(c /\ Q1) \/ ... \/ (c /\ Qk)] with [c] a
     conjunction of [e] parts gives [(e + 1)^k] clauses, almost all of them
     subsumed, where the factored form gives [e + 1].  Substituting a
     predicate's definition [P(xs) := E(xs) /\ Q(...)] for each of [k]
     predicates applied to the same arguments in one clause makes exactly
     this shape; on a TCP model with [k = 26] and six equalities in [E] the
     product was 2^25 clauses and held about 2.5 GB.

     With COAR_CNF_FACTOR_OFF set, [phi] is returned unchanged: a diagnostic
     arm, so that one binary runs both.  With COAR_CNF_FACTOR_TRACE set, each
     rewritten disjunction prints one stderr line with its number of
     disjuncts and of conjuncts taken out.  Both read at start-up. *)
  let cnf_factor_off =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_FACTOR_OFF")

  let cnf_factor_trace =
    Option.is_some (Stdlib.Sys.getenv_opt "COAR_CNF_FACTOR_TRACE")

  let factor_shared_conjuncts unknowns phi =
    let pure phi = mentions_none_of unknowns phi in
    let same a b = Stdlib.compare a b = 0 in
    (* the conjunct carried by the most disjuncts of [dss] (each a sorted
       duplicate-free conjunct list), if at least two carry it and one of
       those is a conjunction that mentions an unknown *)
    let shared dss =
      let counts =
        List.fold dss ~init:Map.Poly.empty ~f:(fun m cs ->
            let impure =
              List.length cs >= 2 && not (List.for_all cs ~f:pure)
            in
            List.fold cs ~init:m ~f:(fun m c ->
                Map.Poly.update m c ~f:(function
                  | None -> (1, impure)
                  | Some (n, i) -> (n + 1, i || impure))))
      in
      Map.Poly.fold counts ~init:None ~f:(fun ~key ~data:(n, impure) best ->
          if n < 2 || not impure then best
          else
            match best with
            | Some (_, n') when n' >= n -> best
            | _ -> Some (key, n))
      |> Option.map ~f:fst
    in
    let taken = ref 0 in
    let rec fac dss =
      match shared dss with
      | None -> or_of (List.map dss ~f:and_of)
      | Some c ->
          incr taken;
          let s, r = List.partition_tf dss ~f:(fun cs -> List.mem cs c ~equal:same) in
          let qs = List.map s ~f:(List.filter ~f:(fun x -> not (same x c))) in
          let left = fac ([ c ] :: r) in
          if List.exists qs ~f:List.is_empty then left
          else mk_and left (fac (qs @ r))
    in
    let rec go phi =
      match phi with
      | _ when pure phi -> phi
      | BinaryOp (And, a, b, info) ->
          let a' = go a and b' = go b in
          if phys_equal a a' && phys_equal b b' then phi
          else BinaryOp (And, a', b', info)
      | BinaryOp (Or, _, _, _) -> (
          let ds = disjuncts_list_of phi in
          let ds' = List.map ds ~f:go in
          let dss =
            List.map ds' ~f:(fun d ->
                List.dedup_and_sort ~compare:Stdlib.compare (conjuncts_list_of d))
          in
          match shared dss with
          | Some _ ->
              taken := 0;
              let phi' = fac dss in
              if cnf_factor_trace then
                Stdlib.Printf.eprintf "[cnf-factor] disjuncts=%d taken_out=%d\n%!"
                  (List.length ds) !taken;
              phi'
          | None ->
              if List.for_all2_exn ds ds' ~f:phys_equal then phi else or_of ds')
      | _ -> phi
    in
    if cnf_factor_off then phi else go phi

  let cnf_of_plain ~process_pure exi_senv phi =
    let unknowns = Map.key_set exi_senv in
    let phi = factor_shared_conjuncts unknowns phi in
    let aux = function
      | `Definition ->
          cnf_of_aux ~process_pure ~by_parts:false exi_senv unknowns
            Map.Poly.empty phi
      | `By_parts ->
          cnf_of_aux ~process_pure ~by_parts:true exi_senv unknowns
            Map.Poly.empty phi
      | `Deferred ->
          cnf_deferred_set ~process_pure exi_senv unknowns Map.Poly.empty phi
    in
    let aux mode =
      if (not cnf_census_on) || Option.is_some (Stdlib.Domain.DLS.get cnf_census_key)
      then aux mode
      else
        let now = Core_unix.gettimeofday () in
        let c =
          { cc_or = 0; cc_pairs = 0; cc_out = 0; cc_max_out = 0; cc_and = 0;
            cc_single_pure = 0; cc_single_app = 0; cc_defer = 0;
            cc_defer_clauses = 0; cc_defer_app = 0; cc_defer_app_clauses = 0;
            cc_start = now; cc_last = now }
        in
        Stdlib.Domain.DLS.set cnf_census_key (Some c);
        Exn.protect
          ~f:(fun () ->
            let r = aux mode in
            if c.cc_pairs > 100_000 then cc_print "end" c (cc_sharing r)
            else if c.cc_defer > 0 || c.cc_defer_app > 0 then
              cc_print "deferred-end" c "";
            r)
          ~finally:(fun () -> Stdlib.Domain.DLS.set cnf_census_key None)
    in
    let pure_formulas cls =
      Set.Poly.map cls ~f:(fun (ps, ns, phis) ->
          (ps, ns, or_of @@ Set.to_list phis))
    in
    (* [cnf_deferred]'s set differs from [cnf_of_aux]'s only in the shapes of
       its pure parts, which can also change how many clauses of equal
       content the set keeps and the order [Set.Poly.map] inserts them in; so
       its result is rebuilt from its sorted elements ([Set.canon]), one tree
       per content, and the arm it is checked against is rebuilt the same
       way *)
    let run_canon mode () = Set.canon (pure_formulas (aux mode)) in
    if cnf_and_plain_arm then pure_formulas (aux `Definition)
    else if cnf_defer_plain_arm then
      share_checked "cnf-and"
        ~plain:(fun () -> pure_formulas (aux `Definition))
        ~shared:(fun () -> pure_formulas (aux `By_parts))
    else
      share_checked "cnf-defer" ~plain:(run_canon `By_parts)
        ~shared:(run_canon `Deferred)

  (* computed in a scope of [mentions_scope] (and of [with_shared_tvs], so
     that an atom's free variables are read once per shared term node), both
     exact: the same value as without them *)
  let cnf_of ?(process_pure = false) exi_senv phi =
    share_checked "cnf-of"
      ~plain:(fun () -> cnf_of_plain ~process_pure exi_senv phi)
      ~shared:(fun () ->
        match Stdlib.Domain.DLS.get mentions_scope with
        | Some _ -> cnf_of_plain ~process_pure exi_senv phi
        | None ->
            Stdlib.Domain.DLS.set mentions_scope (Some (PhysMemo.create_small ()));
            Exn.protect
              ~f:(fun () ->
                with_shared_tvs (fun () -> cnf_of_plain ~process_pure exi_senv phi))
              ~finally:(fun () -> Stdlib.Domain.DLS.set mentions_scope None))

  (* [cnf_of exi_senv phi] (without [process_pure]) for a formula that is
     already one clause, computed in one pass.

     Contract: returns what [cnf_of exi_senv phi] returns, the same value
     element for element.  It handles [phi] when it is unknown-free and not a
     propositional constant, or a tree of disjunctions whose leaves -- the
     maximal subtrees that mention no unknown, and nothing else -- are each an
     unknown-free subtree that is not a propositional constant, an
     application of an unknown, or the negation of one; anything else (a
     conjunction, an implication, a [let], a binder, a constant leaf, an
     unknown in a term) is handed to [cnf_of] whole.

     Why it is the same value.  On such a tree [cnf_of_aux] tests every
     disjunction node for an unknown with [mentions_none_of], which walks the
     node's whole subtree, and stops at the first node that mentions none;
     otherwise each side gives one clause and the node gives their union.  So
     the result is one clause: its pure part is the set of the maximal
     unknown-free subtrees, its atom sets the unions of the leaves' singletons
     taken at the disjunction nodes bottom up.  Here [mentions_none_of] is
     evaluated once per leaf, and a node's answer is the conjunction of its
     sides' (a disjunction binds nothing, so its free term and predicate
     variables are the unions of its sides'); the atom sets are built by the
     same unions of the same operands, hence as the same values; and the pure
     part, which [cnf_of] reads only as [or_of] of its elements in ascending
     order, is the leaves sorted by the same polymorphic comparison with
     duplicates removed (duplicates compare equal, so they are structurally
     identical).  Why: on a clause set fed back in after an elimination round,
     every clause is such a tree with large pure disjuncts, and [cnf_of_aux]
     walked the pure disjuncts once per disjunction node above them. *)
  let cnf_of_clause_tree exi_senv phi =
    let exception Not_clause in
    let unknowns = Map.key_set exi_senv in
    let is_const = function
      | Atom ((Atom.True _ | Atom.False _), _)
      | UnaryOp (Not, Atom ((Atom.True _ | Atom.False _), _), _) ->
          true
      | _ -> false
    in
    let unknown_app = function
      | Atom.App (Predicate.Var (Ident.Pvar name, _), _, _) ->
          Map.Poly.mem exi_senv (Ident.Tvar name)
      | _ -> false
    in
    (* [`Pure]: the subtree mentions no unknown; [`Clause (ps, ns, pures)]:
       the clause of a subtree that does, its pure leaves in a list *)
    let rec go phi =
      match phi with
      | BinaryOp (Or, a, b, _) -> (
          match (go a, go b) with
          | `Pure, `Pure -> `Pure
          | ra, rb ->
              let side phi = function
                | `Pure ->
                    if is_const phi then raise Not_clause;
                    (Set.Poly.empty, Set.Poly.empty, [ phi ])
                | `Clause c -> c
              in
              let ps1, ns1, l1 = side a ra and ps2, ns2, l2 = side b rb in
              `Clause (Set.union ps1 ps2, Set.union ns1 ns2, l1 @ l2))
      | _ when mentions_none_of unknowns phi -> `Pure
      | Atom (atom, _) when unknown_app atom ->
          `Clause (Set.Poly.singleton atom, Set.Poly.empty, [])
      | UnaryOp (Not, Atom (atom, _), _) when unknown_app atom ->
          `Clause (Set.Poly.empty, Set.Poly.singleton atom, [])
      | _ -> raise Not_clause
    in
    match go phi with
    | `Pure when not (is_const phi) ->
        Set.Poly.singleton (Set.Poly.empty, Set.Poly.empty, phi)
    | `Clause (ps, ns, pures) ->
        Set.Poly.singleton
          ( ps,
            ns,
            or_of @@ List.dedup_and_sort ~compare:Stdlib.compare pures )
    | `Pure -> cnf_of exi_senv phi
    | exception Not_clause -> cnf_of exi_senv phi

  let to_cnf ?(process_pure = false) =
    cnf_of ~process_pure Map.Poly.empty (*ToDo:check*)
    >> Set.Poly.map ~f:(fun (pos, neg, pure) ->
        or_of
        @@ (pure :: (Set.to_list @@ Set.Poly.map pos ~f:mk_atom))
        @ Set.to_list
        @@ Set.Poly.map neg ~f:(mk_atom >> mk_neg))

  let pnf_of f = Tuple2.uncurry mk_binds @@ split_quantifiers f

  (* assume that [phi] is in NNF as [nnf_of] gives it ([Iff] and [Xor] may
     remain), let-normalized and alpha-converted: a universal is lifted into
     the context by name, so a binder spelled like another universal or a free
     variable is merged with it *)
  (* [uni_senv] is the universal context the formula sits in: its free term
     variables, which the clause quantifies universally around every existential
     in it.  A witness may depend on those its existential's body mentions, so they
     belong in the arguments of the Skolem function; leaving one of them out forces
     the witness to be uniform in it and turns a satisfiable input into an
     unsatisfiable one (the others may be left out, see below).  Callers that pass
     a closed formula, or that want the witness independent of the context, leave
     it empty. *)
  (* [dep_filter] decides which of the enclosing universals a witness may see,
     among those its body does NOT mention: a universal free in the body is
     always kept, whatever the filter returns.  The default lets it see all of
     them, which is right for an ordinary existential; a dependency-quantified
     system passes the dependency sets of the unknowns under the existential.
     Equisatisfiable both ways: under fixed interpretations of the unknowns,
     the body's truth depends on the universals only through those free in it
     -- an unknown's dependency set is among its explicit arguments, so it is
     free in the body too -- and so a witness that reads only them exists
     whenever any witness does (choice, every sort non-empty).  Letting the
     witness see more silently solves the problem with its dependency sets
     enlarged, a weaker problem whose [sat] does not transfer back; letting it
     see less than the body mentions forces it uniform in a universal it must
     follow, a stronger problem whose [unsat] does not transfer back. *)
  (* With [body_variables_only], of the universals in scope a witness of
     [exists ys. psi] is given only those free in [psi] (inner Skolemisation), and
     those [always_visible] keeps.  Equisatisfiable in both directions, for the same
     reason miniscoping is: [psi] is at a positive
     position in negation normal form, so its truth under a witness [f(xs)] depends
     on [xs] only through the variables free in it and the interpretations of the
     unknowns in it, which are fixed while the witness is chosen; given any witness
     [f] that works, [g(vs) := some ys with psi(vs, ys), if there is one] works too
     and reads only those variables [vs] (choice, and every sort is non-empty).  A
     universal that occurs only in the premise of the clause -- a guard [A(w)] beside
     the existential -- is therefore no argument of the witness.  Giving it one is
     not wrong but multiplies the space of witnesses: on a two-component contract
     problem whose quantified sort is instantiated at four elements, one such guard
     variable per witness made the single solver query undecided past 100 s where
     without it the same query is refuted in about 2 s.  [always_visible] is for a
     caller whose unknowns may read a universal they are not applied to (a
     dependency set's universal functions, filtered by [dep_filter] instead).
     What it does not preserve is a solver's question, whether a solution is
     DEFINABLE: the witness [g] above is a choice, and the dropped universal is
     often the term that names one -- for [forall w. A(w) => exists y. P(y)] with
     [P] implied by [A], [y := w] is a witness only while [w] is an argument, and
     without it no term may exist.  So it is off by default: measured on the
     inputs where it changes the problem, it gains refutations and loses [sat]
     answers of exactly that shape. *)
  let skolemize ?(dep_filter = fun _ args -> args) ?(body_variables_only = false)
      ?(always_visible = fun _ -> false) ~uni_senv ~use_fn_pred ~only_impure =
    let rec aux senv fsenv = function
      | Atom (_, _) as phi ->
          (* assume that phi does not contain quantifiers *)
          (senv, fsenv, phi)
      | UnaryOp (unop, phi, _) ->
          let senv, fsenv, phi = aux senv fsenv phi in
          (senv, fsenv, mk_unop unop phi)
      | BinaryOp (((Iff | Xor) as op), phi1, phi2, _)
        when not (is_quantifier_free phi1 && is_quantifier_free phi2) ->
          (* [nnf_of] keeps [Iff] and [Xor], and each operand of one occurs at
             both polarities, so a quantifier in it is existential in one
             reading and universal in the other.  Skolemising it in place
             replaced [forall y. not P(y)] -- the reading of [exists y. P(y)]
             under [xor _ true] -- by [not P(sk)], which is weaker: with [P(0)]
             beside it a contradiction became satisfiable.  So the connective
             is expanded into conjunctions and disjunctions of the operands and
             their negations, each in NNF; the negated copies get fresh binder
             names, since the arms below assume alpha-converted input. *)
          let neg phi = aconv_tvar (nnf_of (mk_neg phi)) in
          aux senv fsenv
            (match op with
             | Iff -> mk_or (mk_and phi1 phi2) (mk_and (neg phi1) (neg phi2))
             | _ -> mk_or (mk_and phi1 (neg phi2)) (mk_and (neg phi1) phi2))
      | BinaryOp (binop, phi1, phi2, _) ->
          let senv, fsenv, phi1 = aux senv fsenv phi1 in
          let senv, fsenv, phi2 = aux senv fsenv phi2 in
          (senv, fsenv, mk_binop binop phi1 phi2)
      | Bind (Forall, uni_senv, phi, _) ->
          aux (Map.force_merge (Map.of_list_exn uni_senv) senv) fsenv phi
      | Bind (Exists, exi_senv, phi, _) ->
          if only_impure && (Set.is_empty @@ pvs_of phi) then
            (* A pure existential -- no unknown under it -- is a quantified
               CONSTRAINT and is left for the SMT solver as it stands.  It must
               be left WHOLE: descending into its body would run the [Forall]
               arm above on any universal inside it, and that arm merges the
               binder into the clause-level environment and drops it, which
               lifts the universal OUT across a surviving existential --
               [exists m. forall c. psi] becomes [forall c. exists m. psi],
               the first implies the second and not conversely, so every clause
               whose premise is forall-exists was relaxed and a specification
               that does not hold answered sat.  The general rule: a universal
               may be lifted only across binders that are themselves being
               removed here, never across one that stays. *)
            (senv, fsenv, mk_exists exi_senv phi)
          else
            let args =
              let free = tvs_of phi in
              let in_scope =
                List.filter (Map.Poly.to_alist senv) ~f:(fun (x, _) ->
                    (not body_variables_only) || Set.mem free x
                    || always_visible x)
              in
              (* [dep_filter] may drop only a universal the body does not
                 mention: one the body reads can decide which values are
                 witnesses, so a witness blind to it is forced uniform in it
                 and a satisfiable input is refuted.  A written [forall a. X(a)
                 => K(a)] in a clause body is such an existential here
                 ([exists a. X(a) /\ not K(a)]), and its witness is a point of
                 [X] outside [K], however little [K] depends on. *)
              let allowed =
                Set.Poly.of_list @@ List.map ~f:fst
                @@ dep_filter (pvs_of phi) in_scope
              in
              List.filter in_scope ~f:(fun (x, _) ->
                  Set.mem free x || Set.mem allowed x)
            in
            if use_fn_pred then
              let sub, senv, fsenv, fnpv_apps =
                List.fold ~init:(Map.Poly.empty, senv, fsenv, []) exi_senv
                  ~f:(fun
                      (sub, senv, fsenv, fnpv_apps) (Ident.Tvar name, sort) ->
                    let sk_tvar =
                      let prefix = Some ("#skolem_" ^ name) in
                      Ident.mk_fresh_tvar ~prefix ()
                    in
                    let sorts = List.map ~f:snd args @ [ sort ] in
                    let pvar =
                      let (Ident.Pvar new_name) = Ident.mk_fresh_pvar () in
                      Ident.(Pvar ("FN" ^ divide_flag ^ name ^ new_name))
                    in
                    let ret = Term.mk_var sk_tvar sort in
                    let fnpv_app =
                      Atom.mk_pvar_app pvar sorts
                      @@ Term.of_sort_env args @ [ ret ]
                    in
                    ( Map.Poly.add_exn sub ~key:(Ident.Tvar name) ~data:ret,
                      Map.Poly.add_exn senv ~key:sk_tvar ~data:sort,
                      Map.Poly.add_exn fsenv ~key:(Ident.pvar_to_tvar pvar)
                        ~data:(Sort.mk_fun @@ sorts @ [ T_bool.SBool ]),
                      Formula.mk_atom fnpv_app :: fnpv_apps ))
              in
              aux senv fsenv
                Formula.(mk_imply (and_of fnpv_apps) (subst sub phi))
            else
              let sub, fsenv =
                List.fold ~init:(Map.Poly.empty, fsenv) exi_senv
                  ~f:(fun (sub, fsenv) (Ident.Tvar name, sret) ->
                    let sk_tvar =
                      let prefix = Some ("#skolem_" ^ name) in
                      Ident.mk_fresh_tvar ~prefix ()
                    in
                    let sargs = List.map ~f:snd args in
                    let fapp =
                      Term.mk_fvar_app sk_tvar sargs sret
                      @@ Term.of_sort_env args
                    in
                    ( Map.Poly.add_exn sub ~key:(Ident.Tvar name) ~data:fapp,
                      Map.Poly.add_exn fsenv ~key:sk_tvar
                        ~data:(Sort.mk_fun (sargs @ [ sret ])) ))
              in
              aux senv fsenv (Formula.subst sub phi)
      | Bind (Random _, _, _, _) -> assert false (*ToDo*)
      | LetRec (_, _, _) -> assert false
      | LetFormula (var, sort, def, body, info) ->
          let senv, fsenv, body =
            aux (Map.Poly.add_exn ~key:var ~data:sort senv) fsenv body
          in
          (senv, fsenv, LetFormula (var, sort, def, body, info))
    in
    aux uni_senv Map.Poly.empty

  (** Observation *)

  let threshold = 10
  let enable = false
  let drop_let = true

  (* assume that [phi] is let-normalized *)
  let psym_pvar_apps_of ?(simplifier = Fn.id) phi =
    let pos, neg = atoms_of phi in
    let pos =
      Set.Poly.filter_map pos ~f:(fun atm ->
          try
            let atm =
              to_atom
              @@ (if drop_let then body_of_let else elim_let ~map:Map.Poly.empty)
              @@ simplifier @@ replace_let_body phi @@ mk_atom atm
            in
            let size =
              Atom.ast_size atm
              (*ToDo*)
            in
            (*print_endline @@ "size: " ^ string_of_int size;*)
            if enable && size >= threshold then None else Some atm
          with exn_ when not (Common.Timer.is_async exn_) -> None)
    in
    let neg =
      Set.Poly.filter_map neg ~f:(fun atm ->
          try
            let atm =
              to_atom
              @@ (if drop_let then body_of_let else elim_let ~map:Map.Poly.empty)
              @@ simplifier @@ replace_let_body phi @@ mk_atom atm
            in
            let size =
              Atom.ast_size atm
              (*ToDo*)
            in
            (*print_endline @@ "size: " ^ string_of_int size;*)
            if enable && size >= threshold then None else Some atm
          with exn_ when not (Common.Timer.is_async exn_) -> None)
    in
    let psyms, pos_pvars =
      Set.fold ~init:([], []) pos ~f:(fun (symapps, papps) atom ->
          if Atom.is_psym_app atom then (atom :: symapps, papps)
          else if Atom.is_pvar_app atom then (symapps, atom :: papps)
          else (symapps, papps))
    in
    let psyms, neg_pvars =
      Set.fold ~init:(psyms, []) neg ~f:(fun (symapps, papps) atom ->
          if Atom.is_psym_app atom then
            match Atom.negate atom with
            | None -> (symapps, papps)
            | Some neg_atom -> (neg_atom :: symapps, papps)
          else if Atom.is_pvar_app atom then (symapps, atom :: papps)
          else (symapps, papps))
    in
    (psyms, pos_pvars, neg_pvars)

  (* [pvar_apps_of ?simplifier phi] is the second and third components of
     [psym_pvar_apps_of ?simplifier phi], the same lists in the same order,
     computed by simplifying only the atoms that mention a predicate variable.
     An atom that mentions none cannot become a predicate-variable application
     under simplification, and each atom is simplified on its own, so the
     atoms kept, and the set each list is folded from, are the same; what is
     saved is the simplification of every other atom, which on a clause of a
     few hundred atoms over two or three applications is nearly all of it. *)
  let pvar_apps_of ?(simplifier = Fn.id) phi =
    let pos, neg = atoms_of phi in
    let keep = Set.filter ~f:(fun atm -> not (Set.is_empty (Atom.pvs_of atm))) in
    let simp atms =
      Set.Poly.filter_map (keep atms) ~f:(fun atm ->
          try
            Some
              (to_atom
              @@ (if drop_let then body_of_let else elim_let ~map:Map.Poly.empty)
              @@ simplifier @@ replace_let_body phi @@ mk_atom atm)
          with exn_ when not (Common.Timer.is_async exn_) -> None)
    in
    let papps atms =
      Set.fold ~init:[] (simp atms) ~f:(fun papps atom ->
          if Atom.is_psym_app atom then papps
          else if Atom.is_pvar_app atom then atom :: papps
          else papps)
    in
    (papps pos, papps neg)
end

and T_bool :
  (Type.T_boolType
    with type formula := Formula.t
     and type atom := Atom.t
     and type term := Term.t) = struct
  type fun_sym += Formula of Formula.t | IfThenElse
  type pred_sym += Eq | Neq
  type Sort.t += SBool

  (** Observation *)

  let is_atom = function
    | Term.FunApp (Formula (Formula.Atom (_, _)), [], _) -> true
    | _ -> false

  let is_true = function
    | Term.FunApp (Formula (Formula.Atom (Atom.True _, _)), [], _) -> true
    | _ -> false

  let is_false = function
    | Term.FunApp (Formula (Formula.Atom (Atom.False _, _)), [], _) -> true
    | _ -> false

  let is_formula = function
    | Term.FunApp (Formula _, [], _) -> true
    | _ -> false

  let is_sbool = Term.sort_of >> Term.is_bool_sort

  (** Construction *)

  let of_formula ?(info = Dummy) = function
    | Formula.Atom (Atom.App (Predicate.Psym Eq, [ t1; t2 ], _), _)
      when is_true t2 ->
        t1
    | Formula.Atom (Atom.App (Predicate.Psym Eq, [ t1; t2 ], _), _)
      when is_true t1 ->
        t2
    | Formula.Atom (Atom.App (Predicate.Psym Neq, [ t1; t2 ], _), _)
      when is_false t2 ->
        t1
    | Formula.Atom (Atom.App (Predicate.Psym Neq, [ t1; t2 ], _), _)
      when is_false t1 ->
        t2
    | phi -> Term.mk_fsym_app (Formula phi) [] ~info

  let of_atom ?(info = Dummy) atom = of_formula (Formula.mk_atom atom) ~info
  let mk_true ?(info = Dummy) () = of_atom (Atom.mk_true ()) ~info
  let mk_false ?(info = Dummy) () = of_atom (Atom.mk_false ()) ~info
  let make ?(info = Dummy) b = if b then mk_true ~info () else mk_false ~info ()
  let mk_eq ?(info = Dummy) t1 t2 = Atom.mk_psym_app Eq [ t1; t2 ] ~info
  let mk_neq ?(info = Dummy) t1 t2 = Atom.mk_psym_app Neq [ t1; t2 ] ~info

  let mk_eqs ts =
    List.concat_mapi ts ~f:(fun i t ->
        List.foldi ts ~init:[] ~f:(fun i1 ret t1 ->
            if i1 <= i || Stdlib.(Term.sort_of t <> Term.sort_of t1) then ret
            else mk_eq t t1 :: ret))

  let mk_if_then_else ?(info = Dummy) cond then_ else_ =
    Term.mk_fsym_app IfThenElse [ cond; then_; else_ ] ~info

  let ifte ?(info = Dummy) phi = mk_if_then_else ~info (of_formula phi)

  let rec negate = function
    | Term.Var (x, s, _) ->
        assert (Term.is_bool_sort s);
        of_atom @@ Atom.of_neg_bool_var x
    | Term.FunApp (Formula phi, _, _) -> of_formula @@ Formula.negate phi
    | Term.FunApp (IfThenElse, [ t1; t2; t3 ], _) ->
        mk_if_then_else t1 (negate t2) (negate t3)
    | term ->
        if true then of_atom @@ Atom.of_neg_bool_term term
        else
          failwith
          @@ sprintf "[T_bool.negate] %s not supported"
          @@ Term.str_of term

  (** Destruction *)

  let let_bool = function
    | Term.FunApp (Formula (Formula.Atom (Atom.True _, _)), [], _) -> true
    | Term.FunApp (Formula (Formula.Atom (Atom.False _, _)), [], _) -> false
    | _ -> assert false

  let let_formula = function
    | Term.FunApp (Formula phi, [], _) -> phi
    | _ -> assert false
end

and T_int :
  (Type.T_intType with type iterm := Term.t and type iatom := Atom.t) = struct
  type fun_sym +=
    | Int of Z.t
    | Neg
    | Nop
    | Abs
    | Add
    | Sub
    | Mul
    | Div of Value.modulo
    | Rem of Value.modulo
    | Power
    | Case of int

  type pred_sym += Leq | Geq | Lt | Gt | PDiv | NotPDiv
  type Sort.t += SInt | SRefInt | SUnrefInt

  (** Construction *)

  let mk_int ?(info = Dummy) n = Term.mk_fsym_app (Int n) [] ~info
  let from_int ?(info = Dummy) n = mk_int (Z.of_int n) ~info
  let zero ?(info = Dummy) () = mk_int Z.zero ~info
  let one ?(info = Dummy) () = mk_int Z.one ~info
  let minus_one ?(info = Dummy) () = mk_int Z.minus_one ~info
  let hundred ?(info = Dummy) () = from_int 100 ~info
  let mk_add ?(info = Dummy) t1 t2 = Term.mk_fsym_app Add [ t1; t2 ] ~info
  let mk_sub ?(info = Dummy) t1 t2 = Term.mk_fsym_app Sub [ t1; t2 ] ~info
  let mk_mul ?(info = Dummy) t1 t2 = Term.mk_fsym_app Mul [ t1; t2 ] ~info
  let mk_div ?(info = Dummy) m t1 t2 = Term.mk_fsym_app (Div m) [ t1; t2 ] ~info
  let mk_rem ?(info = Dummy) m t1 t2 = Term.mk_fsym_app (Rem m) [ t1; t2 ] ~info
  let mk_neg ?(info = Dummy) t = Term.mk_fsym_app Neg [ t ] ~info

  (* let mk_neg ?(info=Dummy) t =
     mk_mul (mk_int (Z.neg Z.one) ~info) t ~info*)
  let mk_abs ?(info = Dummy) t = Term.mk_fsym_app Abs [ t ] ~info
  let mk_power ?(info = Dummy) t1 t2 = Term.mk_fsym_app Power [ t1; t2 ] ~info

  let mk_case ?(info = Dummy) n cond branches =
    Term.mk_fsym_app (Case n) (cond :: branches) ~info

  let mk_sum ?(info = Dummy) t ts = List.fold ~init:t ts ~f:(mk_add ~info)
  let mk_prod ?(info = Dummy) t ts = List.fold ~init:t ts ~f:(mk_mul ~info)
  let mk_leq ?(info = Dummy) t1 t2 = Atom.mk_psym_app Leq [ t1; t2 ] ~info
  let mk_geq ?(info = Dummy) t1 t2 = Atom.mk_psym_app Geq [ t1; t2 ] ~info
  let mk_lt ?(info = Dummy) t1 t2 = Atom.mk_psym_app Lt [ t1; t2 ] ~info
  let mk_gt ?(info = Dummy) t1 t2 = Atom.mk_psym_app Gt [ t1; t2 ] ~info
  let mk_pdiv ?(info = Dummy) t1 t2 = Atom.mk_psym_app PDiv [ t1; t2 ] ~info

  let mk_not_pdiv ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app NotPDiv [ t1; t2 ] ~info

  let mk_min ?(info = Dummy) t1 t2 =
    T_bool.ifte (Formula.mk_atom @@ mk_leq t1 t2) t1 t2 ~info

  let mk_max ?(info = Dummy) t1 t2 =
    T_bool.ifte (Formula.mk_atom @@ mk_leq t1 t2) t2 t1 ~info

  (*let abs t = T_bool.ifte (Formula.geq t (zero ())) t (mk_neg t)*)
  let l1_norm ts = mk_sum (zero ()) (List.map ~f:mk_abs ts)
  let l2_norm_sq ts = mk_sum (zero ()) (List.map ~f:(fun t -> mk_mul t t) ts)

  (** Destruction *)

  let let_int = function Term.FunApp (Int n, [], _) -> n | _ -> assert false

  let let_add = function
    | Term.FunApp (Add, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_sub = function
    | Term.FunApp (Sub, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_mul = function
    | Term.FunApp (Mul, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_div = function
    | Term.FunApp (Div m, [ t1; t2 ], info) -> (m, t1, t2, info)
    | _ -> assert false

  let let_rem = function
    | Term.FunApp (Rem m, [ t1; t2 ], info) -> (m, t1, t2, info)
    | _ -> assert false

  let let_neg = function
    | Term.FunApp (Neg, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_abs = function
    | Term.FunApp (Abs, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_power = function
    | Term.FunApp (Power, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_leq = function
    | Atom.App (Predicate.Psym Leq, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_geq = function
    | Atom.App (Predicate.Psym Geq, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_lt = function
    | Atom.App (Predicate.Psym Lt, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_gt = function
    | Atom.App (Predicate.Psym Gt, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_pdiv = function
    | Atom.App (Predicate.Psym PDiv, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_not_pdiv = function
    | Atom.App (Predicate.Psym NotPDiv, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  (** Observation *)

  let is_sint t = Term.is_int_sort @@ Term.sort_of t
  let is_int = function Term.FunApp (Int _, [], _) -> true | _ -> false
  let is_add = function Term.FunApp (Add, _, _) -> true | _ -> false
  let is_sub = function Term.FunApp (Sub, _, _) -> true | _ -> false
  let is_mul = function Term.FunApp (Mul, _, _) -> true | _ -> false
  let is_div = function Term.FunApp (Div _, _, _) -> true | _ -> false
  let is_rem = function Term.FunApp (Rem _, _, _) -> true | _ -> false
  let is_neg = function Term.FunApp (Neg, _, _) -> true | _ -> false
  let is_abs = function Term.FunApp (Abs, _, _) -> true | _ -> false
  let is_power = function Term.FunApp (Power, _, _) -> true | _ -> false

  let is_zero = function
    | Term.FunApp (Int i, _, _) when Z.Compare.(i = Z.zero) -> true
    | _ -> false

  let is_unit = function
    | Term.FunApp (Int i, _, _) when Z.Compare.(i = Z.one) -> true
    | _ -> false

  let is_minus_one = function
    | Term.FunApp (Int i, _, _) when Z.Compare.(i = Z.minus_one) -> true
    | _ -> false

  let psym_of_atom = function
    | Atom.App (Predicate.Psym sym, _, _) -> sym
    | _ -> assert false

  let is_leq atom = Stdlib.(Leq = psym_of_atom atom)
  let is_geq atom = Stdlib.(Geq = psym_of_atom atom)
  let is_lt atom = Stdlib.(Lt = psym_of_atom atom)
  let is_gt atom = Stdlib.(Gt = psym_of_atom atom)
  let is_pdiv atom = Stdlib.(PDiv = psym_of_atom atom)
  let is_not_pdiv atom = Stdlib.(NotPDiv = psym_of_atom atom)
end

and T_real :
  (Type.T_realType with type rterm := Term.t and type ratom := Atom.t) = struct
  type fun_sym +=
    | Real of Q.t
    | Alge of Term.t * int
    | RNeg
    | RAbs
    | RAdd
    | RSub
    | RMul
    | RDiv
    | RPower

  type pred_sym += RLeq | RGeq | RLt | RGt
  type Sort.t += SReal

  (** Construction *)

  let mk_real ?(info = Dummy) f = Term.mk_fsym_app (Real f) [] ~info
  (* The polynomial is kept inside the symbol rather than as its argument: as
     an argument its variable [x] was a free variable of every term holding
     the number, so a substitution or a model completion that gave [x] a value
     rewrote the polynomial into a constant, and Z3 rejected the [root-obj]
     encoded from it ("polynomial does have sufficient roots"). *)
  let mk_alge ?(info = Dummy) t n = Term.mk_fsym_app (Alge (t, n)) [] ~info
  let rzero ?(info = Dummy) () = mk_real Q.zero ~info
  let rone ?(info = Dummy) () = mk_real Q.one ~info
  let rminus_one ?(info = Dummy) () = mk_real Q.minus_one ~info
  let mk_radd ?(info = Dummy) t1 t2 = Term.mk_fsym_app RAdd [ t1; t2 ] ~info
  let mk_rsub ?(info = Dummy) t1 t2 = Term.mk_fsym_app RSub [ t1; t2 ] ~info
  let mk_rmul ?(info = Dummy) t1 t2 = Term.mk_fsym_app RMul [ t1; t2 ] ~info
  let mk_rdiv ?(info = Dummy) t1 t2 = Term.mk_fsym_app RDiv [ t1; t2 ] ~info
  let mk_rneg ?(info = Dummy) t = Term.mk_fsym_app RNeg [ t ] ~info

  (* let mk_neg ?(info=Dummy) t =
     mk_mul (mk_int (Z.neg Z.one) ~info) t ~info*)
  let mk_rabs ?(info = Dummy) t = Term.mk_fsym_app RAbs [ t ] ~info
  let mk_rpower ?(info = Dummy) t1 t2 = Term.mk_fsym_app RPower [ t1; t2 ] ~info
  let mk_rsum ?(info = Dummy) t ts = List.fold ~init:t ts ~f:(mk_radd ~info)
  let mk_rprod ?(info = Dummy) t ts = List.fold ~init:t ts ~f:(mk_rmul ~info)
  let mk_rleq ?(info = Dummy) t1 t2 = Atom.mk_psym_app RLeq [ t1; t2 ] ~info
  let mk_rgeq ?(info = Dummy) t1 t2 = Atom.mk_psym_app RGeq [ t1; t2 ] ~info
  let mk_rlt ?(info = Dummy) t1 t2 = Atom.mk_psym_app RLt [ t1; t2 ] ~info
  let mk_rgt ?(info = Dummy) t1 t2 = Atom.mk_psym_app RGt [ t1; t2 ] ~info

  let mk_rmin ?(info = Dummy) t1 t2 =
    T_bool.ifte (Formula.mk_atom @@ mk_rleq t1 t2) t1 t2 ~info

  let mk_rmax ?(info = Dummy) t1 t2 =
    T_bool.ifte (Formula.mk_atom @@ mk_rleq t1 t2) t2 t1 ~info

  let l1_norm ts = mk_rsum (rzero ()) (List.map ~f:mk_rabs ts)
  let l2_norm_sq ts = mk_rsum (rzero ()) (List.map ~f:(fun t -> mk_rmul t t) ts)

  (** Destruction *)

  let let_real = function
    | Term.FunApp (Real f, [], _) -> f
    | t -> failwith @@ sprintf "%s is not real" @@ Term.str_of t

  let let_alge = function
    | Term.FunApp (Alge (t, n), [], _) -> (t, n)
    | _ -> assert false

  let let_radd = function
    | Term.FunApp (RAdd, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_rsub = function
    | Term.FunApp (RSub, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_rmul = function
    | Term.FunApp (RMul, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_rdiv = function
    | Term.FunApp (RDiv, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_rneg = function
    | Term.FunApp (RNeg, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_rabs = function
    | Term.FunApp (RAbs, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_rpower = function
    | Term.FunApp (RPower, [ phi1; phi2 ], info) -> (phi1, phi2, info)
    | _ -> assert false

  let let_rleq = function
    | Atom.App (Predicate.Psym RLeq, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_rgeq = function
    | Atom.App (Predicate.Psym RGeq, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_rlt = function
    | Atom.App (Predicate.Psym RLt, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_rgt = function
    | Atom.App (Predicate.Psym RGt, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  (** Observation *)

  let is_sreal t = Term.is_real_sort @@ Term.sort_of t
  let is_real = function Term.FunApp (Real _, [], _) -> true | _ -> false
  let is_alge = function Term.FunApp (Alge _, [], _) -> true | _ -> false
  let is_radd = function Term.FunApp (RAdd, _, _) -> true | _ -> false
  let is_rsub = function Term.FunApp (RSub, _, _) -> true | _ -> false
  let is_rmul = function Term.FunApp (RMul, _, _) -> true | _ -> false
  let is_rdiv = function Term.FunApp (RDiv, _, _) -> true | _ -> false
  let is_rneg = function Term.FunApp (RNeg, _, _) -> true | _ -> false
  let is_rabs = function Term.FunApp (RAbs, _, _) -> true | _ -> false
  let is_rpower = function Term.FunApp (RPower, _, _) -> true | _ -> false

  let is_rzero = function
    | Term.FunApp (Real r, _, _) when Q.(r = zero) -> true
    | _ -> false

  let is_runit = function
    | Term.FunApp (Real r, _, _) when Q.(r = one) -> true
    | _ -> false

  let is_rminus_one = function
    | Term.FunApp (Real r, _, _) when Q.(r = minus_one) -> true
    | _ -> false

  let psym_of_atom = function
    | Atom.App (Predicate.Psym sym, _, _) -> sym
    | _ -> assert false

  let is_rleq atom = Stdlib.(RLeq = psym_of_atom atom)
  let is_rgeq atom = Stdlib.(RGeq = psym_of_atom atom)
  let is_rlt atom = Stdlib.(RLt = psym_of_atom atom)
  let is_rgt atom = Stdlib.(RGt = psym_of_atom atom)
end

and T_bv :
  (Type.T_bvType with type bvterm := Term.t and type bvatom := Atom.t) = struct
  type size = int (* bits *) option
  type signed = bool (* signed/unsigned *) option

  type fun_sym +=
    | BVNum of size * Z.t
    | BVNot of size
    | BVAnd of size
    | BVOr of size
    | BVXor of size
    | BVNand of size
    | BVNor of size
    | BVXnor of size
    | BVNeg of size
    | BVAdd of size
    | BVSub of size
    | BVMul of size
    | BVDiv of size * signed
    | BVRem of size * signed
    | BVSMod of size
    | BVSHL of size
    | BVLSHR of size
    | BVASHR of size
    | BVEXTRACT of size * int * int
    | BVSEXT of size * int
    | BVZEXT of size * int
    | BVCONCAT of size * size

  type pred_sym +=
    | BVLeq of size * signed
    | BVGeq of size * signed
    | BVLt of size * signed
    | BVGt of size * signed

  type Sort.t += SBV of size

  (** Observation *)

  (* the width and signedness a term means where its sort or symbol carries
     none ([None]): 32 bits, signed.  Nothing infers these, since the
     information is absent from the input.  No reader sets them: the T2
     reader writes its configured default width and signedness into every
     width-less sort and symbol it builds ([Ast.IntegerReading.Bit_vector]),
     so these are read only for a width-less term from elsewhere, such as a
     printed [?] width read back. *)
  let default_bits = ref 32
  let default_signed = ref true
  let bits_of = function None -> !default_bits | Some bits -> bits
  let is_signed = function None -> !default_signed | Some signed -> signed

  (** Construction *)

  let mk_bvnum ?(info = Dummy) ~size n =
    Term.mk_fsym_app (BVNum (size, int2bv (bits_of size) n)) [] ~info

  let mk_bvnot ?(info = Dummy) ~size t =
    Term.mk_fsym_app (BVNot size) [ t ] ~info

  let mk_bvand ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVAnd size) [ t1; t2 ] ~info

  let mk_bvor ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVOr size) [ t1; t2 ] ~info

  let mk_bvxor ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVXor size) [ t1; t2 ] ~info

  let mk_bvnand ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVNand size) [ t1; t2 ] ~info

  let mk_bvnor ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVNor size) [ t1; t2 ] ~info

  let mk_bvxnor ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVXnor size) [ t1; t2 ] ~info

  let mk_bvneg ?(info = Dummy) ~size t =
    Term.mk_fsym_app (BVNeg size) [ t ] ~info

  let mk_bvadd ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVAdd size) [ t1; t2 ] ~info

  let mk_bvsub ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVSub size) [ t1; t2 ] ~info

  let mk_bvmul ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVMul size) [ t1; t2 ] ~info

  let mk_bvdiv ?(info = Dummy) ~size ~signed t1 t2 =
    Term.mk_fsym_app (BVDiv (size, signed)) [ t1; t2 ] ~info

  let mk_bvrem ?(info = Dummy) ~size ~signed t1 t2 =
    Term.mk_fsym_app (BVRem (size, signed)) [ t1; t2 ] ~info

  let mk_bvsmod ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVSMod size) [ t1; t2 ] ~info

  let mk_bvshl ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVSHL size) [ t1; t2 ] ~info

  let mk_bvlshr ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVLSHR size) [ t1; t2 ] ~info

  let mk_bvashr ?(info = Dummy) ~size t1 t2 =
    Term.mk_fsym_app (BVASHR size) [ t1; t2 ] ~info

  let mk_bvextract ?(info = Dummy) ~size h l t1 =
    Term.mk_fsym_app (BVEXTRACT (size, h, l)) [ t1 ] ~info

  let mk_bvsext ?(info = Dummy) ~size ext t1 =
    Term.mk_fsym_app (BVSEXT (size, ext)) [ t1 ] ~info

  let mk_bvzext ?(info = Dummy) ~size ext t1 =
    Term.mk_fsym_app (BVZEXT (size, ext)) [ t1 ] ~info

  let mk_bvconcat ?(info = Dummy) ~size1 ~size2 t1 t2 =
    Term.mk_fsym_app (BVCONCAT (size1, size2)) [ t1; t2 ] ~info

  let mk_bvleq ?(info = Dummy) ~size ~signed t1 t2 =
    Atom.mk_psym_app (BVLeq (size, signed)) [ t1; t2 ] ~info

  let mk_bvgeq ?(info = Dummy) ~size ~signed t1 t2 =
    Atom.mk_psym_app (BVGeq (size, signed)) [ t1; t2 ] ~info

  let mk_bvlt ?(info = Dummy) ~size ~signed t1 t2 =
    Atom.mk_psym_app (BVLt (size, signed)) [ t1; t2 ] ~info

  let mk_bvgt ?(info = Dummy) ~size ~signed t1 t2 =
    Atom.mk_psym_app (BVGt (size, signed)) [ t1; t2 ] ~info

  let bvzero ?(info = Dummy) ~size () = mk_bvnum ~info ~size Z.zero
  let bvone ?(info = Dummy) ~size () = mk_bvnum ~info ~size Z.one

  let bvminus_one ?(info = Dummy) ~size () =
    mk_bvnum ~info ~size (bvneg (bits_of size) Z.one)

  let bvmin ?(info = Dummy) ~size ~signed () =
    mk_bvnum ~info ~size (min_num2s (bits_of size) (is_signed signed))

  let bvmax ?(info = Dummy) ~size ~signed () =
    mk_bvnum ~info ~size (max_num2s (bits_of size) (is_signed signed))

  let mk_bvsum ?(info = Dummy) ~size t ts =
    List.fold ~init:t ts ~f:(mk_bvadd ~info ~size)

  (** Destruction *)

  let let_bv = function
    | Term.FunApp (BVNum (size, n), [], _) -> (size, n)
    | _ -> assert false

  let let_bvnot = function
    | Term.FunApp (BVNot size, [ t1 ], info) -> (size, t1, info)
    | _ -> assert false

  let let_bvand = function
    | Term.FunApp (BVAnd size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvor = function
    | Term.FunApp (BVOr size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvxor = function
    | Term.FunApp (BVXor size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvnand = function
    | Term.FunApp (BVNand size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvnor = function
    | Term.FunApp (BVNor size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvxnor = function
    | Term.FunApp (BVXnor size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvneg = function
    | Term.FunApp (BVNeg size, [ t1 ], info) -> (size, t1, info)
    | _ -> assert false

  let let_bvadd = function
    | Term.FunApp (BVAdd size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvsub = function
    | Term.FunApp (BVSub size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvmul = function
    | Term.FunApp (BVMul size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvdiv = function
    | Term.FunApp (BVDiv (size, signed), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  let let_bvrem = function
    | Term.FunApp (BVRem (size, signed), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  let let_bvsmod = function
    | Term.FunApp (BVSMod size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvshl = function
    | Term.FunApp (BVSHL size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvlshr = function
    | Term.FunApp (BVLSHR size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvashr = function
    | Term.FunApp (BVASHR size, [ t1; t2 ], info) -> (size, t1, t2, info)
    | _ -> assert false

  let let_bvextract = function
    | Term.FunApp (BVEXTRACT (size, h, l), [ t1 ], info) ->
        (size, h, l, t1, info)
    | _ -> assert false

  let let_bvsext = function
    | Term.FunApp (BVSEXT (size, ext), [ t1 ], info) -> (size, ext, t1, info)
    | _ -> assert false

  let let_bvzext = function
    | Term.FunApp (BVZEXT (size, ext), [ t1 ], info) -> (size, ext, t1, info)
    | _ -> assert false

  let let_bvconcat = function
    | Term.FunApp (BVCONCAT (size1, size2), [ t1; t2 ], info) ->
        (size1, size2, t1, t2, info)
    | _ -> assert false

  let let_bvleq = function
    | Atom.App (Predicate.Psym (BVLeq (size, signed)), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  let let_bvgeq = function
    | Atom.App (Predicate.Psym (BVGeq (size, signed)), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  let let_bvlt = function
    | Atom.App (Predicate.Psym (BVLt (size, signed)), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  let let_bvgt = function
    | Atom.App (Predicate.Psym (BVGt (size, signed)), [ t1; t2 ], info) ->
        (size, signed, t1, t2, info)
    | _ -> assert false

  (** Observation *)

  let is_bv_fsym = function
    | BVNum _ | BVNot _ | BVAnd _ | BVOr _ | BVXor _ | BVNand _ | BVNor _
    | BVXnor _ | BVNeg _ | BVAdd _ | BVSub _ | BVMul _ | BVDiv _ | BVRem _
    | BVSMod _ | BVSHL _ | BVLSHR _ | BVASHR _ | BVEXTRACT _ | BVSEXT _
    | BVZEXT _ | BVCONCAT _ ->
        true
    | _ -> false

  let is_bv_psym = function
    | BVLeq _ | BVGeq _ | BVLt _ | BVGt _ -> true
    | _ -> false

  let is_sbv t = Term.is_bv_sort @@ Term.sort_of t
  let is_bvnum = function Term.FunApp (BVNum _, [], _) -> true | _ -> false

  let is_bvzero = function
    | Term.FunApp (BVNum (_size, i), _, _) when Z.Compare.(i = Z.zero) -> true
    | _ -> false

  let is_bvunit = function
    | Term.FunApp (BVNum (_size, i), _, _) when Z.Compare.(i = Z.one) -> true
    | _ -> false

  let is_bvnot = function Term.FunApp (BVNot _, _, _) -> true | _ -> false
  let is_bvand = function Term.FunApp (BVAnd _, _, _) -> true | _ -> false
  let is_bvor = function Term.FunApp (BVOr _, _, _) -> true | _ -> false
  let is_bvxor = function Term.FunApp (BVXor _, _, _) -> true | _ -> false
  let is_bvnand = function Term.FunApp (BVNand _, _, _) -> true | _ -> false
  let is_bvnor = function Term.FunApp (BVNor _, _, _) -> true | _ -> false
  let is_bvxnor = function Term.FunApp (BVXnor _, _, _) -> true | _ -> false
  let is_bvneg = function Term.FunApp (BVNeg _, _, _) -> true | _ -> false
  let is_bvadd = function Term.FunApp (BVAdd _, _, _) -> true | _ -> false
  let is_bvsub = function Term.FunApp (BVSub _, _, _) -> true | _ -> false
  let is_bvmul = function Term.FunApp (BVMul _, _, _) -> true | _ -> false
  let is_bvdiv = function Term.FunApp (BVDiv _, _, _) -> true | _ -> false
  let is_bvrem = function Term.FunApp (BVRem _, _, _) -> true | _ -> false
  let is_bvsmod = function Term.FunApp (BVSMod _, _, _) -> true | _ -> false
  let is_bvshl = function Term.FunApp (BVSHL _, _, _) -> true | _ -> false
  let is_bvlshr = function Term.FunApp (BVLSHR _, _, _) -> true | _ -> false
  let is_bvashr = function Term.FunApp (BVASHR _, _, _) -> true | _ -> false

  let is_bvextract = function
    | Term.FunApp (BVEXTRACT _, _, _) -> true
    | _ -> false

  let is_bvsext = function Term.FunApp (BVSEXT _, _, _) -> true | _ -> false
  let is_bvzext = function Term.FunApp (BVZEXT _, _, _) -> true | _ -> false

  let is_bvconcat = function
    | Term.FunApp (BVCONCAT _, _, _) -> true
    | _ -> false

  let is_bvleq = function
    | Atom.App (Predicate.Psym (BVLeq _), _, _) -> true
    | _ -> false

  let is_bvgeq = function
    | Atom.App (Predicate.Psym (BVGeq _), _, _) -> true
    | _ -> false

  let is_bvlt = function
    | Atom.App (Predicate.Psym (BVLt _), _, _) -> true
    | _ -> false

  let is_bvgt = function
    | Atom.App (Predicate.Psym (BVGt _), _, _) -> true
    | _ -> false

  (** Printing *)

  let str_of_size = function None -> "?" | Some bits -> sprintf "%d" bits

  let str_of_signed = function
    | None -> "?"
    | Some signed -> if signed then "s" else "u"

  (** Size manipulation *)

  let eq_size size1 size2 =
    (* Stdlib.(bits_of size1 = bits_of size2) *)
    match (size1, size2) with
    | Some s1, Some s2 -> Stdlib.(s1 = s2)
    | _ -> true (*ToDo*)

  let merge_size size1 size2 =
    match (size1, size2) with
    | Some s1, Some s2 ->
        assert (s1 = s2);
        Some s1
    | _ -> None

  let geq_size size1 size2 =
    (* Stdlib.(bits_of size1 >= bits_of size2) *)
    match (size1, size2) with
    | Some s1, Some s2 -> Stdlib.(s1 >= s2)
    | _ -> true (*ToDo*)

  let ext_size size ext =
    match size with Some s -> Some (s + ext) | None -> None

  let add_size size1 size2 =
    match (size1, size2) with Some s1, Some s2 -> Some (s1 + s2) | _ -> None

  let max_size size1 size2 =
    match (size1, size2) with
    | None, _ -> size2 (* ToDo *)
    | _, None -> size1 (* ToDo *)
    | Some s1, Some s2 -> Some (Stdlib.max s1 s2)

  let max_size_list = function
    | [] -> None
    | size :: sizes -> List.fold ~init:size sizes ~f:max_size
end

and T_fp :
  (Type.T_fpType with type fpterm := Term.t and type fpatom := Atom.t) = struct
  type fun_sym +=
    | FPNum of IeeeFloat.fmt * Z.t
    | FPOp of IeeeFloat.op * IeeeFloat.fmt
    | FPConv of IeeeFloat.conv

  type pred_sym +=
    | FPCmp of IeeeFloat.cmp * IeeeFloat.fmt
    | FPClass of IeeeFloat.cls * IeeeFloat.fmt

  type Sort.t += SFP of IeeeFloat.fmt

  let mk_fpnum ?(info = Dummy) f bits =
    Term.mk_fsym_app (FPNum (f, IeeeFloat.normalize f bits)) [] ~info

  let mk_fp_of_rational ?(info = Dummy) f rm q =
    mk_fpnum ~info f (IeeeFloat.round f rm q)

  let mk_fpop ?(info = Dummy) op f ts = Term.mk_fsym_app (FPOp (op, f)) ts ~info
  let mk_fpconv ?(info = Dummy) c t = Term.mk_fsym_app (FPConv c) [ t ] ~info

  let mk_fpcmp ?(info = Dummy) c f t1 t2 =
    Atom.mk_psym_app (FPCmp (c, f)) [ t1; t2 ] ~info

  let mk_fpclass ?(info = Dummy) c f t = Atom.mk_psym_app (FPClass (c, f)) [ t ] ~info

  let let_fpnum = function
    | Term.FunApp (FPNum (f, bits), [], _) -> (f, bits)
    | _ -> assert false

  let is_fpnum = function Term.FunApp (FPNum _, [], _) -> true | _ -> false

  let is_fp_fsym = function
    | FPNum _ | FPOp _ | FPConv _ -> true
    | _ -> false

  let is_fp_psym = function FPCmp _ | FPClass _ -> true | _ -> false

  let is_rounded_fsym = function
    | FPOp
        ( ( IeeeFloat.Add _ | IeeeFloat.Sub _ | IeeeFloat.Mul _ | IeeeFloat.Div _
          | IeeeFloat.Fma _ | IeeeFloat.Sqrt _ ),
          _ ) ->
        true
    | _ -> false

  let sorts_of_fsym = function
    | FPNum (f, _) -> Some ([], SFP f)
    | FPOp (op, f) ->
        Some (List.init (IeeeFloat.arity_of_op op) ~f:(fun _ -> SFP f), SFP f)
    | FPConv c ->
        let sort = function
          | `FP f -> SFP f
          | `Real -> T_real.SReal
          | `BV w -> T_bv.SBV (Some w)
        in
        let a, r = IeeeFloat.conv_sides c in
        Some ([ sort a ], sort r)
    | _ -> None

  let sorts_of_psym = function
    | FPCmp (_, f) -> Some [ SFP f; SFP f ]
    | FPClass (_, f) -> Some [ SFP f ]
    | _ -> None

  let underspecified_fsym = function
    | FPOp (op, _) -> IeeeFloat.op_underspecified op
    | FPConv c -> IeeeFloat.conv_underspecified c
    | _ -> false

  let str_of_fsym = function
    | FPNum (f, bits) -> IeeeFloat.str_of_literal f bits
    | FPOp (op, f) -> IeeeFloat.str_of_op_sym op f
    | FPConv c -> IeeeFloat.str_of_conv_sym c
    | _ -> failwith "[T_fp.str_of_fsym] not a floating-point symbol"

  let str_of_psym = function
    | FPCmp (c, f) -> IeeeFloat.str_of_cmp_sym c f
    | FPClass (c, f) -> IeeeFloat.str_of_cls_sym c f
    | _ -> failwith "[T_fp.str_of_psym] not a floating-point symbol"
end

and T_irb :
  (Type.T_irbType
    with type iterm := Term.t
     and type iatom := Atom.t
     and type rterm := Term.t
     and type ratom := Atom.t
     and type bvterm := Term.t
     and type bvatom := Atom.t
     and type term := Term.t
     and type atom := Atom.t
     and type formula := Formula.t) = struct
  include T_int
  include T_real
  include T_bv

  let mk_neg_of_sort ?(info = Dummy) sort t =
    match sort with
    | T_int.SInt -> Some (T_int.mk_neg t ~info)
    | T_real.SReal -> Some (T_real.mk_rneg t ~info)
    | T_bv.SBV size -> Some (T_bv.mk_bvneg ~size t ~info)
    | _ -> None

  type fun_sym +=
    | IntToReal
    | RealToInt
    | IntToBV of size
    | BVToInt of size * signed

  type pred_sym += IsInt

  (** Construction *)

  let mk_int_to_real ?(info = Dummy) t = Term.mk_fsym_app IntToReal [ t ] ~info
  let mk_real_to_int ?(info = Dummy) t = Term.mk_fsym_app RealToInt [ t ] ~info

  let mk_int_to_bv ?(info = Dummy) ~size t =
    Term.mk_fsym_app (IntToBV size) [ t ] ~info

  let mk_bv_to_int ?(info = Dummy) ~size ~signed t =
    Term.mk_fsym_app (BVToInt (size, signed)) [ t ] ~info

  let mk_is_int ?(info = Dummy) t = Atom.mk_psym_app IsInt [ t ] ~info

  let to_int_if_rb t =
    match Term.sort_of t with
    | T_real.SReal -> mk_real_to_int t
    | T_bv.SBV size -> mk_bv_to_int ~size ~signed:(Some true (*ToDo*)) t
    | _ -> t

  let to_real_if_int t = if T_real.is_sreal t then t else mk_int_to_real t

  (** Destruction *)

  let let_int_to_real = function
    | Term.FunApp (IntToReal, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_real_to_int = function
    | Term.FunApp (RealToInt, [ t ], info) -> (t, info)
    | _ -> assert false

  let let_int_to_bv = function
    | Term.FunApp (IntToBV size, [ t ], info) -> (size, t, info)
    | _ -> assert false

  let let_bv_to_int = function
    | Term.FunApp (BVToInt (size, signed), [ t ], info) ->
        (size, signed, t, info)
    | _ -> assert false

  let let_is_int = function
    | Atom.App (Predicate.Psym IsInt, [ t ], info) -> (t, info)
    | _ -> assert false

  (** Observation *)

  let is_sint_sreal t =
    let s = Term.sort_of t in
    Term.is_int_sort s || Term.is_real_sort s

  let is_sirb t = Term.is_irb_sort @@ Term.sort_of t

  let is_int_to_real = function
    | Term.FunApp (IntToReal, _, _) -> true
    | _ -> false

  let is_real_to_int = function
    | Term.FunApp (RealToInt, _, _) -> true
    | _ -> false

  let is_int_to_bv = function
    | Term.FunApp (IntToBV _, _, _) -> true
    | _ -> false

  let is_bv_to_int = function
    | Term.FunApp (BVToInt _, _, _) -> true
    | _ -> false

  let psym_of_atom = function
    | Atom.App (Predicate.Psym sym, _, _) -> sym
    | _ -> assert false

  let is_is_int atom = Stdlib.(IsInt = psym_of_atom atom)

  let origin_of sorts =
    List.map sorts ~f:(function
      | T_bool.SBool -> T_bool.mk_false ()
      | T_int.SInt -> T_int.zero ()
      | T_real.SReal -> T_real.rzero ()
      | T_bv.SBV size -> T_bv.bvzero ~size ()
      | _ -> failwith "not supported")

  let zero_of = function
    | T_int.SInt -> T_int.zero ()
    | T_real.SReal -> T_real.rzero ()
    | T_bv.SBV size -> T_bv.bvzero ~size ()
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let one_of = function
    | T_int.SInt -> T_int.one ()
    | T_real.SReal -> T_real.rone ()
    | T_bv.SBV size -> T_bv.bvone ~size ()
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let add_of = function
    | T_int.SInt -> T_int.mk_add
    | T_real.SReal -> T_real.mk_radd
    | T_bv.SBV size -> T_bv.mk_bvadd ~size
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let sub_of = function
    | T_int.SInt -> T_int.mk_sub
    | T_real.SReal -> T_real.mk_rsub
    | T_bv.SBV size -> T_bv.mk_bvsub ~size
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let mul_of = function
    | T_int.SInt -> T_int.mk_mul
    | T_real.SReal -> T_real.mk_rmul
    | T_bv.SBV size -> T_bv.mk_bvmul ~size
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let sum = function
    | T_int.SInt -> T_int.mk_sum
    | T_real.SReal -> T_real.mk_rsum
    | T_bv.SBV size -> T_bv.mk_bvsum ~size
    | sort -> failwith ("not supported: " ^ Term.str_of_sort sort)

  let cast = function
    | T_int.SInt, T_int.SInt | T_real.SReal, T_real.SReal -> Fn.id
    | T_bv.SBV size1, T_bv.SBV size2 ->
        fun t ->
          if true then
            let bits1 = T_bv.bits_of size1 in
            let bits2 = T_bv.bits_of size2 in
            if bits1 = bits2 then t
            else if bits2 > bits1 then
              T_bv.mk_bvsext ~size:size1 (bits2 - bits1) t
            else T_bv.mk_bvextract ~size:size1 (bits2 - 1) 0 t
          else if T_bv.eq_size size1 size2 then t
          else if T_bv.geq_size size2 size1 then
            T_bv.mk_bvsext ~size:size1
              (T_bv.bits_of size2 - T_bv.bits_of size1)
              t
          else T_bv.mk_bvextract ~size:size1 (T_bv.bits_of size2 - 1) 0 t
    | T_int.SInt, T_real.SReal -> fun t -> mk_int_to_real t
    | T_int.SInt, T_bv.SBV size -> fun t -> mk_int_to_bv ~size t
    | T_real.SReal, T_int.SInt -> fun t -> mk_real_to_int t
    | T_real.SReal, T_bv.SBV size ->
        fun t -> mk_int_to_bv ~size @@ mk_real_to_int t
    | T_bv.SBV size, T_int.SInt ->
        fun t -> mk_bv_to_int ~size ~signed:(Some true (*ToDo*)) t
    | T_bv.SBV size, T_real.SReal ->
        fun t ->
          mk_int_to_real @@ mk_bv_to_int ~size ~signed:(Some true (*ToDo*)) t
    | sort1, sort2 ->
        failwith
        @@ sprintf "[cast] not supported: %s, %s" (Term.str_of_sort sort1)
             (Term.str_of_sort sort2)
  (* Auxliary functions for templates *)

  (* [affine_exp_of sort r ts] is [r.(0) + r.(1) * t1 + ... + r.(n) * tn] in
     [sort].  On a bit-vector sort a coefficient is read by its sign alone:
     the term [ti] is added when [r.(i)] is positive, subtracted when it is
     negative and left out at zero.

     [single_term] (bit-vectors only; ignored otherwise): the caller asserts,
     beside every use of the result, that at most one of [r.(1)], ..., [r.(n)]
     is nonzero (an L1 bound of at most 1 on the coefficients).  The terms are
     then chosen by one chain [if r.(1) > 0 then t1 else if r.(1) < 0 then -t1
     else if r.(2) > 0 ...  else 0] and added to [r.(0)] once.  Under that
     bound the two forms are equal for every assignment, so a question that
     holds the bound has the same answer and the same models either way; the
     chain is the cheaper one to ask, since a bit-blasting solver builds one
     adder per atom and example instead of one per coefficient (Z3 5.1.0, on
     sixteen synthesis questions with one-variable atoms of 32-bit words: two
     to three times faster, the same answers).  Without the bound the forms
     differ (the chain keeps only the first nonzero coefficient's term), so a
     caller that cannot guarantee the bound is asserted must not ask for it. *)
  let affine_exp_of ?(single_term = false) sort r ts =
    sum sort (cast (Term.sort_of r.(0), sort) r.(0))
    @@
    match sort with
    | T_bv.SBV size when single_term ->
        [
          List.fold_right (List.mapi ts ~f:Tuple2.create)
            ~init:(T_bv.bvzero ~size ())
            ~f:(fun (i, (t, s)) rest ->
              let t = cast (s, sort) t in
              T_bool.ifte
                (Formula.gt r.(i + 1) (T_int.zero ()))
                t
                (T_bool.ifte
                   (Formula.lt r.(i + 1) (T_int.zero ()))
                   (T_bv.mk_bvneg ~size t) rest));
        ]
    | T_bv.SBV size ->
        if false then (* this causes a significant performance degradation *)
          let init = T_bv.bvzero ~size () in
          [
            (match ts with
            | [] -> init
            | _ :: _ ->
                List.fold_right (List.mapi ts ~f:Tuple2.create) ~init
                  ~f:(fun (i, (t, s)) t' ->
                    let t = cast (s, sort) t in
                    T_bool.ifte
                      (Formula.gt r.(i + 1) (T_int.zero ()))
                      t
                      (T_bool.ifte
                         (Formula.lt r.(i + 1) (T_int.zero ()))
                         (T_bv.mk_bvneg ~size t) t')));
          ]
        else
          List.mapi ts ~f:(fun i (t, s) ->
              let t = cast (s, sort) t in
              T_bool.ifte
                (Formula.gt r.(i + 1) (T_int.zero ()))
                t
                (T_bool.ifte
                   (Formula.lt r.(i + 1) (T_int.zero ()))
                   (T_bv.mk_bvneg ~size t) (T_bv.bvzero ~size ())))
    | (T_int.SInt | T_real.SReal)
      when bv_unsigned_linear_templates_enabled ()
      ->
        List.mapi ts ~f:(fun i (t, s) ->
            match s with
            | T_bv.SBV size ->
                let v = mk_bv_to_int ~size ~signed:(Some false) t in
                let v =
                  match sort with T_real.SReal -> mk_int_to_real v | _ -> v
                in
                mul_of sort (cast (Term.sort_of r.(i + 1), sort) r.(i + 1)) v
            | _ ->
                cast (s, sort)
                  (mul_of s (cast (Term.sort_of r.(i + 1), s) r.(i + 1)) t))
    | _ ->
        List.mapi ts ~f:(fun i (t, s) ->
            cast (s, sort)
              (mul_of s (cast (Term.sort_of r.(i + 1), s) r.(i + 1)) t))

  let eq_of ?(real_coeff = false) ?single_term sort ts =
    let r =
      (* A real coefficient is a prefixed name, which is not fresh against the
         variables of [ts]; an input variable spelled like one would be
         identified with the coefficient, a different template. *)
      let taken =
        lazy
          (Set.Poly.union_list
             (List.map ts ~f:(fun (t, _) -> Term.tvs_of t)))
      in
      Array.init
        (List.length ts + 1)
        ~f:(fun i ->
          Term.mk_var
            (if real_coeff then (*ToDo*)
               Ident.mk_fresh_tvar_avoiding ~prefix:"param"
                 ~taken:(fun v -> Set.mem (Lazy.force taken) v)
                 ()
             else Ident.mk_fresh_parameter ())
            (if real_coeff then T_real.SReal
             else if i = 0 && Term.is_bv_sort sort then sort
             else T_int.SInt))
    in
    ( Set.Poly.empty,
      [ (Array.to_list @@ Array.slice r 1 (Array.length r), r.(0)) ],
      Formula.mk_atom
      @@ T_bool.mk_eq (affine_exp_of ?single_term sort r ts) (zero_of sort)
    )

  let geq_of ?(signed = true) = function
    | T_int.SInt -> T_int.mk_geq
    | T_real.SReal -> T_real.mk_rgeq
    | T_bv.SBV size -> T_bv.mk_bvgeq ~size ~signed:(Some signed)
    | sort -> failwith ("[geq_of] not supported: " ^ Term.str_of_sort sort)

  let gt_of ?(signed = true) num_sort ?(info = Dummy) t1 t2 =
    match num_sort with
    | T_bv.SBV size ->
        Formula.and_of
          [
            Formula.neq t2 @@ T_bv.bvmax ~size ~signed:(Some signed) ();
            Formula.mk_atom
            @@ geq_of ~signed num_sort ~info t1
                 (add_of num_sort t2 (one_of num_sort));
          ]
    | _ ->
        Formula.mk_atom
        @@ geq_of ~signed num_sort ~info t1
             (add_of num_sort t2 (one_of num_sort))

  let ineq_of ?(real_coeff = false) ?single_term sort ts =
    let r =
      (* A real coefficient is a prefixed name, which is not fresh against the
         variables of [ts]; an input variable spelled like one would be
         identified with the coefficient, a different template. *)
      let taken =
        lazy
          (Set.Poly.union_list
             (List.map ts ~f:(fun (t, _) -> Term.tvs_of t)))
      in
      Array.init
        (List.length ts + 1)
        ~f:(fun i ->
          Term.mk_var
            (if real_coeff then (*ToDo*)
               Ident.mk_fresh_tvar_avoiding ~prefix:"param"
                 ~taken:(fun v -> Set.mem (Lazy.force taken) v)
                 ()
             else Ident.mk_fresh_parameter ())
            (if real_coeff then T_real.SReal
             else if i = 0 && Term.is_bv_sort sort then sort
             else T_int.SInt))
    in
    let coeffs_const_list =
      [ (Array.to_list @@ Array.slice r 1 (Array.length r), r.(0)) ]
    in
    let term' = affine_exp_of ?single_term sort r ts in
    match sort with
    | T_bv.SBV _ ->
        let sa =
          Formula.mk_atom @@ geq_of ~signed:true sort term' (zero_of sort)
        in
        if true then (Set.Poly.empty, coeffs_const_list, sa)
        else
          let ua =
            Formula.mk_atom @@ geq_of ~signed:false sort term' (zero_of sort)
          in
          let templ_param = Ident.mk_fresh_parameter () in
          let coeff = Term.mk_var templ_param T_int.SInt in
          ( Set.Poly.singleton (templ_param, T_int.SInt),
            coeffs_const_list,
            Formula.or_of
              [
                Formula.and_of [ Formula.gt coeff (T_int.zero ()); sa ];
                Formula.and_of [ Formula.lt coeff (T_int.zero ()); ua ];
              ] )
    | _ ->
        ( Set.Poly.empty,
          coeffs_const_list,
          Formula.mk_atom @@ geq_of sort term' (zero_of sort) )

  let bool_terms_of =
    List.filter ~f:(function _, T_bool.SBool -> true | _, _ -> false)

  let num_terms_of =
    List.filter ~f:(function
      | _, T_int.SInt | _, T_real.SReal | _, T_bv.SBV _ -> true
      | _, _ -> false)

  let num_sort_of terms =
    let sorts = Set.Poly.of_list @@ List.map ~f:snd terms in
    if Set.mem sorts T_real.SReal then T_real.SReal
    else if Set.mem sorts T_int.SInt then T_int.SInt
    else
      (* bit-vectors only: the bit-vector sort whatever
         [bv_unsigned_linear_templates] says; that switch reads words by their
         unsigned value only in a template that is integer-sorted anyway *)
      let () =
        if
          bv_unsigned_linear_templates_enabled ()
          && Set.exists sorts ~f:Term.is_bv_sort
        then
          Common.PhaseTime.event_here ~in_copy:false
            "bv-only-template-keeps-bv-sort"
      in
      match
        Set.to_list
        @@ Set.Poly.filter_map sorts ~f:(function
          | T_bv.SBV size -> Some size
          | _ -> None)
      with
      | [] -> T_int.SInt (* failwith "no int/real/bv term" *)
      | sizes -> T_bv.SBV (T_bv.max_size_list sizes)

  let br_bools_of f ts =
    let bool_ts = bool_terms_of ts in
    let num_ts = num_terms_of ts in
    let rec aux = function
      | [] -> f num_ts
      | (t, _) :: ts ->
          let templ_params1, params1, tmpl1 = aux ts in
          let templ_params2, params2, tmpl2 = aux ts in
          ( Set.union templ_params1 templ_params2,
            params1 @ params2,
            Formula.or_of
              [
                Formula.and_of [ Formula.of_bool_term t; tmpl1 ];
                Formula.and_of
                  [ Formula.mk_neg @@ Formula.of_bool_term t; tmpl2 ];
              ] )
    in
    aux bool_ts
end

and T_num : (Type.T_numType with type term := Term.t and type atom := Atom.t) =
struct
  type fun_sym +=
    | Value of string * Ident.svar
    | NNeg of Ident.svar
    | NAdd of Ident.svar
    | NSub of Ident.svar
    | NMul of Ident.svar
    | NDiv of Ident.svar * Value.modulo
    | NRem of Ident.svar * Value.modulo
    | NPower of Ident.svar

  type pred_sym +=
    | NLeq of Ident.svar
    | NGeq of Ident.svar
    | NLt of Ident.svar
    | NGt of Ident.svar

  exception NotValue

  (** Construction *)

  let mk_value ?(info = Dummy) num_str =
    if
      String.is_prefix num_str ~prefix:"e"
      || String.is_prefix num_str ~prefix:"E"
      || String.is_prefix num_str ~prefix:"_"
    then raise NotValue
    else
      try
        let n = Z.of_string num_str in
        Term.mk_fsym_app
          (Value (Z.to_string n, Ident.mk_fresh_svar ()))
          [] ~info
      with exn_ when not (Common.Timer.is_async exn_) -> (
        try
          let r = Q.of_string num_str in
          Term.mk_fsym_app
            (Value (Q.to_string r, Ident.mk_fresh_svar ()))
            [] ~info
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try
            let f = Q.of_float @@ float_of_string num_str in
            Term.mk_fsym_app
              (Value (Q.to_string f, Ident.mk_fresh_svar ()))
              [] ~info
          with exn_ when not (Common.Timer.is_async exn_) -> raise NotValue))

  let mk_neg_value ?(info = Dummy) num_str =
    if
      String.is_prefix num_str ~prefix:"e"
      || String.is_prefix num_str ~prefix:"E"
      || String.is_prefix num_str ~prefix:"_"
    then raise NotValue
    else
      let z =
        try
          let n = Z.of_string num_str in
          Z.to_string (Z.neg n)
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try
            let r = Q.of_string num_str in
            Q.to_string (Q.neg r)
          with exn_ when not (Common.Timer.is_async exn_) -> (
            try
              let r = Q.of_float @@ float_of_string num_str in
              Q.to_string (Q.neg r)
            with exn_ when not (Common.Timer.is_async exn_) -> raise NotValue))
      in
      Term.mk_fsym_app (Value (z, Ident.mk_fresh_svar ())) [] ~info

  let mk_nneg ?(info = Dummy) t1 =
    Term.mk_fsym_app (NNeg (Ident.mk_fresh_svar ())) [ t1 ] ~info

  let mk_nadd ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app (NAdd (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_nsub ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app (NSub (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_nmul ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app (NMul (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_ndiv ?(info = Dummy) m t1 t2 =
    Term.mk_fsym_app (NDiv (Ident.mk_fresh_svar (), m)) [ t1; t2 ] ~info

  let mk_nrem ?(info = Dummy) m t1 t2 =
    Term.mk_fsym_app (NRem (Ident.mk_fresh_svar (), m)) [ t1; t2 ] ~info

  let mk_npower ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app (NPower (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_ngeq ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app (NGeq (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_nleq ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app (NLeq (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_ngt ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app (NGt (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  let mk_nlt ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app (NLt (Ident.mk_fresh_svar ())) [ t1; t2 ] ~info

  (** Destruction *)

  let let_value = function
    | Term.FunApp (Value (n, _), [], info) -> (n, info)
    | _ -> assert false

  let let_nneg = function
    | Term.FunApp (NNeg _, [ t1 ], info) -> (t1, info)
    | _ -> assert false

  let let_nadd = function
    | Term.FunApp (NAdd _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_nsub = function
    | Term.FunApp (NSub _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_nmul = function
    | Term.FunApp (NMul _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_ndiv = function
    | Term.FunApp (NDiv _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_nrem = function
    | Term.FunApp (NRem _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_npower = function
    | Term.FunApp (NPower _, [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_ngeq = function
    | Atom.App (Predicate.Psym (NGeq _), [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_nleq = function
    | Atom.App (Predicate.Psym (NLeq _), [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_ngt = function
    | Atom.App (Predicate.Psym (NGt _), [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  let let_nlt = function
    | Atom.App (Predicate.Psym (NLt _), [ t1; t2 ], info) -> (t1, t2, info)
    | _ -> assert false

  (** Observation *)

  let is_nneg = function Term.FunApp (NNeg _, _, _) -> true | _ -> false
  let is_nadd = function Term.FunApp (NAdd _, _, _) -> true | _ -> false
  let is_nsub = function Term.FunApp (NSub _, _, _) -> true | _ -> false
  let is_nmul = function Term.FunApp (NMul _, _, _) -> true | _ -> false
  let is_ndiv = function Term.FunApp (NDiv _, _, _) -> true | _ -> false
  let is_nrem = function Term.FunApp (NRem _, _, _) -> true | _ -> false
  let is_npower = function Term.FunApp (NPower _, _, _) -> true | _ -> false

  let is_ngeq = function
    | Atom.App (Predicate.Psym (NGeq _), _, _) -> true
    | _ -> false

  let is_nleq = function
    | Atom.App (Predicate.Psym (NLeq _), _, _) -> true
    | _ -> false

  let is_ngt = function
    | Atom.App (Predicate.Psym (NGt _), _, _) -> true
    | _ -> false

  let is_nlt = function
    | Atom.App (Predicate.Psym (NLt _), _, _) -> true
    | _ -> false

  let is_value = function Term.FunApp (Value _, _, _) -> true | _ -> false

  (** Function Symbols *)

  (* A numeral written as a rational ([1.0]) at an integer or bit-vector sort
     is read as its integer part with [Q.to_bigint], which truncates toward
     zero as [Q.to_int] did, at any size: a decimal numeral beyond a native int
     is a value, not [NotValue]. *)
  let fsym_of_num_fsym fsym = function
    | Sort.SVar _ -> fsym
    | T_int.SInt -> (
        match fsym with
        | Value (value, _) -> (
            try T_int.Int (Z.of_string value)
            with exn_ when not (Common.Timer.is_async exn_) -> (
              try T_int.Int (Q.to_bigint @@ Q.of_string value)
              with exn_ when not (Common.Timer.is_async exn_) -> (
                try
                  T_int.Int
                    (Q.to_bigint @@ Q.of_float @@ float_of_string value)
                with exn_ when not (Common.Timer.is_async exn_) -> raise NotValue)))
        | NNeg _ -> T_int.Neg
        | NAdd _ -> T_int.Add
        | NSub _ -> T_int.Sub
        | NMul _ -> T_int.Mul
        | NDiv (_, m) -> T_int.Div m
        | NRem (_, m) -> T_int.Rem m
        | NPower _ -> T_int.Power
        | _ -> fsym)
    | T_real.SReal -> (
        match fsym with
        | Value (value, _) -> (
            try T_real.Real (Q.of_string value)
            with exn_ when not (Common.Timer.is_async exn_) -> (
              try T_real.Real (Q.of_float @@ float_of_string value)
              with exn_ when not (Common.Timer.is_async exn_) -> raise NotValue))
        | NNeg _ -> T_real.RNeg
        | NAdd _ -> T_real.RAdd
        | NSub _ -> T_real.RSub
        | NMul _ -> T_real.RMul
        | NDiv _ -> T_real.RDiv
        | NRem _ -> failwith "not supported @ 3"
        | NPower _ -> T_real.RPower
        | _ -> fsym)
    | T_bv.SBV size -> (
        match fsym with
        | Value (value, _) ->
            let z =
              try Z.of_string value
              with exn_ when not (Common.Timer.is_async exn_) -> (
                try Q.to_bigint @@ Q.of_string value
                with exn_ when not (Common.Timer.is_async exn_) -> (
                  try
                    Q.to_bigint @@ Q.of_float @@ float_of_string value
                  with exn_ when not (Common.Timer.is_async exn_) -> raise NotValue))
            in
            let bits = T_bv.bits_of size in
            if required_bits z <= bits then T_bv.BVNum (size, int2bv bits z)
            else
              failwith
              @@ sprintf "%s is not representable in %d bits" value bits
        | NNeg _ -> T_bv.BVNeg size
        | NAdd _ -> T_bv.BVAdd size
        | NSub _ -> T_bv.BVSub size
        | NMul _ -> T_bv.BVMul size
        | NDiv _ -> T_bv.BVDiv (size, Some true (*ToDo*))
        | NRem _ -> T_bv.BVRem (*ToDo*) (size, Some true (*ToDo*))
        | NPower _ -> failwith "not supported @ 5"
        | _ -> fsym)
    | sort -> failwith @@ sprintf "sort %s is not num" (Term.str_of_sort sort)

  let psym_of_num_psym psym = function
    | Sort.SVar _ -> psym
    | T_int.SInt -> (
        match psym with
        | NGeq _ -> T_int.Geq
        | NLeq _ -> T_int.Leq
        | NGt _ -> T_int.Gt
        | NLt _ -> T_int.Lt
        | _ -> psym)
    | T_real.SReal -> (
        match psym with
        | NGeq _ -> T_real.RGeq
        | NLeq _ -> T_real.RLeq
        | NGt _ -> T_real.RGt
        | NLt _ -> T_real.RLt
        | _ -> psym)
    | T_bv.SBV size -> (
        match psym with
        | NGeq _ -> T_bv.BVGeq (size, Some true (*ToDo*))
        | NLeq _ -> T_bv.BVLeq (size, Some true (*ToDo*))
        | NGt _ -> T_bv.BVGt (size, Some true (*ToDo*))
        | NLt _ -> T_bv.BVLt (size, Some true (*ToDo*))
        | _ -> psym)
    | sort -> failwith @@ sprintf "sort %s is not num" (Term.str_of_sort sort)
end

and T_ref : (Type.T_refType with type term := Term.t) = struct
  type Sort.t += SRef of Sort.t
  type fun_sym += Ref of Sort.t | Deref of Sort.t | Update of Sort.t

  (** Construction *)

  let mk_ref sort t = Term.mk_fsym_app (Ref sort) [ t ]
  let mk_deref sort t = Term.mk_fsym_app (Deref sort) [ t ]
  let mk_update sort t1 t2 = Term.mk_fsym_app (Update sort) [ t1; t2 ]

  (** Observation *)

  let is_ref_sort = function SRef _ -> true | _ -> false

  let eval_select = function
    | Term.FunApp (Ref _, [ e1 ], _) -> Some e1
    | _ -> None
end

and T_array :
  (Type.T_arrayType with type term := Term.t and type atom := Atom.t) = struct
  (* [ALambda ((x, si), se)] applied to a single argument [t] is the array value
     [fun (x : si) -> (t : se)], of sort [SArray (si, se)].  This is Z3's
     [lambda], which builds an array rather than a function (SMT-LIB itself has
     no [lambda], and cvc5's higher-order [lambda] denotes a function value
     instead); [AConst] is its constant special case.

     The binder is carried by the symbol while the body stays an ordinary
     argument, so traversals that do not know about [ALambda] still descend into
     the body and merely over-approximate its free variables.  The sites that
     bind, collect or substitute variables do account for it -- but callers must
     still keep binders globally fresh (both [Smtlib2.of_term] and
     [Z3interface.term_of] do), since the traversals that only over-approximate
     would otherwise let a substitution capture one. *)
  type fun_sym +=
    | AConst of Sort.t * Sort.t
    | AStore of Sort.t * Sort.t
    | ASelect of Sort.t * Sort.t
    | ALambda of sort_bind * Sort.t

  type Sort.t += SArray of Sort.t * Sort.t

  let is_sarray = function SArray _ -> true | _ -> false
  let mk_array_sort s1 s2 = SArray (s1, s2)

  let rec of_arrow = function
    | Sort.SArrow (s, c) when Sort.is_pure_triple c ->
        mk_array_sort (of_arrow s) (of_arrow c.val_type)
    | s -> s

  let index_sort_of = function
    | SArray (si, _) -> si
    | _ -> failwith "not array sort"

  let elem_sort_of = function
    | SArray (_, se) -> se
    | _ -> failwith "not array sort"

  (** Construction *)

  let mk_const_array s1 s2 v = Term.mk_fsym_app (AConst (s1, s2)) [ v ]
  let mk_store s1 s2 a i e = Term.mk_fsym_app (AStore (s1, s2)) [ a; i; e ]
  let mk_select s1 s2 a i = Term.mk_fsym_app (ASelect (s1, s2)) [ a; i ]
  let mk_lambda bind se t = Term.mk_fsym_app (ALambda (bind, se)) [ t ]

  (* PORTED, UNCALLED, with its two readers below. The interface the branch's
     array work was written against, over today's representation: there the
     bound variable was an argument of the application, here it lives in the
     symbol. *)
  let mk_lambda_array si se arg body =
    mk_lambda (Ident.Tvar arg, si) se body

  let let_lambda_array = function
    | Term.FunApp (ALambda ((x, si), se), [ body ], info) ->
        (si, se, Term.mk_var x si, body, info)
    | _ -> assert false

  (* PORTED, UNCALLED: is this term the array a function denotes? *)
  let is_lambda_array = function
    | Term.FunApp (ALambda _, _, _) -> true
    | _ -> false

  let mk_select_app arr args =
    List.fold_left args ~init:arr ~f:(fun arr arg ->
        match Term.sort_of arr with
        | SArray (s1, s2) -> mk_select s1 s2 arr arg
        | s -> failwith @@ "[mk_select_app] not an array: " ^ Term.str_of_sort s)

  let of_fvar_app = function
    | Term.FunApp (FVar (tvar, sargs, sret), ts, _) ->
        let arr_sort = of_arrow @@ Sort.mk_fun (sargs @ [ sret ]) in
        mk_select_app (Term.mk_var tvar arr_sort) ts
    | t -> t

  (** Destruction *)

  let let_store = function
    | Term.FunApp (AStore (s1, s2), [ a; i; e ], info) -> (s1, s2, a, i, e, info)
    | _ -> assert false

  let let_select = function
    | Term.FunApp (ASelect (s1, s2), [ a; i ], info) -> (s1, s2, a, i, info)
    | _ -> assert false

  let let_lambda = function
    | Term.FunApp (ALambda (bind, se), [ t ], info) -> (bind, se, t, info)
    | _ -> assert false

  (** Observation *)

  let is_store = function Term.FunApp (AStore _, _, _) -> true | _ -> false
  let is_select = function Term.FunApp (ASelect _, _, _) -> true | _ -> false
  let is_lambda = function Term.FunApp (ALambda _, _, _) -> true | _ -> false

  (* [same_index i i1] is [Stdlib.(i = i1)] on two terms: the structural
     comparison, which short-circuits at physically shared subterms where
     [Stdlib.( = )] walks them (it may not, because of NaN; a term holds no
     OCaml float, so the two agree).  Why: the index terms of a store chain
     built from a program's address arithmetic share their operands on many
     paths, and comparing them as trees took a whole 900 s SV-COMP run
     (uthash_SAX_test3-2, unreach-call) in the simplifier's select-over-store
     evaluation. *)
  let same_index (i : Term.t) (i1 : Term.t) =
    phys_equal i i1 || Stdlib.compare i i1 = 0

  let rec eval_select arr i =
    match arr with
    | Term.FunApp (ALambda ((x, si), _), [ body ], _) ->
        (* Scalar beta reduction must not rename independent callable heads.
           Avoid legacy substitution's binder-refresh paths too: refreshing a
           scalar binder can otherwise rename a same-spelled function head. *)
        (try
           let wrapped = Formula.eq body body in
           let bound =
             Formula.quantified_sort_env_of wrapped
             |> Set.Poly.map ~f:fst
           in
           let independent_function =
             Set.exists (Term.funsyms_of body) ~f:(function
               | FVar (name, _, _) -> Ident.tvar_equal name x
               | _ -> false)
           in
           if Stdlib.(Term.sort_of i = si)
              && not independent_function
              && Formula.renames_by_names_only wrapped
              && Set.are_disjoint (Term.fvs_of i) bound
           then Some (Term.subst (Map.Poly.singleton x i) body)
           else None
         with exn when not (Common.Timer.is_async exn) -> None)
    | Term.FunApp (AConst _, [ e1 ], _) ->
        if false then
          print_endline
          @@ sprintf "eval select : %s [%s]->%s" (Term.str_of arr)
               (Term.str_of i) (Term.str_of e1);
        Some e1
    | Term.FunApp (AStore _, [ arr1; i1; e1 ], _) -> (
        if same_index i i1 then (
          if false then
            print_endline
            @@ sprintf "eval select : %s [%s]->%s" (Term.str_of arr)
                 (Term.str_of i) (Term.str_of e1);
          Some e1)
        else
          match (i, i1) with
          | ( Term.FunApp (T_dt.DTCons (name1, _, _), _, _),
              Term.FunApp (T_dt.DTCons (name2, _, _), _, _) )
            when String.(name1 <> name2) ->
              eval_select arr1 i
          | _ -> (
              try
                if Stdlib.(Term.value_of i <> Term.value_of i1) then
                  eval_select arr1 i
                else None
              with exn_ when not (Common.Timer.is_async exn_) -> None))
    (* | Term.FunApp (T_bool.Formula (Formula.Atom (atm, _)), _, _) when is_select_bool atm->
        let arr', i', _ = let_select_bool atm in
        aux @@ mk_select arr' i'
        | Term.FunApp (T_bool.Formula (Formula.Atom (atm, _)), _, _) when is_select_bool_neg atm->
        let arr', i', _ = let_select_bool_neg atm in
        aux @@ mk_select arr' i' *)
    | _ -> None

  let rec non_stored arr i =
    match arr with
    | Term.FunApp (AConst _, [ _ ], _) -> true
    | Term.FunApp (AStore _, [ arr1; i1; _ ], _) -> (
        if same_index i i1 then false
        else
          match (i, i1) with
          | ( Term.FunApp (T_dt.DTCons (name1, _, _), _, _),
              Term.FunApp (T_dt.DTCons (name2, _, _), _, _) )
            when String.(name1 <> name2) ->
              non_stored arr1 i
          | _ -> (
              try
                Stdlib.(Term.value_of i <> Term.value_of i1)
                && non_stored arr1 i
              with exn_ when not (Common.Timer.is_async exn_) -> false))
    | _ -> false
end

and T_seq : (Type.T_seqType with type term := Term.t and type atom := Atom.t) =
struct
  (* SMT-LIB's parametric sequences, which Z3's sequence solver decides.  Not
     [T_trace]: that is a word algebra over abstract symbols with no element
     sort and no indexing, and it reaches Z3 as an uninterpreted sort. *)
  type Sort.t += SSeq of Sort.t

  type fun_sym +=
    | SqEmpty of Sort.t
    | SqUnit of Sort.t
    | SqConcat of Sort.t
    | SqLen of Sort.t
    | SqNth of Sort.t
    | SqExtract of Sort.t
    | (* [SqStore] is NOT an SMT-LIB symbol: SMT-LIB sequences have no write, and
       a front end that models one writes the three-piece concatenation
       [store_expansion_of] builds.  It is a symbol here so that the write stays
       ONE node in a clause -- a qualifier can say "unchanged outside i" about
       [seq.store] and essentially cannot about a nest of [seq.++] and
       [seq.extract], and a read-over-write rewrite has something to match.  It
       is expanded at the solver boundary. *)
        SqStore of
        Sort.t

  (** Sorts *)

  let is_sseq = function SSeq _ -> true | _ -> false
  let mk_seq_sort se = SSeq se

  let elem_sort_of = function
    | SSeq se -> se
    | _ -> failwith "not a sequence sort"

  (** Construction *)

  let mk_empty se = Term.mk_fsym_app (SqEmpty se) []
  let mk_unit se t = Term.mk_fsym_app (SqUnit se) [ t ]
  let mk_concat se t1 t2 = Term.mk_fsym_app (SqConcat se) [ t1; t2 ]
  let mk_len se t = Term.mk_fsym_app (SqLen se) [ t ]
  let mk_nth se t i = Term.mk_fsym_app (SqNth se) [ t; i ]
  let mk_extract se t off len = Term.mk_fsym_app (SqExtract se) [ t; off; len ]
  let mk_store se t i e = Term.mk_fsym_app (SqStore se) [ t; i; e ]

  (* [store s i v] is [s] with position [i] replaced when [i] is a position of
     [s], and [s] itself otherwise -- so its length is [s]'s whatever [i] is,
     which is what makes the frame property a syntactic fact rather than a
     consequence of the sequence axioms.  The three-piece concatenation alone
     does NOT have that meaning: past the end it appends and before the start
     it truncates to one element, because [seq.extract] returns the empty
     sequence for an offset or a length out of bounds.  Hence the guard. *)
  let store_expansion_of se t i e =
    let len = mk_len se t in
    let i1 = T_int.mk_add i (T_int.one ()) in
    let spliced =
      mk_concat se
        (mk_concat se (mk_extract se t (T_int.zero ()) i) (mk_unit se e))
        (mk_extract se t i1 (T_int.mk_sub len i1))
    in
    T_bool.mk_if_then_else
      (T_bool.of_formula
      @@ Formula.and_of [ Formula.leq (T_int.zero ()) i; Formula.lt i len ])
      spliced t

  (** Observation *)

  let is_empty = function Term.FunApp (SqEmpty _, _, _) -> true | _ -> false
  let is_unit = function Term.FunApp (SqUnit _, _, _) -> true | _ -> false
  let is_concat = function Term.FunApp (SqConcat _, _, _) -> true | _ -> false
  let is_len = function Term.FunApp (SqLen _, _, _) -> true | _ -> false
  let is_nth = function Term.FunApp (SqNth _, _, _) -> true | _ -> false

  let is_extract = function
    | Term.FunApp (SqExtract _, _, _) -> true
    | _ -> false

  let is_store = function Term.FunApp (SqStore _, _, _) -> true | _ -> false
end

and T_tuple :
  (Type.T_tupleType with type term := Term.t and type atom := Atom.t) = struct
  type Sort.t += STuple of Sort.t list
  type fun_sym += TupleCons of Sort.t list | TupleSel of Sort.t list * int
  type pred_sym += IsTuple of Sort.t list | NotIsTuple of Sort.t list

  (** Sorts *)

  let let_stuple = function STuple sorts -> sorts | _ -> assert false

  (** Construction *)

  let mk_tuple_cons sorts ts = Term.mk_fsym_app (TupleCons sorts) ts
  let mk_tuple_sel sorts t i = Term.mk_fsym_app (TupleSel (sorts, i)) [ t ]
  let mk_is_tuple sorts t = Atom.mk_psym_app (IsTuple sorts) [ t ]
  let mk_is_not_tuple sorts t = Atom.mk_psym_app (NotIsTuple sorts) [ t ]

  (** Destruction *)

  let let_tuple_cons = function
    | Term.FunApp (TupleCons sorts, ts, info) -> (sorts, ts, info)
    | _ -> assert false

  let let_tuple_sel = function
    | Term.FunApp (TupleSel (sorts, i), [ t ], info) -> (sorts, i, t, info)
    | _ -> assert false

  (** Observation *)

  let is_stuple t = Term.is_tuple_sort @@ Term.sort_of t

  let is_tuple_cons = function
    | Term.FunApp (TupleCons _, _, _) -> true
    | _ -> false

  let is_tuple_sel = function
    | Term.FunApp (TupleSel _, _, _) -> true
    | _ -> false

  let eval_select tup i =
    match tup with
    | Term.FunApp (TupleCons _, ts, _) -> Some (List.nth_exn ts i)
    | _ -> None
end

and T_dt :
  (Type.T_dtType
    with type term := Term.t
     and type atom := Atom.t
     and type formula := Formula.t
     and type dtenv := DTEnv.t
     and type dt := Datatype.t
     and type dtcons := Datatype.cons
     and type dtsel := Datatype.sel
     and type flag := Datatype.flag) = struct
  type fun_sym +=
    | DTSel of string * Datatype.t * Sort.t
    | DTCons of string * Sort.t list * Datatype.t

  type pred_sym +=
    | IsCons of string * Datatype.t
    | NotIsCons of string * Datatype.t

  type Sort.t += SDT of Datatype.t | SUS of string * Sort.t list

  let params_of = function SDT dt -> Datatype.params_of dt | _ -> assert false
  let is_sdt = function SDT _ -> true | _ -> false
  let is_sus = function SUS _ -> true | _ -> false
  let is_dt = function SDT dt -> Datatype.is_dt dt | _ -> false
  let is_codt = function SDT dt -> Datatype.is_codt dt | _ -> false
  let is_undef = function SUS (_, _) -> true | _ -> false

  let rec is_finite_dt ?(his = []) sort =
    if List.exists his ~f:(Stdlib.( = ) sort) then false
    else
      match sort with
      | SDT dt ->
          List.for_all (Datatype.conses_of dt) ~f:(fun cons ->
              let args = Datatype.sorts_of_cons dt cons in
              List.for_all args ~f:(is_finite_dt ~his:(sort :: his)))
      (* | T_bool.SBool -> true *)
      | _ -> false

  (** Construction *)

  let mk_cons ?(info = Dummy) dt name terms =
    match Datatype.look_up_cons dt name with
    | Some cons ->
        let fsym = Datatype.fsym_of_cons dt cons in
        Term.mk_fsym_app fsym terms ~info
    | _ -> failwith @@ "unknown cons :" ^ name

  let mk_sel ?(info = Dummy) dt name term =
    match Datatype.look_up_sel dt name with
    | Some sel ->
        let fsym = Datatype.fsym_of_sel dt sel in
        Term.mk_fsym_app fsym [ term ] ~info
    | _ -> failwith @@ "unknown sel :" ^ name

  let mk_sel_by_cons ?(info = Dummy) dt cons_name i term =
    match Datatype.look_up_cons dt cons_name with
    | Some cons ->
        let sel = List.nth_exn (Datatype.sels_of_cons cons) i in
        let fsym = Datatype.fsym_of_sel dt sel in
        Term.mk_fsym_app fsym [ term ] ~info
    | _ -> failwith @@ "unknown cons :" ^ cons_name

  let mk_is_cons ?(info = Dummy) dt name term =
    Atom.mk_psym_app (IsCons (name, dt)) [ term ] ~info

  let mk_is_not_cons ?(info = Dummy) dt name term =
    Atom.mk_psym_app (NotIsCons (name, dt)) [ term ] ~info

  (* [text] with every byte written as two lower-case hexadecimal digits, so
     that the result is an identifier and the encoding is injective.  Written
     with a digit table, not [sprintf "%02x"] per byte: the result is the same
     string, and the per-byte formatting was most of the time a truth-table
     row spent in evaluation on an input whose sequences range over a sort
     variable, since every evaluation of a sequence literal makes the dummy of
     its element sort (below). *)
  let encode_dummy_component text =
    let digits = "0123456789abcdef" in
    String.init
      (2 * String.length text)
      ~f:(fun i ->
        let c = Char.to_int (String.get text (i / 2)) in
        String.get digits
          (if i % 2 = 0 then Int.shift_right_logical c 4 else Int.bit_and c 15))

  let dummy_sort_key sort =
    encode_dummy_component (Sexp.to_string (Datatype.structural_sort_key sort))

  (* The name [Ident.Tvar ("dummy_default_" ^ dummy_sort_key sort)] is
     remembered per sort in a table of the calling domain.  Exact: [dummy_sort_key] is a function of the sort's value alone
     ([Datatype.structural_sort_key] reads no environment).  Only an
     uninterpreted sort or a sort variable is remembered: those are names and
     sorts, compared and hashed structurally without meeting a closure; an
     arrow's computation type is not inspected here and is computed as
     before.  Why: the name was rebuilt (a structural key printed and
     hex-encoded) at every evaluation of a sequence literal over such a
     sort. *)
  (* Each entry also holds the [dummy_term_generation] at which this domain
     last registered the name with [add_dummy_term] ([-1]: not yet); while the
     generation is unchanged the entry is still in the dummy list, and the
     list scan of another registration is skipped.  Why: the scan was a
     quarter of the time of making such a dummy, on the same input. *)
  let dummy_default_names :
      (Sort.t, Ident.tvar * int ref) Stdlib.Hashtbl.t Stdlib.Domain.DLS.key =
    Stdlib.Domain.DLS.new_key (fun () -> Stdlib.Hashtbl.create 16)

  (* [registered_dummy_default sort]: the variable [Ident.Tvar
     ("dummy_default_" ^ dummy_sort_key sort)], registered by [add_dummy_term]
     at [sort] -- the list holds it when this returns, as after
     [add_dummy_term] itself *)
  let registered_dummy_default sort =
    match sort with
    | Sort.SArrow _ ->
        let tvar = Ident.Tvar ("dummy_default_" ^ dummy_sort_key sort) in
        add_dummy_term tvar sort;
        tvar
    | _ ->
        let table = Stdlib.Domain.DLS.get dummy_default_names in
        let tvar, registered =
          match Stdlib.Hashtbl.find_opt table sort with
          | Some entry -> entry
          | None ->
              let entry =
                (Ident.Tvar ("dummy_default_" ^ dummy_sort_key sort), ref (-1))
              in
              Stdlib.Hashtbl.replace table sort entry;
              entry
        in
        let generation = Atomic.get dummy_term_generation in
        if !registered <> generation then (
          add_dummy_term tvar sort;
          registered := generation);
        tvar

  let rec mk_dummy = function
    | SDT dt when Datatype.is_dt dt -> (
        match Datatype.look_up_base_cons dt with
        | Some cons ->
            let sorts = Datatype.sorts_of_cons dt cons in
            mk_cons dt (Datatype.name_of_cons cons) (List.map sorts ~f:mk_dummy)
        | None -> assert false)
    | (SUS _ | Sort.SVar _ | Sort.SArrow _) as sort ->
        (* The default and per-parameter namespaces are disjoint. Printed
           names omit sort arguments and can coincide across sort families. *)
        Term.mk_var (registered_dummy_default sort) sort
    | sort -> Term.mk_dummy sort

  (* A dummy for the parameter [param] of a parametric example, distinct per
     parameter: [mk_dummy] gives one constant per uninterpreted sort (and [0]
     for [Int]), which identifies all same-sort parameters of an example and
     erases what the counterexample model had distinguished.  The name is
     derived
     from the canonical parameter name ([$k]) so that the truth table's keys
     stay stable across instantiations.  Registered as a dummy term, so
     [get_dummy_term_senv] quantifies it like the others.  Only a sort
     variable gets one (see the last case for why not the others). *)
  (* the constant [mk_dummy_for] picks, without creating it: a consumer that
     instantiates one example's parameters at *another* parameter's constant
     (the labeler's [pex_instances]) must use the same naming scheme, and the
     names are load-bearing. *)
  (* The constant must be a function of (parameter, sort) that is injective in
     the sort: two examples instantiate their canonical parameter [$1] at
     sequences of different element sorts, and a dummy is looked up by its
     name alone (the registered dummy environment, the conversion back from
     the higher-order representation, the per-name dummy maps), so one name at
     two sorts makes a formula ill-sorted -- a variable compared with a
     sequence of another element sort, which Z3 refuses.  The short name of a
     sort is not injective (a datatype's is its first character, a tuple's the
     concatenation of its components', a bit-vector's omits its width), so it
     is used alone only for the fixed theory atoms and sequences and
     references of those. User-controlled sort names can
     imitate a structural-key suffix, so variables and uninterpreted sorts
     also use the encoded form. Every other sort appends its structural key, hex
     encoded so that the name stays an identifier. *)
  let rec short_name_is_injective = function
    | T_bool.SBool | T_int.SInt | T_real.SReal | T_string.SString
    | T_trace.STrace _ | T_regex.SRegEx | T_int.SRefInt ->
        true
    | T_seq.SSeq elem | T_ref.SRef elem -> short_name_is_injective elem
    | _ -> false

  let dummy_sort_tag sort =
    let short = Term.short_name_of_sort sort in
    if short_name_is_injective sort then short
    else
      short ^ "_"
      ^ String.concat_map
          (Sexp.to_string (Datatype.structural_sort_key sort))
          ~f:(fun c -> sprintf "%02x" (Char.to_int c))

  let dummy_name_for (Ident.Tvar param) = function
    | (Sort.SVar _ | T_seq.SSeq _) as sort ->
        (* Keep canonical sequence names used by example parameters. Their
           final $digits segment is unambiguous; arbitrary names are framed
           by encoding both components in a separate namespace. *)
        let canonical =
          Option.value_map (String.chop_prefix param ~prefix:"$")
            ~default:false ~f:(fun digits ->
              not (String.is_empty digits) && String.for_all digits ~f:Char.is_digit)
        in
        let name =
          match sort with
          | T_seq.SSeq _ when canonical ->
              "dummy_" ^ dummy_sort_tag sort ^ "_" ^ param
          | _ ->
              "dummy_param_" ^ dummy_sort_key sort ^ "_"
              ^ encode_dummy_component param
        in
        Some (Ident.Tvar name)
    | _ -> None

  let mk_dummy_for param = function
    | (Sort.SVar (Ident.Svar _) | T_seq.SSeq _) as sort ->
        let tvar = Option.value_exn (dummy_name_for param sort) in
        add_dummy_term tvar sort;
        Term.mk_var tvar sort
    | sort ->
        (* every other sort keeps the default instance [mk_dummy] gives.  An
           integer parameter's symbolic constant turned the truth table's
           queries into validity over free integers and every constraint
           weakened (sas2019_ctl1 stopped converging); a per-parameter dummy
           for an uninterpreted sort ([declare-sort], [SUS]) made the ADT
           benchmarks lose their answers (list_x_append_5: unsat in 0.7 s
           before, no answer in 240 s after), because the qualifiers over such
           parameters became undecidable instead of being decided at the
           "all equal" point.  A sort variable -- the DQCHC forall-sort, whose
           parameters carry the counterexample's distinctions -- gets a dummy
           of its own, and so does a SEQUENCE, for the same reason: the guards
           of a sequence example say that two parameters differ at an index, so
           one canonical dummy for all of them makes every such guard
           [x != x], the example applies nowhere, and the labeling is handed
           nothing it can orient.  Unlike the two cases above, that one costs
           nothing to try -- no corpus outside the sequence one has a parameter
           of that sort. *)
        mk_dummy sort

  (** Observation *)

  let is_cons = function Term.FunApp (DTCons _, _, _) -> true | _ -> false
  let is_sel = function Term.FunApp (DTSel _, _, _) -> true | _ -> false

  let is_is_cons = function
    | Atom.App (Predicate.Psym (IsCons _), _, _) -> true
    | _ -> false

  let is_is_not_cons = function
    | Atom.App (Predicate.Psym (NotIsCons _), _, _) -> true
    | _ -> false

  let sels_of_cons = function
    | DTCons (name, _, dt) -> (
        match Datatype.look_up_cons dt name with
        | Some cons -> Datatype.sels_of_cons cons
        | _ -> assert false)
    | _ -> assert false

  let base_terms_of dt =
    List.map (Datatype.base_conses_of dt) ~f:(fun cons ->
        mk_cons dt cons.name [])

  let size_of_cons t =
    let size = ref 0 in
    ignore
    @@ Term.map_term true t ~f:(function
      | Term.FunApp (DTCons _, _, _) as t ->
          incr size;
          t
      | t -> t);
    !size

  let inst_unknown_sel_term simplify_term =
    Formula.map_term
      ~f:
        ( simplify_term >> function
          | Term.FunApp (DTSel (_, _, sort), _, _) -> Term.mk_dummy sort
          | t -> t )

  let eval_select sel_name dt = function
    | Term.FunApp (DTCons (cons_name, _, _), ts, _) -> (
        match Datatype.look_up_cons dt cons_name with
        | Some cons ->
            List.fold2_exn (Datatype.sels_of_cons cons) ts ~init:None
              ~f:(fun ret sel t ->
                match ret with
                | Some _ -> ret
                | None ->
                    if String.(Datatype.name_of_sel sel = sel_name) then Some t
                    else None)
        | None -> failwith @@ cons_name ^ " not found")
    | _ -> None
end

and Datatype :
  (Type.DatatypeType with type term := Term.t and type formula := Formula.t) =
struct
  type sel = Sel of string * Sort.t | InSel of string * string * Sort.t list
  type cons = { name : string; sels : sel list }
  type func = FCons of cons | FSel of sel
  type flag = FDt | FCodt | Undef | Alias of Sort.t
  type dt = { name : string; params : Sort.t list; conses : cons list }

  type t = {
    name : string;
    dts : dt list; (* mutually defined datatypes including name *)
    flag : flag;
  }

  (** Construction *)

  let mk_cons ?(sels = []) name = { name; sels }
  let mk_sel name ret_sort = Sel (name, ret_sort)
  let mk_insel name ret_name params = InSel (name, ret_name, params)
  let mk_dt name params = { name; params; conses = [] }
  let make name dts flag = { name; dts; flag }

  let mk_uninterpreted_datatype ?(numeral = 0) name =
    make name
      [ mk_dt name @@ List.init numeral ~f:(fun _ -> Sort.mk_fresh_svar ()) ]
      Undef

  (* [mk_alias ~params name sort]: the abbreviation [type params name =
     sort].  It has no constructors; its one [dt] record carries [params], the
     sort variables that may occur free in [sort], so that an application of
     [name] to arguments can be expanded by substituting them, and asking the
     entry for its parameters does not fail. *)
  let mk_alias ?(params = []) name sort =
    make name [ mk_dt name params ] (Alias sort)

  let enum_cons_terms depth sort terms =
    let rec inner depth dts sort_term_map =
      if depth = 0 then sort_term_map
      else
        inner (depth - 1) dts
        @@ Set.fold dts ~init:sort_term_map ~f:(fun acc dt ->
            let terms =
              Set.filter ~f:(fun t -> T_dt.size_of_cons t <= depth + 1)
              @@ Set.Poly.union_list
              @@ List.filter_map (Datatype.conses_of dt) ~f:(fun cons ->
                  match Datatype.sorts_of_cons dt cons with
                  | [] ->
                      Some (Set.Poly.singleton @@ T_dt.mk_cons dt cons.name [])
                  | sorts ->
                      if
                        List.for_all sorts ~f:(fun s1 ->
                            Map.Poly.existsi sort_term_map
                              ~f:(fun ~key:s2 ~data ->
                                Stdlib.(s1 = s2) && Fn.non Set.is_empty data))
                      then
                        Option.return
                        @@ Set.Poly.map ~f:(T_dt.mk_cons dt cons.name)
                        @@ List.fold sorts ~init:(Set.Poly.singleton [])
                             ~f:(fun acc sort ->
                               Set.concat_map ~f:(fun term ->
                                   Set.Poly.map acc ~f:(fun ts -> ts @ [ term ]))
                               @@ Map.Poly.find_exn sort_term_map sort)
                      else None)
            in
            let key = T_dt.SDT dt in
            match Map.Poly.find acc key with
            | Some v -> Map.Poly.set acc ~key ~data:(Set.union v terms)
            | None -> Map.Poly.add_exn acc ~key ~data:terms)
    in
    let sorts = Term.sorts_of_sort sort in
    let dts =
      Set.Poly.filter_map sorts ~f:(function
        | T_dt.SDT dt -> Some dt
        | _ -> None)
    in
    let sort_term_map =
      let init =
        Map.of_set_exn
        @@ Set.Poly.map sorts ~f:(fun s ->
            (s, Set.Poly.singleton (Term.mk_dummy s)))
      in
      Set.fold terms ~init ~f:(fun acc term ->
          let key = Term.sort_of term in
          match Map.Poly.find acc key with
          | Some v -> Map.Poly.set acc ~key ~data:(Set.add v term)
          | None -> Map.Poly.add_exn acc ~key ~data:(Set.Poly.singleton term))
    in
    Map.Poly.find_exn (inner depth dts sort_term_map) sort

  (** Observation *)

  let name_of_sel = function Sel (name, _) | InSel (name, _, _) -> name
  let sels_of_cons (cons : cons) = cons.sels
  let name_of_cons (cons : cons) = cons.name

  let look_up_sel_of_cons cons name =
    List.find (sels_of_cons cons) ~f:(name_of_sel >> String.( = ) name)

  let name_of_dt (dt : dt) = dt.name
  let params_of_dt (dt : dt) = dt.params
  let conses_of_dt (dt : dt) = dt.conses

  let full_name_of_dt dt =
    String.concat_map_list_append ~sep:", " (params_of_dt dt)
      ~f:Term.str_of_sort (name_of_dt dt)

  let name_of t = t.name
  let flag_of t = t.flag
  let dts_of t = t.dts

  let look_up_dt t name =
    List.find (dts_of t) ~f:(name_of_dt >> String.( = ) name)

  let dt_of t =
    match look_up_dt t @@ name_of t with
    | Some dt -> dt
    | _ -> failwith @@ sprintf "unknown dt: %s" (name_of t)

  let conses_of t = conses_of_dt @@ dt_of t

  let base_conses_of t =
    List.filter (conses_of t) ~f:(sels_of_cons >> List.is_empty)

  let sels_of t = List.concat_map (conses_of t) ~f:sels_of_cons
  let params_of t = params_of_dt @@ dt_of t

  let look_up_cons t name =
    List.find (conses_of t) ~f:(name_of_cons >> String.( = ) name)

  let look_up_sel t name =
    List.find_map (conses_of t) ~f:(Fn.flip look_up_sel_of_cons name)

  let look_up_cons_of_sel t name =
    List.find (conses_of t)
      ~f:(sels_of_cons >> List.exists ~f:(name_of_sel >> String.( = ) name))

  let look_up_func t name =
    match look_up_cons t name with
    | Some cons -> Some (FCons cons)
    | None -> (
        match look_up_sel t name with
        | Some sel -> Some (FSel sel)
        | None -> None)

  let look_up_base_cons t =
    let has_direct_base t =
      List.exists (conses_of t)
        ~f:
          (sels_of_cons
          >> List.for_all ~f:(function Sel _ -> true | InSel _ -> false))
    in
    let rec look_up_other_base t his =
      if List.exists his ~f:(name_of >> String.( = ) @@ name_of t) then None
      else
        conses_of t
        |> List.sort ~compare:(fun cons1 cons2 ->
            let sels1, sels2 = (sels_of_cons cons1, sels_of_cons cons2) in
            if List.length sels1 < List.length sels2 then -1
            else if List.length sels1 > List.length sels2 then 1
            else 0)
        |> List.find ~f:(fun cons ->
            List.for_all (sels_of_cons cons) ~f:(function
              | Sel _ -> true
              | InSel (_, ret_name, _) ->
                  let ret_dt = { t with name = ret_name } in
                  if has_direct_base ret_dt then true
                  else Option.is_some @@ look_up_other_base ret_dt (t :: his)))
    in
    List.find (conses_of t) ~f:(fun cons ->
        List.for_all (sels_of_cons cons) ~f:(function
          | Sel _ -> true
          | InSel (_, ret_name, _) ->
              Option.is_some
              @@ look_up_other_base { t with name = ret_name } [ t ]))

  let full_name_of t =
    String.concat_map_list_append ~sep:", " (params_of t) ~f:Term.str_of_sort
      (name_of t)

  (* Instance identity is nominal and structural; it never unfolds recursive fields. *)
  let rec structural_sort_key sort =
    let node tag fields = Sexp.List (Sexp.Atom tag :: fields) in
    let atom s = Sexp.Atom s in
    match sort with
    | Sort.SVar (Ident.Svar name) -> node "var" [ atom name ]
    | Sort.SArrow (arg, result) ->
        node "arrow" [ structural_sort_key arg; structural_comp_key result ]
    | Sort.SPoly (vars, body) ->
        node "poly"
          [
            Sexp.List
              (List.map (Set.to_list vars) ~f:(fun var ->
                   atom (Ident.name_of_svar var)));
            structural_sort_key body;
          ]
    | T_bool.SBool -> node "bool" []
    | T_int.SInt -> node "int" []
    | T_real.SReal -> node "real" []
    | T_bv.SBV size -> node "bv" [ atom (T_bv.str_of_size size) ]
    | T_fp.SFP f ->
        node "fp"
          [ atom (Int.to_string f.IeeeFloat.eb); atom (Int.to_string f.IeeeFloat.sb) ]
    | T_string.SString -> node "string" []
    | T_regex.SRegEx -> node "regex" []
    | T_trace.STrace fin -> node "trace" [ atom (Bool.to_string fin) ]
    | T_seq.SSeq elem -> node "seq" [ structural_sort_key elem ]
    | T_array.SArray (index, elem) ->
        node "array" [ structural_sort_key index; structural_sort_key elem ]
    | T_tuple.STuple elems -> node "tuple" (List.map elems ~f:structural_sort_key)
    | T_dt.SUS (name, params) ->
        node "uninterpreted" (atom name :: List.map params ~f:structural_sort_key)
    | T_dt.SDT dt ->
        node
          (match Datatype.flag_of dt with Undef -> "uninterpreted" | _ -> "datatype")
          (atom (Datatype.name_of dt)
          :: List.map (Datatype.params_of dt) ~f:structural_sort_key)
    | T_int.SRefInt -> node "ref-int" []
    | T_int.SUnrefInt -> node "unref-int" []
    | T_ref.SRef elem -> node "ref" [ structural_sort_key elem ]
    | _ -> failwith "[datatype:structural_sort_key] unsupported sort parameter"

  and structural_comp_key (comp : Sort.c) =
    Sexp.List
      [ structural_opsig_key comp.op_sig; structural_sort_key comp.val_type; structural_effect_key comp.cont_eff ]

  and structural_opsig_key = function
    | Sort.OpSig (ops, tail) ->
        Sexp.List
          [
            Sexp.List
              (List.map (Common.Util.ALMap.to_alist ops) ~f:(fun (name, sort) ->
                   Sexp.List [ Sexp.Atom name; structural_sort_key sort ]));
            Sexp.List
              (Option.to_list
                 (Option.map tail ~f:(fun var -> Sexp.Atom (Ident.name_of_rvar var))));
          ]
    | _ -> failwith "[datatype:structural_sort_key] unsupported operation signature"

  and structural_effect_key = function
    | Sort.Pure -> Sexp.List [ Sexp.Atom "pure" ]
    | Sort.EVar var ->
        Sexp.List [ Sexp.Atom "var"; Sexp.Atom (Ident.name_of_evar var) ]
    | Sort.Eff (before, after) ->
        Sexp.List [ Sexp.Atom "effect"; structural_comp_key before; structural_comp_key after ]
    | _ -> failwith "[datatype:structural_sort_key] unsupported continuation effect"

  let instance_key t = Sexp.to_string (structural_sort_key (T_dt.SDT t))

  let instance_name t =
    "#dt_" ^ String.concat_map (instance_key t) ~f:(fun c ->
        sprintf "%02x" (Char.to_int c))

  let short_name_of t =
    let name = String.prefix (name_of t) 1 in
    let params = params_of t in
    if List.is_empty params then name
    else
      sprintf "%s%s"
        (String.paren
        @@ String.concat_map_list ~sep:"," params ~f:Term.short_name_of_sort)
        name

  let sort_of t =
    match flag_of t with
    | Undef -> T_dt.SUS (name_of t, params_of t)
    | Alias s -> s
    | _ -> T_dt.SDT t

  let svs_of t =
    Set.Poly.union_list @@ List.map ((*ToDo*) params_of t) ~f:Term.svs_of_sort

  let evs_of t =
    Set.Poly.union_list @@ List.map ((*ToDo*) params_of t) ~f:Term.evs_of_sort

  let rvs_of t =
    Set.Poly.union_list @@ List.map ((*ToDo*) params_of t) ~f:Term.rvs_of_sort

  let pat_match_sort dt1 dt2 =
    if String.(dt1.name = dt2.name) then
      let omaps, smaps, emaps =
        List.unzip3
        @@ List.map2_exn (params_of dt1) (params_of dt2) ~f:Term.pat_match_sort
      in
      ( Map.force_merge_list omaps,
        Map.force_merge_list smaps,
        Map.force_merge_list emaps )
    else (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)

  let is_dt t = match flag_of t with FDt -> true | _ -> false
  let is_codt t = match flag_of t with FCodt -> true | _ -> false
  let is_undef t = match flag_of t with Undef -> true | _ -> false
  let is_alias t = match flag_of t with Alias _ -> true | _ -> false

  let rec is_poly t =
    List.exists (params_of t) ~f:(function
      | Sort.SVar _ -> true
      | T_dt.SDT t1 -> is_poly t1
      | _ -> false)

  let is_base t name =
    match look_up_cons t name with
    | Some cons -> List.is_empty cons.sels
    | None -> false

  let is_sel = function Sel _ -> true | _ -> false
  let is_insel = function InSel _ -> true | _ -> false
  let is_fcons = function FCons _ -> true | _ -> false
  let is_fsel = function FSel _ -> true | _ -> false

  (** Printing *)

  let str_of_sel = function
    | Sel (name, ret_sort) -> sprintf "%s : %s" name (Term.str_of_sort ret_sort)
    | InSel (name, ret_name, params) ->
        sprintf "%s : %s" name @@ full_name_of_dt @@ mk_dt ret_name params

  let str_of_cons cons =
    sprintf "%s (%s)" (name_of_cons cons)
    @@ String.concat_map_list ~sep:", " ~f:str_of_sel
    @@ sels_of_cons cons

  let str_of_flag = function
    | FDt -> "data"
    | FCodt -> "codata"
    | Undef -> "extern"
    | Alias _ -> "alias"

  let str_of t =
    match flag_of t with
    | Undef -> sprintf "data %s" (name_of t)
    | Alias s -> sprintf "data %s = %s" (name_of t) (Term.str_of_sort s)
    | flag ->
        sprintf "%s %s where [%s]" (str_of_flag flag) (full_name_of t)
        @@ String.concat_map_list ~sep:" and " (dts_of t) ~f:(fun dt ->
            sprintf "%s %s = %s" (str_of_flag flag) (full_name_of_dt dt)
            (*String.concat_map_list ~sep:" " ~f:Term.str_of_sort @@ params_of_dt dt)*)
            @@ String.concat_map_list ~sep:" | " ~f:str_of_cons
            @@ conses_of_dt dt)

  let full_str_of_sel t = function
    | Sel (name, ret_sort) -> sprintf "%s : %s" name (Term.str_of_sort ret_sort)
    | InSel (name, ret_name, _) ->
        sprintf "%s : %s" name @@ full_name_of { t with name = ret_name }

  let full_str_of_cons t cons =
    sprintf "%s (%s)" (name_of_cons cons)
    @@ String.concat_map_list ~sep:", " ~f:(full_str_of_sel t)
    @@ sels_of_cons cons

  (** Transformation *)

  let update_name t name = { t with name }
  let update_dts t dts = { t with dts }

  let rec update_dts_with_dt dts dt =
    match dts with
    | [] -> []
    | dt1 :: tl ->
        if String.(name_of_dt dt1 = name_of_dt dt) then dt :: tl
        else dt1 :: update_dts_with_dt tl dt

  let update_dt t dt = { t with dts = update_dts_with_dt (dts_of t) dt }

  let add_cons t cons =
    let dt = dt_of t in
    update_dt t { dt with conses = cons :: conses_of_dt dt }

  let add_sel cons sel = { cons with sels = sel :: sels_of_cons cons }
  let update_conses t conses = update_dt t { (dt_of t) with conses }

  (* A native recursive group has one instance per member. Instantiate every
     reachable member from its own formal vector, following the substituted
     InSel arguments. Freshening or changing only the root leaves inconsistent
     sibling definitions, which later merge as duplicate definitions of one
     instance; choosing one conflicting copy would hide it.

     Non-uniform recursion (a field of [Tree(T)] of sort [Tree(Bool)]) reaches a
     member a second time at different, fully known arguments.  That reference
     cannot stay a by-name [InSel], which denotes the one instance of the member
     in this group; it becomes an ordinary [Sel] whose sort is the separately
     instantiated datatype ([update_params] of the same group at those
     arguments).  The set of instances so reached is finite when every argument
     of a recursive reference is a formal or mentions none (the reader refuses
     the rest), but it can be cyclic, as in [A(T,U)] with a field [A(U,T)]:
     [stack] holds the instances being built, and revisiting one is refused,
     since each would have to contain the other as a complete value.

     Guarantees: the result's members are the instances of the requested root
     and of every member reached from it at agreeing arguments; every [InSel]
     left in it names a member whose instance in the result has exactly that
     argument vector, unless a sort variable is still unresolved in either. *)
  let rec update_params t params = update_params_in [] t params

  and update_params_in stack t params =
    if
      List.is_empty params
      && List.for_all (dts_of t) ~f:(fun dt -> List.is_empty (params_of_dt dt))
    then t
    else
      let maps_for dt params =
        let omaps, smaps, emaps =
          try
            List.unzip3
            @@ List.map2_exn (params_of_dt dt) params ~f:Term.pat_match_sort
          with exn_ when not (Common.Timer.is_async exn_) ->
            failwith
            @@ sprintf "[update_params] %s with {%s}" (full_name_of_dt dt)
                 (String.concat_map_list ~sep:" " ~f:Term.str_of_sort params)
        in
        ( Map.force_merge_list omaps,
          Map.force_merge_list smaps,
          Map.force_merge_list emaps )
      in
      let root_maps = maps_for (dt_of t) params in
      let instances = Hashtbl.Poly.create () in
      let conflicting held args =
        (not
           (List.equal
              (fun s1 s2 -> phys_equal s1 s2 || Stdlib.compare s1 s2 = 0)
              held args))
        (* Constructor inference substitutes partially resolved sorts.
           Keep their explicit edges until the remaining variables are
           resolved; the native local-index lookup also checks identity. *)
        && not
             (List.exists (held @ args) ~f:(fun sort ->
                  not (Set.is_empty (Term.svs_of_sort sort))))
      in
      let key_of name args =
        (name, List.map args ~f:(structural_sort_key >> Sexp.to_string))
      in
      let stack = key_of (name_of t) params :: stack in
      let separate sel_name target args =
        let key = key_of target args in
        if List.mem stack key ~equal:Stdlib.( = ) then
          Common.Refusal.refuse
            "[update_params] unsupported non-uniform recursive datatype \
             instance: %s reaches itself through a different instance (field \
             %s)"
            target sel_name;
        sort_of (update_params_in stack { t with name = target } args)
      in
      let rec instantiate name params =
        match Hashtbl.find instances name with
        | Some _ -> ()
        | None ->
            let source =
              match look_up_dt t name with
              | Some dt -> dt
              | None ->
                  failwith @@ sprintf "unknown recursive datatype: %s" name
            in
            let dt = subst_dt (maps_for source params) source in
            (* Mark before visiting edges: a regular cycle must terminate. *)
            Hashtbl.set instances ~key:name ~data:dt;
            let edge sel_name target args =
              match Hashtbl.find instances target with
              | Some held when conflicting (params_of_dt held) args ->
                  Sel (sel_name, separate sel_name target args)
              | _ ->
                  instantiate target args;
                  InSel (sel_name, target, args)
            in
            Hashtbl.set instances ~key:name
              ~data:
                {
                  dt with
                  conses =
                    List.map (conses_of_dt dt) ~f:(fun cons ->
                        {
                          cons with
                          sels =
                            List.map (sels_of_cons cons) ~f:(function
                              | InSel (sel_name, target, args) ->
                                  edge sel_name target args
                              | Sel _ as sel -> sel);
                        });
                }
      in
      instantiate (name_of t) params;
      {
        t with
        dts =
          List.map (dts_of t) ~f:(fun dt ->
              match Hashtbl.find instances (name_of_dt dt) with
              | Some instance -> instance
              (* Legacy declarations share formals even between disconnected
                 members; preserve their root substitution too. *)
              | None -> subst_dt root_maps dt);
      }

  and subst_sorts_dt smap dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel
                        ( name,
                          ret_name,
                          List.map params ~f:(Term.subst_sorts_sort smap) )
                  | Sel (name, ret_sort) ->
                      Sel (name, Term.subst_sorts_sort smap ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:(Term.subst_sorts_sort smap);
    }

  and subst_conts_dt emap dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel
                        ( name,
                          ret_name,
                          List.map params ~f:(Term.subst_conts_sort emap) )
                  | Sel (name, ret_sort) ->
                      Sel (name, Term.subst_conts_sort emap ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:(Term.subst_conts_sort emap);
    }

  and subst_opsigs_dt omap dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel
                        ( name,
                          ret_name,
                          List.map params ~f:(Term.subst_opsigs_sort omap) )
                  | Sel (name, ret_sort) ->
                      Sel (name, Term.subst_opsigs_sort omap ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:(Term.subst_opsigs_sort omap);
    }

  and subst_dt ((omap, smap, emap) as maps) dt =
    (* three empty maps are the identity; see [Term.subst_sorts_sort] for why
       the rebuild is not left to happen *)
    if Map.is_empty omap && Map.is_empty smap && Map.is_empty emap then dt
    else
      {
        dt with
        conses =
          List.map (conses_of_dt dt) ~f:(fun cons ->
              {
                cons with
                sels =
                  List.map (sels_of_cons cons) ~f:(function
                    | InSel (name, ret_name, params) ->
                        InSel
                          ( name,
                            ret_name,
                            List.map params ~f:(Term.subst_sort maps) )
                    | Sel (name, ret_sort) ->
                        Sel (name, Term.subst_sort maps ret_sort));
              });
        params = List.map (params_of_dt dt) ~f:(Term.subst_sort maps);
      }

  let changed_member_rename : (string -> string) option Stdlib.Domain.DLS.key =
    Stdlib.Domain.DLS.new_key (fun () -> None)

  (* The reference variable's name starts with a character no SMT-LIB symbol
     (other than a quoted one) and no generated sort variable starts with. *)
  let member_ref_prefix = "#member:"
  let member_ref_sort name = Sort.SVar (Ident.Svar (member_ref_prefix ^ name))

  let member_of_ref_sort = function
    | Sort.SVar (Ident.Svar n) -> String.chop_prefix n ~prefix:member_ref_prefix
    | _ -> None

  (* [smap] without the reference variables of [t]'s own members.  A
     member's reference variable is bound by its declaration group, as a
     sort variable is bound by [SPoly]: inside the group's fields it means
     that member, whatever an enclosing substitution maps the variable to.
     Invariant kept by [subst_sorts]: a substitution never rewrites a
     reference to a member of the group whose fields it walks, so every copy
     of a group keeps the same fields and a datatype environment sees one
     definition per name.  Without it, a binding of the variable that arose
     outside the group (type inference unifying an exposed reference with the
     member's datatype) rewrote the field [N : (list #member:tree)] to
     [N : (list tree)] in some copies of [tree] and not in others, and the
     environment rejected the two as different definitions of [tree]. *)
  let without_own_member_refs t smap =
    List.fold (dts_of t) ~init:smap ~f:(fun m d ->
        Map.Poly.remove m (Ident.Svar (member_ref_prefix ^ name_of_dt d)))

  let subst_sorts smap dt =
    let dt =
      update_params dt
      @@ List.map ~f:(Term.subst_sorts_sort smap)
      @@ params_of dt
    in
    (* Substitution reaches a datatype through its PARAMETERS, so without the
       line below a datatype of arity ZERO that mentions a sort variable is left
       exactly as it was.  A front end that monomorphises by name emits
       precisely that -- the instantiation is spelled into the name, the
       datatype has no parameters, and its selectors return the variable itself
       -- so substituting the sort replaced every ordinary variable of it and
       left the constructor behind, and a solver handed that constructor applied
       to an argument of the substituted sort rejects the term outright.

       A member that HAS parameters is untouched: its selector sorts are kept
       instantiated rather than generic and [update_params] above is what
       rewrites them, so substituting them again would apply the map twice.

       The result answers to the SAME name as its original, which is a hazard
       for a caller that means to register it beside the original: a datatype
       environment holds one definition per name.  Substituting a whole
       environment at once and using it as the environment is what keeps the
       copies consistent with each other and the names unique. *)
    let field_map = without_own_member_refs dt smap in
    let dts =
      List.map dt.dts ~f:(fun d ->
          if List.is_empty d.params then subst_sorts_dt field_map d else d)
    in
    match Stdlib.Domain.DLS.get changed_member_rename with
    | None -> { dt with dts }
    | Some rename ->
        (* a monomorphised member is named for the sorts it was made at, so a
           member whose fields the substitution changed is a different
           datatype and must not answer to the original's name: a datatype
           environment holds one definition per name *)
        let changed =
          List.filter_map (List.zip_exn dt.dts dts) ~f:(fun (d, d') ->
              if List.is_empty d.params && Stdlib.compare d d' <> 0 then
                Some d.name
              else None)
        in
        if List.is_empty changed then { dt with dts }
        else
          let rn n = if List.mem changed n ~equal:String.equal then rename n else n in
          {
            dt with
            name = rn dt.name;
            dts =
              List.map dts ~f:(fun d ->
                  {
                    d with
                    name = rn d.name;
                    conses =
                      List.map d.conses ~f:(fun c ->
                          {
                            c with
                            sels =
                              List.map c.sels ~f:(function
                                | InSel (n, ret, ps) -> InSel (n, rn ret, ps)
                                | sel -> sel);
                          });
                  });
          }

  let with_changed_members_renamed rename k =
    let saved = Stdlib.Domain.DLS.get changed_member_rename in
    Stdlib.Domain.DLS.set changed_member_rename (Some rename);
    Common.Timer.protect
      ~finally:(fun () -> Stdlib.Domain.DLS.set changed_member_rename saved)
      k

  let subst_conts emap dt =
    update_params dt @@ List.map ~f:(Term.subst_conts_sort emap) @@ params_of dt

  let subst_opsigs omap dt =
    update_params dt
    @@ List.map ~f:(Term.subst_opsigs_sort omap)
    @@ params_of dt

  let subst maps dt =
    update_params dt @@ List.map ~f:(Term.subst_sort maps) @@ params_of dt

  let fresh_conts_sort_dt dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel
                        ( name,
                          ret_name,
                          List.map params ~f:Term.fresh_conts_sort )
                  | Sel (name, ret_sort) ->
                      Sel (name, Term.fresh_conts_sort ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:Term.fresh_conts_sort;
    }

  let fresh_rvs_sort_dt dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel
                        (name, ret_name, List.map params ~f:Term.fresh_rvs_sort)
                  | Sel (name, ret_sort) ->
                      Sel (name, Term.fresh_rvs_sort ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:Term.fresh_rvs_sort;
    }

  let fresh_conts_sort t =
    { t with dts = List.map ~f:fresh_conts_sort_dt t.dts }

  let fresh_rvs_sort t = { t with dts = List.map ~f:fresh_rvs_sort_dt t.dts }

  let fresh_of_poly t =
    (* Rename each member in its own scope, including every InSel argument.
       Reuse names for shared legacy formals, but never apply another member's
       substitution to a free variable here. Actual instantiation subsequently
       follows the edges in update_params. Do not require a polymorphic
       constructor's group to have one concrete instance before type inference. *)
    let fresh = Hashtbl.Poly.create () in
    let dts =
      List.map (dts_of t) ~f:(fun dt ->
          let smap =
            Map.Poly.of_alist_exn
            @@ List.filter_map (params_of_dt dt) ~f:(function
              | Sort.SVar svar ->
                  Some
                    ( svar,
                      Hashtbl.find_or_add fresh svar ~default:Sort.mk_fresh_svar
                    )
              | _ -> None)
          in
          subst_sorts_dt smap dt)
    in
    let renamed = { t with dts } in
    (* A nullary root is already concrete even if a sibling is parametric;
       a bare use will not get a later update_params call from the reader. *)
    if List.is_empty (params_of renamed) then update_params renamed []
    else renamed

  (* A copy of [t] whose sort parameters are renamed apart.  A group none of
     whose members has a parameter has nothing to rename, and the rebuild below
     is then the identity on the structure (every fold runs over the empty
     parameter list, so each member's constructors come back as they were, and
     the group record is rebuilt from the same fields), so [t] itself is
     returned.  Returning the same value matters: a reader that takes a fresh
     copy at every occurrence of a datatype's name gives each occurrence, and
     each selector of every declaration that mentions it, its own copy, and a
     problem with a few hundred datatypes that refer to each other then carries
     tens of thousands of structurally equal values under a few hundred names,
     which every table keyed on a datatype value (by name and physical
     identity) and every structural comparison of sorts pays for. *)
  let fresh_of t =
    if List.for_all (dts_of t) ~f:(fun dt -> List.is_empty (params_of_dt dt))
    then t
    else fresh_of_poly t

  (** Observation *)

  (* Whether [sort] holds a reference variable, looking through sort
     constructors and datatype parameters but never into a datatype's fields:
     a reference stands only where a nested field put it, as a parameter. *)
  let rec mentions_member_ref sort =
    Option.is_some (member_of_ref_sort sort)
    ||
    match sort with
    | T_array.SArray (s1, s2) -> mentions_member_ref s1 || mentions_member_ref s2
    | T_seq.SSeq s | T_ref.SRef s -> mentions_member_ref s
    | T_tuple.STuple ss | T_dt.SUS (_, ss) -> List.exists ss ~f:mentions_member_ref
    | T_dt.SDT u -> (
        match look_up_dt u (name_of u) with
        | Some dt -> List.exists (params_of_dt dt) ~f:mentions_member_ref
        | None -> false)
    | _ -> false

  (* [unfold_member_refs t sort]: [sort] with each reference to a member of
     [t]'s group replaced by that member's instance in [t].  Uniformity is
     the reader's obligation: a parametric member is referenced only by itself
     at its own formals, so its instance in [t] is the one meant. *)
  let unfold_member_refs t sort =
    if not (mentions_member_ref sort) then sort
    else
      let map =
        Map.Poly.of_alist_reduce ~f:(fun s _ -> s)
        @@ List.map (dts_of t) ~f:(fun dt ->
            match member_ref_sort (name_of_dt dt) with
            | Sort.SVar sv -> (sv, sort_of (update_name t (name_of_dt dt)))
            | _ -> assert false)
      in
      Term.subst_sorts_sort map sort

  let sort_of_sel t = function
    | Sel (_, sort) -> unfold_member_refs t sort
    | InSel (_, ret_name, params) -> (
        match look_up_dt t ret_name with
        | Some _ -> sort_of @@ update_params { t with name = ret_name } params
        | None -> failwith @@ sprintf "unknown sort: %s" ret_name)

  let sorts_of_cons t cons = List.map (sels_of_cons cons) ~f:(sort_of_sel t)

  let sorts_of_cons_name t cons_name =
    match look_up_cons t cons_name with
    | Some cons -> sorts_of_cons t cons
    | _ -> failwith @@ sprintf "%s not found" cons_name

  let full_dts_of t = dts_of @@ update_params t (params_of t)

  let is_finite t =
    not
    @@ List.exists (conses_of t) ~f:(fun cons ->
        List.for_all (sorts_of_cons t cons) ~f:(fun arg ->
            Stdlib.(arg = T_dt.SDT t) && T_dt.is_finite_dt arg))

  let rec is_singleton = function
    | T_dt.SDT t as sort -> (
        match conses_of t with
        | [ cons ] ->
            List.for_all (sorts_of_cons t cons) ~f:(fun arg ->
                Stdlib.(arg = sort) || is_singleton arg)
        | _ -> false)
    | _ -> false

  let fsym_of_cons t cons =
    (* let t = fresh_of t in *)
    match look_up_cons t @@ name_of_cons cons with
    | Some cons -> T_dt.DTCons (name_of_cons cons, sorts_of_cons t cons, t)
    | None -> assert false

  let fsym_of_sel t sel =
    (* let t = fresh_of t in *)
    match look_up_sel t @@ name_of_sel sel with
    | None -> assert false
    | Some (Sel (name, ret_sort)) ->
        (* the range as [sort_of_sel] reads it: a selector term whose sort
           kept a member's reference variable exposed that variable as a free
           sort variable, type inference bound it to the member's datatype,
           and the binding rewrote the group's own field (two different
           definitions of one datatype under one name) *)
        T_dt.DTSel (name, t, unfold_member_refs t ret_sort)
    | Some (InSel (name, ret_name, params)) -> (
        match look_up_dt t ret_name with
        | Some _ ->
            T_dt.DTSel
              (name, t, sort_of @@ update_params (update_name t ret_name) params)
        | None -> failwith @@ sprintf "unknown dt sort:%s" ret_name)

  let fsym_of_func t = function
    | FCons cons -> fsym_of_cons t cons
    | FSel sel -> fsym_of_sel t sel

  let size_of_cons dt cons =
    1
    + (List.length
      @@ List.filter ~f:(sort_of_sel dt >> T_dt.is_sdt)
      @@ sels_of_cons cons)

  let used_dt_and_sorts_of dt =
    let rec inner visited dt ret =
      if Set.mem visited dt then (visited, ret)
      else
        let visited = Set.add visited dt in
        let sorts =
          Set.Poly.of_list
          @@ List.concat_map (conses_of dt) ~f:(sorts_of_cons dt)
        in
        let ret = Set.union ret sorts in
        let dts =
          Set.Poly.filter_map sorts ~f:(function
            | T_dt.SDT dt -> Some dt
            | _ -> None)
        in
        Set.fold dts ~init:(visited, ret) ~f:(fun (visited, ret) dt ->
            inner visited dt ret)
    in
    inner Set.Poly.empty dt Set.Poly.empty

  let size_fun_var_of dt = Ident.Tvar (sprintf "SizeOf_%s" (name_of dt))

  (** TODO: Now assume [dt] is a monotype datatype, support polytype in future

      let rec SizeOf_dt (x:dt) = if is_cons_0 x then 1 +
      SizeOf_(typeof(sel_01))(sel_01(x)) + ... +
      SizeOf_(typeof(sel_0n))(sel_0n(x)) ... else if is_cons_m x then 1 +
      SizeOf(typeof(sel_m1))(sel_m1(x)) + ... +
      SizeOf(typeof(sel_mp))(sel_mp(x)) else 1

      A selector of a sort other than [SDT _] (an integer, a tuple, an
      uninterpreted sort, a sort variable) contributes 0, in the definition and
      in the property alike.

      property: forall x:dt. (is_cons_0 x => SizeOf_dt(x) >= 1 + m(sel_01) + ...
      + m(sel_0n)) /\ ... /\ (is_cons_m x => SizeOf_dt(x) >= 1 + m(sel_m1) + ...
      + m(sel_mp)), where m of a selector of sort [SDT e] is the least, over
      [e]'s constructors, of 1 + its number of [SDT]-sorted selectors, and m of
      any other selector is 0.

      Why the property holds, for every value of an inductive datatype: by
      structural induction every size is at least 1 (each branch is 1 plus sizes
      of subvalues), so a value built by a constructor of [e] with k
      [SDT]-sorted fields has size at least 1 + k >= m(e); the property's case
      for [cons_i] is then one unfolding of the definition.  The bound is a
      lower bound, not the least size: m looks one constructor deep (for
      [type a = Leaf of int | Br of b and b = Pair of a * a], [is_Br x =>
      SizeOf_a x >= 4] is attained, but a field of a type whose only constructor
      holds a [b] gets m = 2 although its least size is 4).  It holds for
      mutually recursive and nested members, whose sizes are the members' own
      functions.  It does NOT hold for a codatatype: a cyclic value [x = cons(a,
      x)] makes the defining equation [size x = 1 + size x] unsatisfiable, so a
      consumer that asserts the definition must exclude codatatypes. *)
  let size_fun_of dt =
    let min_size_of = function
      | T_dt.SDT dt ->
          Integer.min_list @@ List.map (conses_of dt) ~f:(size_of_cons dt)
      | _ -> 0
    in
    let term_of_sel x sel =
      match sort_of_sel dt sel with
      | T_dt.SDT dt1 ->
          let t = T_dt.mk_sel dt (name_of_sel sel) x in
          Term.mk_fvar_app (size_fun_var_of dt1) [ T_dt.SDT dt1 ] T_int.SInt
            [ t ]
      | _ -> T_int.zero ()
    in
    let conses = conses_of dt in
    let fun_var = size_fun_var_of dt in
    let x = Term.mk_var (Ident.Tvar "x") (T_dt.SDT dt) in
    let params = [ (Ident.Tvar "x", T_dt.SDT dt) ] in
    let def =
      List.fold_right conses ~init:(T_int.zero ()) ~f:(fun cons acc ->
          let sels = sels_of_cons cons in
          T_bool.ifte
            (Formula.mk_atom @@ T_dt.mk_is_cons dt cons.name x)
            (List.fold sels ~init:(T_int.one ()) ~f:(fun acc sel ->
                 T_int.mk_add acc (term_of_sel x sel)))
            acc)
    in
    let prop =
      Formula.mk_forall params @@ Formula.and_of
      @@ List.map conses ~f:(fun cons ->
          let min_size =
            List.map (sels_of_cons cons) ~f:(sort_of_sel dt >> min_size_of)
            |> List.fold ~init:1 ~f:( + )
          in
          Formula.mk_imply (Formula.mk_atom @@ T_dt.mk_is_cons dt cons.name x)
          @@ Formula.geq
               (Term.mk_fvar_app fun_var (List.map ~f:snd params) T_int.SInt
                  [ x ])
               (T_int.mk_int @@ Z.of_int min_size))
    in
    (fun_var, (params, T_int.SInt, def, true, prop))

  (* [with_reached_instances dts]: [dts] followed by the monomorphic
     datatype instances reached through the fields of [dts]' members that no
     member of [dts] holds by name -- the datatypes whose size functions the
     size functions of [dts] call.  A field of a sort-parametric datatype at
     ground arguments ([Tree]'s field of sort [(Lst Tree)]) is such an
     instance when the environment holds only the parametric declaration:
     [size_fun_of Tree] calls [SizeOf_Lst], and without this nothing defines
     it.  A size function is named by the datatype's name alone, so a name
     reached at two different instances ([Lst Tree] and [Lst Int]) would need
     two definitions under one name; such a name gets none, as before.
     Guarantees: the result starts with [dts] unchanged; each added element
     is a datatype or codatatype with no sort variable in its parameters,
     named by no element of [dts] and by no other added element. *)
  let with_reached_instances dts =
    let held = Set.Poly.of_list (List.map dts ~f:name_of) in
    let candidate dt = (is_dt dt || is_codt dt) && not (is_poly dt) in
    let reached =
      List.concat_map dts ~f:(fun dt ->
          if not (candidate dt) then []
          else Set.to_list (fst (used_dt_and_sorts_of dt)))
      |> List.filter ~f:(fun dt ->
             candidate dt && not (Set.mem held (name_of dt)))
    in
    Map.Poly.of_alist_multi
      (List.map reached ~f:(fun dt -> (name_of dt, (instance_key dt, dt))))
    |> Map.Poly.fold_right ~init:[] ~f:(fun ~key:_ ~data acc ->
           match data with
           | (key, dt) :: rest
             when List.for_all rest ~f:(fst >> String.equal key) ->
               dt :: acc
           | _ -> acc)
    |> List.append dts

  let app_size_fun dt x =
    Term.mk_fvar_app (size_fun_var_of dt) [ T_dt.SDT dt ] T_int.SInt [ x ]

  (** OCaml's polymorphic comparison ([compare], [<], [=], ...) on the values
      of a first-order sort, as an integer term in {-1, 0, 1}.

      The comparable sorts are [int], [bool], tuples of comparable sorts, and
      inductive datatypes without sort parameters all of whose constructor
      arguments are comparable (recursion and mutual recursion allowed).  Any
      other sort -- a function, an uninterpreted or abstract sort, [exn], a
      reference, a real, a codatatype, a parametric datatype -- is not, and a
      caller must not ask [cmp_term] at it.

      The order is the one the OCaml runtime implements (runtime/compare.c of
      OCaml 5.4, over the value representation of the manual's chapter
      "Interfacing C with OCaml"): constant constructors are immediate
      integers numbered in declaration order, non-constant ones are blocks
      whose tags are numbered in declaration order, an immediate is below
      every block, two blocks of different tags compare by tag, and two
      blocks of one tag compare their fields left to right.  Hence: every
      constant constructor is below every non-constant one, each group is
      ordered by declaration, and one constructor's applications are ordered
      lexicographically on their arguments.  [false < true]; tuples are
      ordered lexicographically.  The manual itself promises only some total
      order, so this is a fact of the implementation, not of the language.

      [cmp_fun_of dt] is the recursive definition of [Cmp_<dt>]; every
      recursive call is on selectors of both arguments under the testers of
      their constructors, i.e. on proper subterms, so on an inductive
      datatype the equation has exactly one solution in every model of the
      theory, by induction on the first argument (as for [size_fun_of]).  The
      result is 0 exactly when the arguments are equal, so [=] needs no
      definition of its own.  The property is [true]. *)
  let is_structurally_comparable_sort sort =
    let rec comparable visited = function
      | T_int.SInt | T_bool.SBool -> true
      | T_tuple.STuple sorts -> List.for_all sorts ~f:(comparable visited)
      | T_dt.SDT dt ->
          is_dt dt
          && List.is_empty (params_of dt)
          && (Set.mem visited (name_of dt)
             ||
             let visited = Set.add visited (name_of dt) in
             List.for_all (conses_of dt) ~f:(fun cons ->
                 List.for_all (sorts_of_cons dt cons) ~f:(comparable visited)))
      | _ -> false
    in
    comparable Set.Poly.empty sort

  let cmp_fun_var_of dt = Ident.Tvar (sprintf "Cmp_%s" (name_of dt))

  (* the first non-zero of [ks], and 0 when there is none *)
  let rec lex_cmp = function
    | [] -> T_int.zero ()
    | [ k ] -> k
    | k :: ks -> T_bool.ifte (Formula.neq k (T_int.zero ())) k (lex_cmp ks)

  let rec cmp_term sort x y =
    match sort with
    | T_int.SInt ->
        T_bool.ifte (Formula.lt x y) (T_int.from_int (-1))
        @@ T_bool.ifte (Formula.eq x y) (T_int.zero ()) (T_int.one ())
    | T_bool.SBool ->
        T_bool.ifte (Formula.eq x y) (T_int.zero ())
        @@ T_bool.ifte (Formula.of_bool_term x) (T_int.one ())
             (T_int.from_int (-1))
    | T_tuple.STuple sorts ->
        lex_cmp
        @@ List.mapi sorts ~f:(fun i s ->
            cmp_term s (T_tuple.mk_tuple_sel sorts x i)
              (T_tuple.mk_tuple_sel sorts y i))
    | T_dt.SDT dt ->
        Term.mk_fvar_app (cmp_fun_var_of dt) [ sort; sort ] T_int.SInt [ x; y ]
    | _ ->
        failwith
        @@ sprintf "[Datatype.cmp_term] %s is not a comparable sort"
             (Term.str_of_sort sort)

  let cmp_fun_of dt =
    let sort = T_dt.SDT dt in
    let params = [ (Ident.Tvar "x", sort); (Ident.Tvar "y", sort) ] in
    let x = Term.mk_var (Ident.Tvar "x") sort in
    let y = Term.mk_var (Ident.Tvar "y") sort in
    let consts, nonconsts =
      List.partition_tf (conses_of dt) ~f:(sels_of_cons >> List.is_empty)
    in
    let ranked = consts @ nonconsts in
    let is_cons (cons : cons) t = Formula.mk_atom @@ T_dt.mk_is_cons dt cons.name t in
    let def =
      List.fold_right
        (List.mapi ranked ~f:(fun k cons -> (List.take ranked k, cons)))
        ~init:(T_int.zero ())
        ~f:(fun (below, cons) acc ->
          let same =
            lex_cmp
            @@ List.map (sels_of_cons cons) ~f:(fun sel ->
                cmp_term (sort_of_sel dt sel)
                  (T_dt.mk_sel dt (name_of_sel sel) x)
                  (T_dt.mk_sel dt (name_of_sel sel) y))
          in
          T_bool.ifte (is_cons cons x)
            (T_bool.ifte (is_cons cons y) same
               (T_bool.ifte
                  (Formula.or_of @@ List.map below ~f:(fun c -> is_cons c y))
                  (T_int.one ()) (T_int.from_int (-1))))
            acc)
    in
    (cmp_fun_var_of dt, (params, T_int.SInt, def, true, Formula.mk_true ()))

  (* one constant constructor and one non-constant constructor whose only
     argument is of the datatype itself, as [type nat = Z | S of nat]: the
     values are [S^n Z], ordered as [n], and [size_fun_of] gives [S^n Z] the
     size [n + 1], so comparing sizes is comparing values *)
  let is_peano dt =
    is_dt dt
    && List.is_empty (params_of dt)
    &&
    match
      List.partition_tf (conses_of dt) ~f:(sels_of_cons >> List.is_empty)
    with
    | [ _ ], [ cons ] -> (
        match sels_of_cons cons with
        | [ sel ] -> (
            match sort_of_sel dt sel with
            | T_dt.SDT dt' -> String.equal (name_of dt') (name_of dt)
            | _ -> false)
        | _ -> false)
    | _ -> false

  (** Datatypes *)

  let mk_name_of_sel cons_name i = sprintf "%s#%d" cons_name i

  let mk_unit_dt () =
    let dt = make "unit" [ mk_dt "unit" [] ] FDt in
    add_cons dt (mk_cons "()")

  let mk_option_dt () =
    let param = Sort.mk_fresh_svar () in
    let dt = make "option" [ mk_dt "option" [ param ] ] FDt in
    let dt = add_cons dt (mk_cons "None") in
    add_cons dt
      (mk_cons "Some" ~sels:[ mk_sel (mk_name_of_sel "Some" 0) param ])

  let mk_list_dt () =
    let param = Sort.mk_fresh_svar () in
    let dt = make "list" [ mk_dt "list" [ param ] ] FDt in
    let dt = add_cons dt @@ mk_cons "[]" in
    add_cons dt
    @@ mk_cons "::"
         ~sels:
           [
             mk_sel (mk_name_of_sel "::" 0) param;
             mk_insel (mk_name_of_sel "::" 1) "list" [ param ];
           ]

  let mk_exn_dt () = make "exn" [ mk_dt "exn" [] ] Undef
  let mk_unit () = T_dt.mk_cons (mk_unit_dt ()) "()" []
  let mk_unit_sort () = sort_of (mk_unit_dt ())

  let is_unit_sort = function
    | T_dt.SDT dt -> Stdlib.(dt = mk_unit_dt ())
    | _ -> false

  let is_option_sort = function
    | T_dt.SDT dt -> String.(dt.name = "option") (*ToDo*)
    | _ -> false

  let is_list_sort = function
    | T_dt.SDT dt -> String.(dt.name = "list") (*ToDo*)
    | _ -> false

  let is_exn_sort = function
    | T_dt.SDT dt -> Stdlib.(dt = mk_exn_dt ())
    | _ -> false
end

and T_string : (Type.T_stringType with type term := Term.t) = struct
  type Sort.t += SString
  type fun_sym += StrConst of string

  let make str = Term.mk_fsym_app (StrConst str) []

  let let_string_const = function
    | Term.FunApp (StrConst str, _, info) -> (str, info)
    | _ -> assert false
end

and T_trace :
  (Type.T_traceType with type term := Term.t and type atom := Atom.t) = struct
  type Sort.t += STrace of bool

  type fun_sym +=
    | TrEpsilon
    | TrSymbol of string
    | TrConcat of bool (* the first argument must be finite *)
    | TrLeftQuotient of bool (* the first argument must be finite *)
    | TrRightQuotient of bool (* the first argument must be finite *)

  type pred_sym +=
    | IsPrefix of bool
    | NotIsPrefix of bool
    | TrInRegExp of bool * string Grammar.RegWordExp.t
    | NotTrInRegExp of bool * string Grammar.RegWordExp.t

  let mk_eps () = Term.mk_fsym_app TrEpsilon []
  let mk_symbol symbol = Term.mk_fsym_app (TrSymbol symbol) []
  let mk_concat ~fin t1 t2 = Term.mk_fsym_app (TrConcat fin) [ t1; t2 ]
  let mk_is_prefix fin t1 t2 = Atom.mk_psym_app (IsPrefix fin) [ t1; t2 ]
  let mk_is_not_prefix fin t1 t2 = Atom.mk_psym_app (NotIsPrefix fin) [ t1; t2 ]

  let mk_is_in_regexp fin regexp t =
    Atom.mk_psym_app (TrInRegExp (fin, regexp)) [ t ]

  let mk_is_not_in_regexp fin regexp t =
    Atom.mk_psym_app (NotTrInRegExp (fin, regexp)) [ t ]
end

and T_regex :
  (Type.T_regexType with type term := Term.t and type atom := Atom.t) = struct
  type Sort.t += SRegEx

  type fun_sym +=
    | RegEmpty
    | RegFull
    | (* [re.allchar] is the language of the one-character strings, which is not
       [re.all]: [re.all] holds every string, the empty one included.  Reading
       both as [re.all] made them equal, which z3 refutes. *)
        RegAllChar
    | RegEpsilon
    | RegStr
    | RegComplement
    | RegStar
    | RegPlus
    | RegOpt
    | RegConcat
    | RegUnion
    | RegInter

  type pred_sym += StrInRegExp | NotStrInRegExp

  let mk_empty ?(info = Dummy) () = Term.mk_fsym_app ~info RegEmpty []
  let mk_full ?(info = Dummy) () = Term.mk_fsym_app ~info RegFull []
  let mk_allchar ?(info = Dummy) () = Term.mk_fsym_app ~info RegAllChar []
  let mk_eps ?(info = Dummy) () = Term.mk_fsym_app ~info RegEpsilon []
  let mk_str_to_re ?(info = Dummy) t1 = Term.mk_fsym_app ~info RegStr [ t1 ]

  let mk_complement ?(info = Dummy) t1 =
    Term.mk_fsym_app ~info RegComplement [ t1 ]

  let mk_star ?(info = Dummy) t1 = Term.mk_fsym_app ~info RegStar [ t1 ]
  let mk_plus ?(info = Dummy) t1 = Term.mk_fsym_app ~info RegPlus [ t1 ]
  let mk_opt ?(info = Dummy) t1 = Term.mk_fsym_app ~info RegOpt [ t1 ]

  let mk_concat ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app ~info RegConcat [ t1; t2 ]

  let mk_union ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app ~info RegUnion [ t1; t2 ]

  let mk_inter ?(info = Dummy) t1 t2 =
    Term.mk_fsym_app ~info RegInter [ t1; t2 ]

  let mk_str_in_regexp ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app ~info StrInRegExp [ t1; t2 ]

  let mk_not_str_in_regexp ?(info = Dummy) t1 t2 =
    Atom.mk_psym_app ~info NotStrInRegExp [ t1; t2 ]
end

and TermSubst : (Type.TermSubstType with type term := Term.t) = struct
  type t = (Ident.tvar, Term.t) Map.Poly.t

  let str_of subst =
    String.concat_map_list ~sep:", " (Map.Poly.to_alist subst)
      ~f:(fun (x, term) ->
        sprintf "%s |-> %s" (Ident.str_of_tvar x) (Term.str_of term))

  let make ~name senv args =
    try
      (* ToDo : check whether args match sorts *)
      Map.Poly.of_alist_exn @@ List.zip_exn (List.map senv ~f:fst) args
    with e ->
      eprintf "name: %s #senv: %d #args: %d" name (List.length senv)
        (List.length args);
      raise e
end

and PredSubst : (Type.PredSubstType with type formula := Formula.t) = struct
  type t = (Ident.pvar, sort_env_list * Formula.t) Map.Poly.t
end

and FuncSubst : (Type.FuncSubstType with type term := Term.t) = struct
  type t = (Ident.tvar, sort_env_list * Term.t) Map.Poly.t
end

and FunEnv :
  (Type.FunEnvType with type term := Term.t and type formula := Formula.t) =
struct
  type t =
    (Ident.tvar, sort_env_list * Sort.t * Term.t * bool * Formula.t) Map.Poly.t

  let mk_empty () = Map.Poly.empty

  let property_of (fenv : t) phi =
    if Map.Poly.is_empty fenv then Formula.mk_true ()
    else
      let recterms =
        Formula.filtered_terms_of phi ~f:(function
          | Term.FunApp (FVar (v, _, _), _, _) -> Map.Poly.mem fenv v
          | _ -> false)
      in
      Formula.and_of @@ Set.to_list
      @@ Set.Poly.filter_map recterms ~f:(function
        | Term.FunApp (FVar (v, _, _), args, _) -> (
            match Map.Poly.find fenv v with
            | Some (_, _, _, _, property) when Formula.is_bind property ->
                let _, env, phi, _ = Formula.let_bind property in
                let sub =
                  Map.of_list_exn
                  @@ List.map2_exn env args ~f:(fun (tvar, _) t -> (tvar, t))
                in
                Some (Formula.subst sub phi)
            | _ -> None)
        | _ -> None)

  let defined_atom_formula_of polarity (fenv : t) phi =
    assert (Formula.is_atom phi);
    if Map.Poly.is_empty fenv then phi
    else
      let property = property_of fenv phi in
      if Formula.is_true property then
        if polarity then phi else Formula.mk_neg phi
      else if polarity then Formula.mk_and property phi
      else Formula.mk_neg @@ Formula.mk_imply property phi

  (* assume phi is nnf *)
  let rec defined_formula_of_aux (fenv : t) = function
    | Formula.Atom _ as phi -> defined_atom_formula_of true fenv phi
    | UnaryOp (Not, phi1, _) -> defined_atom_formula_of false fenv phi1
    | BinaryOp (op, phi1, phi2, info) ->
        Formula.mk_binop ~info op
          (defined_formula_of_aux fenv phi1)
          (defined_formula_of_aux fenv phi2)
    | Bind (binder, env, phi1, info) ->
        Formula.mk_bind ~info binder env (defined_formula_of_aux fenv phi1)
    | LetRec (funcs, phi1, info) ->
        Formula.mk_letrec ~info
          (Formula.map_funcs ~f:(defined_formula_of_aux fenv) funcs)
          (defined_formula_of_aux fenv phi1)
    | LetFormula (tvar, sort, def, body, info) ->
        Formula.mk_let_formula ~info tvar sort (*ToDo*) def
          (defined_formula_of_aux fenv body)

  let defined_formula_of (fenv : t) phi =
    if Map.Poly.is_empty fenv then phi
    else defined_formula_of_aux fenv @@ Formula.nnf_of phi

  let str_of t =
    String.concat_map_list ~sep:"\n" (Map.Poly.to_alist t)
      ~f:(fun (v, (params, _, def, is_rec, prop)) ->
        sprintf "%s %s %s = %s where %s"
          (if is_rec then "let rec" else "let")
          (Ident.name_of_tvar v)
          (String.concat_map_list ~sep:" " params ~f:(fun (x, s) ->
               sprintf "(%s:%s)" (Ident.name_of_tvar x) (Term.str_of_sort s)))
          (Term.str_of def) (Formula.str_of prop))
end

and DTEnv :
  (Type.DTEnvType
    with type flag := Datatype.flag
     and type datatype := Datatype.t
     and type dtfunc := Datatype.func
     and type formula := Formula.t) = struct
  type t = (string, Datatype.t) Map.Poly.t

  let mk_empty () = Map.Poly.empty
  let declaration_key name = Sexp.to_string (Sexp.List [Sexp.Atom "declaration"; Sexp.Atom name])
  let look_up_dt env name =
    match Map.Poly.find env (declaration_key name) with
    | Some _ as found -> found
    | None ->
        Option.filter (Map.Poly.find env name) ~f:(fun dt ->
            String.equal (Datatype.name_of dt) name)

  let normalize_keys env =
    Map.Poly.fold env ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
        let name = Datatype.name_of data in
        let key =
          if String.equal key name || String.equal key (declaration_key name)
          then declaration_key name else Datatype.instance_key data
        in
        match Map.Poly.find acc key with
        | None -> Map.Poly.set acc ~key ~data
        | Some old when Stdlib.compare old data = 0 -> acc
        | Some _ -> failwith ("duplicate definition of the datatype " ^ name))

  (* the specification of [look_up_func]: the first datatype in key order that
     has a constructor of that name, else a selector of it (constructors and
     selectors in their declared order).  A scan of every constructor and
     selector of every datatype, run once per symbol occurrence by the SMT-LIB
     reader and the solver interfaces. *)
  let look_up_func_scan t name =
    Map.Poly.fold t ~init:None ~f:(fun ~key:_ ~data:dt -> function
      | Some _ as ret -> ret
      | None -> (
          match Datatype.look_up_func dt name with
          | Some func -> Some (dt, func)
          | None -> None))

  (* An index of [look_up_func_scan]'s answers for one environment, built in
     one pass over it and cached by the environment's physical identity (an
     environment is an immutable map, so an index never goes stale; a new one
     is a new value).  On a 25 MB input with a few hundred datatypes the scan
     was a quarter of the reading time.  Built in the scan's own order and
     keeping the first entry per name, so a name answers what the scan
     answers.  A datatype whose definition is not among its own group
     ([Datatype.conses_of] raises on it) stops the index there: a name found
     before it answers as before, and every other name falls back to the scan,
     which raises where it raised.  The cache holds the last few environments,
     shared by every domain; an index is never written after it is
     published. *)
  type func_index = {
    env : t;
    funcs : (string, Datatype.t * Datatype.func) Hashtbl.t;
    complete : bool;
  }

  let func_indexes : func_index list Atomic.t = Atomic.make []
  let func_index_cache_size = 8

  let build_func_index t =
    let funcs = Hashtbl.create (module String) in
    let add name entry = ignore (Hashtbl.add funcs ~key:name ~data:entry) in
    let complete =
      Map.Poly.fold_until t ~init:()
        ~f:(fun ~key:_ ~data:dt () ->
          match Datatype.conses_of dt with
          | exception exn_ when not (Common.Timer.is_async exn_) -> Stop false
          | conses ->
              List.iter conses ~f:(fun cons ->
                  add (Datatype.name_of_cons cons) (dt, Datatype.FCons cons));
              List.iter conses ~f:(fun cons ->
                  List.iter (Datatype.sels_of_cons cons) ~f:(fun sel ->
                      add (Datatype.name_of_sel sel) (dt, Datatype.FSel sel)));
              Continue ())
        ~finish:(fun () -> true)
    in
    { env = t; funcs; complete }

  let func_index t =
    let cached = Atomic.get func_indexes in
    match List.find cached ~f:(fun idx -> phys_equal idx.env t) with
    | Some idx -> idx
    | None ->
        let idx = build_func_index t in
        Atomic.set func_indexes
          (idx :: List.take cached (func_index_cache_size - 1));
        idx

  let look_up_func t name =
    if Map.Poly.is_empty t then None
    else
      let idx = func_index t in
      match Hashtbl.find idx.funcs name with
      | Some _ as ret -> ret
      | None -> if idx.complete then None else look_up_func_scan t name

  let look_up_dt_by_cons_name t name =
    match look_up_func t name with Some (dt, _) -> Some dt | None -> None

  let name_is_cons t name =
    match look_up_func t name with
    | Some (_, func) -> Datatype.is_fcons func
    | _ -> false

  let name_is_sel t name =
    match look_up_func t name with
    | Some (_, func) -> Datatype.is_fsel func
    | _ -> false

  let name_is_func t name =
    match look_up_func t name with Some _ -> true | _ -> false

  let str_of t =
    String.concat_map_list ~sep:"\n" (Map.to_alist t) ~f:(snd >> Datatype.str_of)

  let update_dt t dt =
    let name = Datatype.name_of dt in
    let t =
      match Map.Poly.find t name with
      | Some old when String.equal (Datatype.name_of old) name ->
          Map.Poly.remove t name
      | _ -> t
    in
    Map.Poly.set t ~key:(declaration_key name) ~data:dt

  let update_dts t dt =
    List.fold_left (Datatype.dts_of dt) ~init:t ~f:(fun env dt1 ->
        update_dt env @@ Datatype.update_name dt @@ Datatype.name_of_dt dt1)

  (* [hide t names] is [t] without every entry whose datatype is named in
     [names], under whatever key it is held: its declaration and every
     instance of it.  It is how a type declaration hides an earlier datatype
     of the same name (OCaml's shadowing, where a later [type t = ...] is a new
     type and the name [t] denotes it in the code after it): the environment
     maps a name to one datatype, so the earlier one has to leave before the
     later one can be entered, or [force_merge] refuses the two as duplicate
     definitions.  Entries of other names are kept unchanged. *)
  let hide t names =
    if Set.is_empty names then t
    else
      Map.Poly.filter t ~f:(fun dt ->
          not (Set.mem names (Datatype.name_of dt)))

  (* Name the datatype rather than the function.  Two definitions for one name
     is a real error and the reader has to be told WHICH name, because the
     input that provokes it is a file with dozens of generated datatypes and
     the bare word "force_merge" leaves no way to find it. *)
  (* one level into the FIELD SORTS as well, because the ordinary printer writes
     a datatype-valued field as its NAME.  Two copies of one datatype whose
     nested definitions differ -- a sort substituted inside one of them and not
     the other -- then print identically, which is how a difference the merge
     rejects can be invisible in the message reporting it. *)
  let deep_str_of dt =
    sprintf "%s || nested: %s" (Datatype.str_of dt)
    @@ String.concat ~sep:" ; "
    @@ List.concat_map (Datatype.conses_of dt) ~f:(fun cons ->
           List.filter_map (Datatype.sels_of_cons cons) ~f:(fun sel ->
               match Datatype.sort_of_sel dt sel with
               | T_dt.SDT d -> Some (Datatype.str_of d)
               | _ -> None))

  (* Two copies of one datatype are compared by [Stdlib.compare], which skips a
     physically shared subvalue, rather than by [Stdlib.( = )], which walks it
     whole even then.  A datatype holds no floating-point number, so the two
     agree wherever [( = )] returns at all; where it raises -- a sort holding a
     Base set, whose comparator is a closure -- the comparison skips the
     physically shared comparator and answers.  The merge runs at every node of a formula
     and the datatypes of a generated input are large, so the walk was most of
     the cost of collecting a formula's datatypes. *)
  let force_merge env1 env2 =
    Map.force_merge
      ~equal:(fun dt1 dt2 -> phys_equal dt1 dt2 || Stdlib.compare dt1 dt2 = 0)
      ~catch_dup:(fun (name, dt1, dt2) ->
        (* and print BOTH definitions, because the name is what the two have in
           common and the difference is the whole question.  The merge compares
           them structurally, so they can differ in the members of the mutually
           recursive group, in the order of those members, or in a field sort --
           and which of those it is decides whether the cause is a substitution
           that reached one copy and not the other, or two constructions of the
           same group that were never meant to meet. *)
        failwith
        @@ sprintf "duplicate definition of the datatype %s\n  <1> %s\n  <2> %s"
             name
             (String.prefix (deep_str_of dt1) 900)
             (String.prefix (deep_str_of dt2) 900))
      (normalize_keys env1) (normalize_keys env2)

  (* The specification of [of_formula]: the datatypes a formula mentions,
     collected bottom-up, one map per node merged with its children's by
     [force_merge].  Every map built here is keyed by [Datatype.instance_key],
     so the key normalisation inside [force_merge] recomputes each key it
     already has, and a formula of n nodes over k datatypes renormalises and
     compares O(n k) entries; on a generated input of hundreds of datatypes
     that was most of the time spent making a problem from it.  Kept as the
     reference [of_formula] is tested against. *)
  let rec ref_of_sort = function
    | T_dt.SDT dt when Datatype.is_undef dt -> ref_of_sorts (Datatype.params_of dt)
    | T_dt.SDT dt ->
        let params = Datatype.params_of dt in
        let full_name =
          Datatype.instance_key dt
        in
        force_merge (ref_of_sorts params) @@ Map.Poly.singleton full_name dt
    | T_array.SArray (index, elem) -> ref_of_sorts [ index; elem ]
    | T_seq.SSeq elem | T_ref.SRef elem -> ref_of_sort elem
    | T_tuple.STuple elems | T_dt.SUS (_, elems) -> ref_of_sorts elems
    | _ -> Map.Poly.empty

  and ref_of_sorts =
    List.fold ~init:Map.Poly.empty ~f:(fun ret sort ->
        force_merge ret @@ ref_of_sort sort)

  let rec ref_of_term = function
    (* A nested datatype needs the same registration and conflict check as an
       immediate one; omitting it can let later name lookup select another type. *)
    | Term.Var (_, sort, _) -> ref_of_sort sort
    | Term.FunApp (T_dt.DTSel (_, dt, ret_sort), ts, _) ->
        ref_of_sort (T_dt.SDT dt)
        |> force_merge (ref_of_sort ret_sort)
        |> force_merge @@ ref_of_terms ts
    | Term.FunApp (T_dt.DTCons (_, args, dt), ts, _) ->
        ref_of_sort (T_dt.SDT dt)
        |> force_merge (ref_of_sorts args)
        |> force_merge @@ ref_of_terms ts
    | Term.FunApp (T_bool.Formula phi, _, _) -> ref_of_formula phi
    | Term.FunApp (FVar (_, sargs, sret), ts, _) ->
        force_merge (ref_of_sorts (sargs @ [ sret ])) (ref_of_terms ts)
    | Term.FunApp (_, ts, _) as term ->
        force_merge (ref_of_terms ts) @@ ref_of_sort (Term.sort_of term)
    | _ -> Map.Poly.empty

  and ref_of_terms =
    List.fold_left ~init:Map.Poly.empty ~f:(fun ret term ->
        force_merge ret @@ ref_of_term term)

  and ref_of_atom = function
    | Atom.App (Predicate.Psym (T_dt.IsCons (_, dt)), [ t ], _) ->
        force_merge (ref_of_term t) @@ ref_of_sort (T_dt.SDT dt)
    | Atom.App (_, ts, _) -> ref_of_terms ts
    | _ -> Map.Poly.empty

  and ref_of_formula phi =
    Formula.fold phi
      ~f:
        (object
           method fatom atom = ref_of_atom atom
           method fnot r1 = r1
           method fand r1 r2 = force_merge r1 r2
           method for_ r1 r2 = force_merge r1 r2
           method fimply r1 r2 = force_merge r1 r2
           method fiff r1 r2 = force_merge r1 r2
           method fxor r1 r2 = force_merge r1 r2
           method fbind _ _ r1 = r1

           method fletrec funcs r1 =
             Map.force_merge_list
               (r1 :: List.map funcs ~f:(fun def -> def.Formula.body))

           method flet _ _ def body = force_merge body (ref_of_term def)
        end)

  let of_formula_by_merges = ref_of_formula

  (* [of_formulas phis] is the merge of the [of_formula_by_merges] of each of
     [phis]; it collects into one map instead: each datatype occurrence is
     looked up under its instance key and either added, or checked equal to the
     one already there exactly as [force_merge] checks it (physically equal, or
     [Stdlib.compare] says equal) and refused with the same message otherwise.
     The map is the one [of_formula_by_merges] builds whenever that one returns:
     both hold, for each instance key met, a datatype structurally equal to every
     occurrence under that key.  The contribution of [of_sort (SDT dt)] depends
     on [dt] alone, so an occurrence physically equal to one already collected
     (the reader shares a datatype's value between the terms of its sort) is
     skipped without recomputing its key; the recently collected ones are kept
     in a short list searched by physical equality.
     A compound term met again is skipped once the walk has met
     [share_after] compound terms: the walk only adds entries to the map, a
     term's entries depend on the term alone, and an entry once added is never
     replaced, so a second walk of a term physically the same as one walked
     finds every one of its entries present and equal and adds nothing; nor
     can it raise, since the first walk of it did not.  So the map and any
     failure are those of the full walk.  Why: a formula built by
     substitution shares its arguments' terms and is a tree exponentially
     larger than its graph of values, and the walk walked the tree.
     Walked terms are keyed by physical identity and hashed by address, so a
     lookup costs a constant; a term the collector moved is only walked again.
     A structural key ([Stdlib.compare], a hash of the first nodes met
     breadth first) put the subterms of one deep chain -- distinct terms that
     agree near their roots -- into one bucket and compared down the chain at
     every probe: on a termination input this collection took 87 s of a
     ranking test against 0.12 s without the table. *)
  let share_after = 2048

  module ShareTbl = Stdlib.Hashtbl.Make (struct
    type t = Term.t

    let equal = Stdlib.( == )
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  let of_formulas phis =
    let acc = ref Map.Poly.empty in
    let compound = ref 0 in
    let walked = ShareTbl.create 0 in
    (* [true] when [t] was walked already (and is now marked walked);
       [false] when it must be walked: before [share_after] compound terms,
       or the first time this value is met *)
    let seen_term t =
      incr compound;
      !compound > share_after
      &&
      if ShareTbl.mem walked t then true
      else (
        ShareTbl.replace walked t ();
        false)
    in
    let recent = Array.create ~len:32 None in
    let next = ref 0 in
    let seen dt =
      Array.exists recent ~f:(function
        | Some dt' -> phys_equal dt dt'
        | None -> false)
    in
    let remember dt =
      recent.(!next) <- Some dt;
      next := (!next + 1) % Array.length recent
    in
    let add key dt =
      match Map.Poly.find !acc key with
      | None -> acc := Map.Poly.set !acc ~key ~data:dt
      | Some old when phys_equal old dt || Stdlib.compare old dt = 0 -> ()
      | Some old ->
          failwith
          @@ sprintf
               "duplicate definition of the datatype %s\n  <1> %s\n  <2> %s"
               key
               (String.prefix (deep_str_of old) 900)
               (String.prefix (deep_str_of dt) 900)
    in
    let rec sort = function
      | T_dt.SDT dt when Datatype.is_undef dt -> sorts (Datatype.params_of dt)
      | T_dt.SDT dt ->
          if not (seen dt) then (
            sorts (Datatype.params_of dt);
            add (Datatype.instance_key dt) dt;
            remember dt)
      | T_array.SArray (index, elem) -> sorts [ index; elem ]
      | T_seq.SSeq elem | T_ref.SRef elem -> sort elem
      | T_tuple.STuple elems | T_dt.SUS (_, elems) -> sorts elems
      | _ -> ()
    and sorts l = List.iter l ~f:sort in
    let rec term t =
      match t with
      | (Term.FunApp (_, _ :: _, _) | Term.FunApp (T_bool.Formula _, [], _))
        when seen_term t ->
          ()
      | _ -> term_node t
    and term_node = function
      | Term.Var (_, s, _) -> sort s
      | Term.FunApp (T_dt.DTSel (_, dt, ret_sort), ts, _) ->
          sort (T_dt.SDT dt);
          sort ret_sort;
          terms ts
      | Term.FunApp (T_dt.DTCons (_, args, dt), ts, _) ->
          sort (T_dt.SDT dt);
          sorts args;
          terms ts
      | Term.FunApp (T_bool.Formula phi, _, _) -> formula phi
      | Term.FunApp (FVar (_, sargs, sret), ts, _) ->
          sorts sargs;
          sort sret;
          terms ts
      | Term.FunApp (_, ts, _) as t ->
          terms ts;
          sort (Term.sort_of t)
      | _ -> ()
    and terms l = List.iter l ~f:term
    and atom = function
      | Atom.App (Predicate.Psym (T_dt.IsCons (_, dt)), [ t ], _) ->
          term t;
          sort (T_dt.SDT dt)
      | Atom.App (_, ts, _) -> terms ts
      | _ -> ()
    and formula phi =
      Formula.fold phi
        ~f:
          (object
             method fatom a = atom a
             method fnot () = ()
             method fand () () = ()
             method for_ () () = ()
             method fimply () () = ()
             method fiff () () = ()
             method fxor () () = ()
             method fbind _ _ () = ()
             method fletrec _ () = ()
             method flet _ _ def () = term def
          end)
    in
    List.iter phis ~f:formula;
    !acc

  let of_formula phi = of_formulas [ phi ]
end

and Rand :
  (Type.RandType
    with type formula := Formula.t
     and type term := Term.t
     and type termSubst := TermSubst.t) = struct
  type t =
    | Uniform of Term.t * Term.t
    | Gauss of Term.t * Term.t
    | IntUniform of Term.t * Term.t

  let terms_of = function
    | Uniform (t1, t2) | Gauss (t1, t2) | IntUniform (t1, t2) -> [ t1; t2 ]

  let mk_uniform t1 t2 = Uniform (t1, t2)
  let mk_gauss t1 t2 = Gauss (t1, t2)
  let mk_int_uniform t1 t2 = IntUniform (t1, t2)
  let let_uniform = function Uniform (t1, t2) -> (t1, t2) | _ -> assert false
  let let_gauss = function Gauss (t1, t2) -> (t1, t2) | _ -> assert false

  let let_int_uniform = function
    | IntUniform (t1, t2) -> (t1, t2)
    | _ -> assert false

  let subst map = function
    | Uniform (t1, t2) -> mk_uniform (Term.subst map t1) (Term.subst map t2)
    | Gauss (t1, t2) -> mk_gauss (Term.subst map t1) (Term.subst map t2)
    | IntUniform (t1, t2) ->
        mk_int_uniform (Term.subst map t1) (Term.subst map t2)

  let subst_sorts map = function
    | Uniform (t1, t2) ->
        Uniform (Term.subst_sorts map t1, Term.subst_sorts map t2)
    | Gauss (t1, t2) -> Gauss (Term.subst_sorts map t1, Term.subst_sorts map t2)
    | IntUniform (t1, t2) ->
        IntUniform (Term.subst_sorts map t1, Term.subst_sorts map t2)

  let subst_conts map = function
    | Uniform (t1, t2) ->
        Uniform (Term.subst_conts map t1, Term.subst_conts map t2)
    | Gauss (t1, t2) -> Gauss (Term.subst_conts map t1, Term.subst_conts map t2)
    | IntUniform (t1, t2) ->
        IntUniform (Term.subst_conts map t1, Term.subst_conts map t2)

  let subst_opsigs map = function
    | Uniform (t1, t2) ->
        Uniform (Term.subst_opsigs map t1, Term.subst_opsigs map t2)
    | Gauss (t1, t2) ->
        Gauss (Term.subst_opsigs map t1, Term.subst_opsigs map t2)
    | IntUniform (t1, t2) ->
        IntUniform (Term.subst_opsigs map t1, Term.subst_opsigs map t2)

  let sort_of = function
    | Uniform (_, _) -> T_real.SReal
    | Gauss (_, _) -> T_real.SReal
    | IntUniform (_, _) -> T_int.SInt

  let str_of = function
    | Uniform (t1, t2) ->
        sprintf "Uniform(%s, %s)" (Term.str_of t1) (Term.str_of t2)
    | Gauss (t1, t2) ->
        sprintf "Gauss(%s, %s)" (Term.str_of t1) (Term.str_of t2)
    | IntUniform (t1, t2) ->
        sprintf "IntUniform(%s, %s)" (Term.str_of t1) (Term.str_of t2)

  let rename map = function
    | Uniform (t1, t2) -> Uniform (Term.rename map t1, Term.rename map t2)
    | Gauss (t1, t2) -> Gauss (Term.rename map t1, Term.rename map t2)
    | IntUniform (t1, t2) -> IntUniform (Term.rename map t1, Term.rename map t2)

  (*Invariant: t1 <= t2*)
  let mk_uniform_bounds vars = function
    | Uniform (t1, t2) ->
        Formula.and_of @@ List.concat
        @@ List.map vars ~f:(fun var ->
            let t = Term.mk_var var T_real.SReal in
            [ Formula.leq t1 t; Formula.leq t t2 ])
    | IntUniform (t1, t2) ->
        Formula.and_of @@ List.concat
        @@ List.map vars ~f:(fun var ->
            let t = Term.mk_var var T_int.SInt in
            [ Formula.leq t1 t; Formula.leq t t2 ])
    (* The remaining distribution is the Gaussian, whose support is the whole
       line, so there are no bounds to emit.  This used to be a bare
       [assert false], which said neither which distribution was at fault nor
       why it has no bounds. *)
    | Gauss _ ->
        failwith
          "a probabilistic variable is constrained here by the bounds of its \
           distribution, and a Gaussian has none: only a uniform or an \
           integer-uniform distribution can be bounded this way"
end

type model = (sort_bind * Term.t option) list

(** THE VALUE OF A FUNCTION IN A MODEL, kept apart from [model].

    A solver's model interprets a declaration of arity greater than zero by a
    finite table plus a default: [f(a1) = v1, ..., f(ak) = vk, else e(x)], where
    the default may mention the arguments.  [model] has no slot for such a
    value on purpose.  A model is applied to a formula by [Formula.subst], which
    can map a function symbol only to another symbol, and every consumer of a
    model reads a function's missing value as "any function" -- the don't-care
    reading turns it into a fresh dummy, and the filters that drop a solver's
    own helpers ([div0], [mod0], [array-ext]) recognise exactly that absent
    value.  Putting the value into [model] would change what every one of them
    does, so a caller that wants a function's value asks for it separately and
    applies it with [subst_formula]/[subst_term] below, which rewrite each
    APPLICATION rather than the symbol.

    Contract: [params] are distinct variables, fresh for everything else in the
    value; [entries] are closed argument tuples of [params]' sorts with closed
    results; [default] may mention [params] and nothing else free.  The entries
    are read in order and the first whose arguments match wins, which is how
    the solver's table reads (its entries are pairwise distinct anyway). *)
module FunValue = struct
  type t = {
    params : sort_env_list;
    entries : (Term.t list * Term.t) list;
    default : Term.t;
  }

  let str_of fv =
    sprintf "fun (%s) -> [%s] else %s"
      (String.concat_map_list ~sep:", " fv.params ~f:(fun (x, _) ->
           Ident.name_of_tvar x))
      (String.concat_map_list ~sep:"; " fv.entries ~f:(fun (args, v) ->
           sprintf "(%s) |-> %s"
             (String.concat_map_list ~sep:", " args ~f:Term.str_of)
             (Term.str_of v)))
      (Term.str_of fv.default)

  (** The value of [fv] at [args], as an [ite] chain over the entries ending in
      the default with its parameters replaced by [args].  Requires as many
      arguments as parameters. *)
  let apply fv args =
    let default =
      Term.subst
        (Map.Poly.of_alist_exn @@ List.zip_exn (List.map ~f:fst fv.params) args)
        fv.default
    in
    List.fold_right fv.entries ~init:default ~f:(fun (eargs, v) acc ->
        T_bool.ifte
          (Formula.and_of @@ List.map2_exn args eargs ~f:Formula.eq)
          v acc)

  (* Rewrites bottom-up, so an application nested in another one's arguments is
     replaced first.  A function name is a global symbol and no binder of this
     tree binds one, so entering binders is safe here; the only terms
     introduced are the value's own, whose free variables are the parameters
     [apply] replaces and a model's elements of uninterpreted sorts, constants
     named [<sort>!val!<k>] by the solver that no binder of a problem binds. *)
  let rewrite_app vals t =
    if Term.is_fvar_app t then
      let f, _, _, args, _ = Term.let_fvar_app t in
      match Map.Poly.find vals f with
      | Some fv when List.length args = List.length fv.params -> apply fv args
      | _ -> t
    else t

  (** Replace every application of a function [vals] interprets by its value. *)
  let subst_term (vals : (Ident.tvar, t) Map.Poly.t) t =
    if Map.Poly.is_empty vals then t
    else Term.map_term true ~f:(rewrite_app vals) t

  let subst_formula (vals : (Ident.tvar, t) Map.Poly.t) phi =
    if Map.Poly.is_empty vals then phi
    else Formula.map_term ~f:(rewrite_app vals) phi
end

(** A model as text, one [name |-> value] per entry.  An entry with no value
    prints as [*] ("any value"), unless [fun_values] holds a decoded function
    value of the same name and structural sort (including datatype instance
    parameters and definitions), which is then printed in its place: the
    value Z3 chose for that function in the model the entries came from.  Only
    the text changes; the model itself still carries no value for a
    function. *)
let str_of_model ?(fun_values : (sort_bind * FunValue.t) list = []) model =
  String.concat_map_list ~sep:", " model ~f:(function
    | (Ident.Tvar tvar, s), None -> (
        match
          List.find_map fun_values ~f:(fun ((Ident.Tvar f, s'), fv) ->
              if
                String.equal f tvar
                && (try
                      Sexp.equal (Datatype.structural_sort_key s)
                        (Datatype.structural_sort_key s')
                    with exn_ when not (Common.Timer.is_async exn_) -> false)
              then Some fv
              else None)
        with
        | Some fv -> sprintf "%s |-> %s" tvar (FunValue.str_of fv)
        | None -> sprintf "%s |-> *" tvar)
    | (Ident.Tvar tvar, _), Some value ->
        sprintf "%s |-> %s" tvar (Term.str_of value))

module UTermEnv = struct
  type t = {
    term_to_tvar : (Term.t, Ident.tvar * Formula.t Set.Poly.t) Hashtbl.Poly.t;
    tvar_to_term : (Ident.tvar, Term.t * Formula.t Set.Poly.t) Hashtbl.Poly.t;
  }

  let create () : t =
    {
      term_to_tvar = Hashtbl.Poly.create ();
      tvar_to_term = Hashtbl.Poly.create ();
    }

  let clone t =
    {
      term_to_tvar = Hashtbl.Poly.copy t.term_to_tvar;
      tvar_to_term = Hashtbl.Poly.copy t.tvar_to_term;
    }

  let is_empty t = Hashtbl.Poly.is_empty t.term_to_tvar

  let set t term tvar constrs =
    Hashtbl.Poly.set t.term_to_tvar ~key:term ~data:(tvar, constrs);
    Hashtbl.Poly.set t.tvar_to_term ~key:tvar ~data:(term, constrs)

  let of_term t term =
    match Hashtbl.Poly.find t.term_to_tvar term with
    | Some (tvar, constrs) -> (tvar, constrs)
    | None ->
        let tvar = Ident.Tvar (sprintf "|%s|" (Term.str_of term)) in
        let constrs = Set.Poly.empty in
        set t term tvar constrs;
        (tvar, constrs)

  let of_tvar t = Hashtbl.Poly.find_exn t.tvar_to_term

  let add_constr_by_term t term phi =
    let tvar, constrs =
      match Hashtbl.Poly.find t.term_to_tvar term with
      | Some (tvar, constrs) -> (tvar, constrs)
      | None -> (Ident.Tvar (sprintf "|%s|" (Term.str_of term)), Set.Poly.empty)
    in
    let constrs' = Set.add constrs phi in
    set t term tvar constrs'

  let add_constr_by_tvar t tvar phi =
    let term, constrs = Hashtbl.Poly.find_exn t.tvar_to_term tvar in
    let constrs' = Set.add constrs phi in
    set t term tvar constrs'

  let update_by_model t (model : model) =
    List.iter model ~f:(function
      | (tvar, _), Some term -> (
          try
            let t1, _ = of_tvar t tvar in
            add_constr_by_tvar t tvar @@ Formula.eq t1 term
          with exn_ when not (Common.Timer.is_async exn_) -> ())
      | (_, _), _ -> ())

  let to_sub t =
    Map.Poly.of_alist_exn @@ Hashtbl.Poly.to_alist
    @@ Hashtbl.Poly.map t.tvar_to_term ~f:fst

  (* assumed phi is simplifyed*)
  let subst_formula t phi =
    if is_empty t then phi
    else
      Formula.map_term phi ~f:(fun term ->
          if Term.is_uninterpreted_term term then
            Term.mk_var (fst @@ of_term t term) (Term.sort_of term)
          else term)

  let to_formula t =
    if is_empty t then Formula.mk_true ()
    else
      Formula.and_of @@ Set.to_list
      @@ Hashtbl.Poly.fold t.tvar_to_term ~init:Set.Poly.empty
           ~f:(fun ~key:_ ~data:(_, constrs) ret -> Set.union constrs ret)

  let to_neg_formula t =
    Formula.and_of @@ List.map ~f:Formula.mk_neg @@ Set.to_list
    @@ Hashtbl.Poly.fold t.tvar_to_term ~init:Set.Poly.empty
         ~f:(fun ~key:_ ~data:(_, constrs) ret -> Set.union constrs ret)

  let str_of t =
    Hashtbl.Poly.fold t.tvar_to_term ~init:""
      ~f:(fun ~key:tvar ~data:(term, constrs) ret ->
        sprintf "%s\n %s <=> %s :\n  %s" ret (Term.str_of term)
          (Ident.name_of_tvar tvar)
          (String.concat_map_set ~sep:"\n  " ~f:Formula.str_of constrs))
end

(* THE FIRST CONSTRUCTOR APPLICATION WHOSE ARGUMENT SORTS DISAGREE WITH ITS
   DATATYPE'S DECLARATION, as a message, or [None].

   Nothing in the representation prevents an ill-sorted term: a variable carries
   whatever sort it was built with, a substitution is keyed by name and does not
   compare sorts, and an equation between two terms does not either.  So a term
   that puts a list where an element belongs is an ordinary value until a solver
   sees it, and then the run ends with "Sort mismatch at argument #1 for function
   (declare-fun cons ...)" somewhere far from where the term was built -- the
   backtrace points at the conversion, not at the producer.

   Reasoning backwards from that backtrace is what this exists to replace.
   Called at each site that builds a value -- the places a resolution phase
   derives an example, say -- it names the site on its first run, and checking a
   site's INPUT as well as its output narrows the producer to one function.
   Three explanations were argued about for an hour before this was written, all
   three wrong.

   It is not called anywhere yet, and the two reasons are worth knowing.  It
   costs a traversal per value, so switching it on is a measurement rather than a
   default; and an instrumented run is not the program -- with a build of this
   compiled in, one input answered in two seconds three times over, and without
   it used its whole budget three times, the difference being the fresh-name
   counter that the probe's own calls had moved.  What it should get is a gate
   that means CHECK rather than PRINT; the two this tree has are both about
   printing. *)
let rec ill_sorted_cons_in_term t =
  match t with
  | Term.FunApp (T_dt.DTCons (name, _, dt), args, _) -> (
      let expected =
        try List.map ~f:(fun sort -> Sexp.to_string (Datatype.structural_sort_key sort))
          @@ Datatype.sorts_of_cons_name dt name
        with exn_ when not (Common.Timer.is_async exn_) -> []
      in
      let actual =
        List.map args ~f:(fun a ->
            try Sexp.to_string (Datatype.structural_sort_key (Term.sort_of a))
            with exn_ when not (Common.Timer.is_async exn_) -> "?")
      in
      if
        List.length expected = List.length actual
        && not (List.equal String.equal expected actual)
      then
        Some
          (sprintf "%s expects [%s] but got [%s] in %s" name
             (String.concat ~sep:"; " expected)
             (String.concat ~sep:"; " actual)
             (Term.str_of t))
      else List.find_map args ~f:ill_sorted_cons_in_term)
  | Term.FunApp (_, args, _) -> List.find_map args ~f:ill_sorted_cons_in_term
  | _ -> None

let ill_sorted_cons_in_atom atm =
  List.find_map (Set.to_list @@ Atom.terms_of atm) ~f:ill_sorted_cons_in_term

let ill_sorted_cons_in_formula phi =
  List.find_map (Set.to_list @@ Formula.terms_of phi) ~f:ill_sorted_cons_in_term

let remove_dontcare_elem ?(freshvar = false) ((x, s), v) =
  ( x,
    match v with
    | None ->
        if
          freshvar && (not @@ Sort.is_arrow s)
          (* A don't-care becomes a FRESH VARIABLE rather than a dummy value,
             so that an example built from this model says "any value here"
             instead of pinning an arbitrary one -- which is what lets two
             examples that mean the same thing meet.

             This carried a comment blaming the solver for "ignoring
             constraints involving uninterpreted functions and returning don't
             care", and that is not what happens.  Measured: asked for a model
             of `f 1 = 5 and c = f 1`, Z3 4.15.2 returns `c = 5` and an
             interpretation for `f`; the only don't-care in the model this
             library then reports is `f` itself, and THAT one is made here --
             the model reader lists every declaration of arity greater than
             zero with no value (its interpretation is read separately, as a
             [FunValue.t], by a caller that asks for it).  So the value a constrained constant needs does arrive;
             the generalisation above is a deliberate mechanism, not a repair
             for someone else's defect. *)
        then Term.mk_var (Ident.mk_fresh_dontcare (Ident.name_of_tvar x)) s
        else Term.mk_dummy s
    | Some t -> t )

let remove_dontcare ?(freshvar = false) =
  List.filter ~f:(function
    (* The division, modulo and array-extensionality helpers a solver adds to
       its own model are dropped: nothing here can use a function value, and
       their names are the solver's rather than the problem's.

       These carried "bug of model generation of z3 4.8.8?".  They are not.
       Measured on Z3 4.15.2, a model of `div x y = 3 and mod x y = 1` contains
       `div0` and `mod0` WITH interpretations; they arrive here without one
       because the model reader lists every declaration of arity greater than
       zero with no value, a function's interpretation being read separately
       as a [FunValue.t] by the callers that want it.  So the entries are worth
       dropping -- a function with no value is no use here -- and the reason
       is ours; this filter matches on that absent value, which is why the
       function values are not put into [model]. *)
    | (Ident.Tvar "div0", Sort.SArrow (_, _)), None -> false
    | (Ident.Tvar "mod0", Sort.SArrow (_, _)), None -> false
    | (Ident.Tvar "array-ext", Sort.SArrow (_, _)), None -> false
    | _ -> true)
  >> List.map ~f:(remove_dontcare_elem ~freshvar)

(* the magnitudes of the numeric literals a formula mentions.  BY ABSOLUTE
   VALUE, because the problems these sets are built from have been normalized
   and a solver's model values have not: normalization moves a constant to the
   other side of a relation, so a program saying [x = 10] contributes [-10], and
   a set built from a problem whose source literals are 0, 1, 2, 10 and 20 comes
   out as {-20, -10, -2, -1, 0, 1}.  Compared as written, every value the
   program states looks invented, which is the inverse of the intended reading;
   the magnitude is what survives the rewriting. *)
let abs_num_literals_of_formula phi =
  Set.Poly.filter_map
    (Formula.filtered_terms_of phi ~f:(function
      | Term.FunApp ((T_int.Int _ | T_real.Real _), [], _) -> true
      | _ -> false))
    ~f:(function
      | Term.FunApp (T_int.Int n, [], _) -> Some (Q.of_bigint (Z.abs n))
      | Term.FunApp (T_real.Real r, [], _) -> Some (Q.abs r)
      | _ -> None)

(* a rewriting that replaces the numeric leaves a problem does not state by
   fresh parameters, leaving the rest of the term alone.  Returns a closure
   because the parameters are shared across everything one caller rewrites: one
   parameter per distinct value, so two positions a model made equal stay equal.

   A model assigns a value to every variable its query constrains whether or not
   the constraint FORCES it, and marks only what it chose to mark, so nothing in
   a model separates a number the program states from one the solver picked.
   This is a heuristic for that question, and what makes the result sound
   whichever way it guesses is that the caller keeps the constraint the value
   came from as the derived example's guard: the fresh parameter appears there
   exactly where it appears in the arguments, and the model's own value
   witnesses that the instance applies.  A caller that DISCHARGES that
   constraint instead of carrying it may not use this.

   THE GRANULARITY IS LOAD BEARING and is measured: deciding per variable --
   keep the model's value or open the whole variable -- reaches a fifth of the
   arbitrariness on a Rust-derived corpus, because the values are structured.
   Over 20 s of one run, 214 assignments were an invented number, 470 a stated
   one, and 924 a compound value with invented numbers inside it, which no
   per-variable test can touch.  Hence the rewriting goes into the term.

   [map_term_no_binders] does not descend through the two function symbols that
   bind (an embedded formula and an array lambda), which is the conservative
   direction: a leaf inside a binder keeps its value. *)
let make_generaliser ~stated =
  let opened = Stdlib.Hashtbl.create 16 in
  let param q sort =
    match Stdlib.Hashtbl.find_opt opened q with
    | Some t -> t
    | None ->
        let t = Term.mk_var (Ident.mk_fresh_dontcare "gen") sort in
        Stdlib.Hashtbl.add opened q t;
        t
  in
  fun v ->
    Term.map_term_no_binders v ~f:(function
      | Term.FunApp (T_int.Int n, [], _) as t ->
          let q = Q.of_bigint (Z.abs n) in
          if Set.mem stated q then t else param q T_int.SInt
      | Term.FunApp (T_real.Real r, [], _) as t ->
          let q = Q.abs r in
          if Set.mem stated q then t else param q T_real.SReal
      | t -> t)

let ref_dtenv = Atomic.make @@ DTEnv.mk_empty ()
let get_dtenv () = Atomic.get ref_dtenv

(* A pass that must REPLACE these environments for the duration of a query --
   rather than merge into them, which is what [update_dtenv] below does -- can
   be run by only one domain at a time.  Two would have the second install its
   datatypes over the first's, or restore the originals out from under it, and
   terms would afterwards be read against constructors that are not theirs.
   Merging is not the alternative for such a pass: two definitions of one name
   is exactly the duplicate it would have to reject.  So such a pass asks here
   whether it is alone, and declines when it is not.

   Taking it is NON-BLOCKING on purpose.  A pass that waited would deadlock,
   because the work it brackets can start domains that reach the same pass.
   Failing to take it costs whatever that pass would have found and cannot cost
   correctness, so the caller's decline must be its "concluded nothing" answer
   and never its "refuted" one. *)
type env_bracket_claim = unit ref

let env_bracket : env_bracket_claim option Atomic.t = Atomic.make None (* global-ok: process-wide nonblocking ownership of process-global environments *)
let make_env_bracket_claim () = ref ()

let try_enter_env_bracket_claim claim =
  Atomic.compare_and_set env_bracket None (Some claim)

let leave_env_bracket_claim claim =
  match Atomic.get env_bracket with
  | Some owner as state when phys_equal owner claim ->
      ignore (Atomic.compare_and_set env_bracket state None : bool)
  | None | Some _ -> ()

(* Compatibility for callers that only probe the bracket and release it in
   the same synchronous scope.  Exception-safe scopes use a private claim. *)
let synchronous_env_bracket_claim = make_env_bracket_claim ()
let try_enter_env_bracket () =
  try_enter_env_bracket_claim synchronous_env_bracket_claim
let leave_env_bracket () = leave_env_bracket_claim synchronous_env_bracket_claim

(* Blind overwrite: whatever another domain has registered is dropped.
   Parse/constraint-generation callers use this before solver domains exist.
   Finite-instance scopes also use it for temporary installation/restoration
   under [env_bracket]. That bracket coordinates cooperating scopes, not
   arbitrary readers or [update_dtenv] writers. Other solver-time registration
   must use [update_dtenv] below, which retries with compare-and-set. *)
let set_dtenv env = Atomic.set ref_dtenv (DTEnv.normalize_keys env)

(* read-modify-write on the process-global environment; solver domains call
   this concurrently through Z3interface.z3_dtenv_of_formula, so retry with
   compare-and-set instead of a plain [set] that could drop the other
   domain's update *)
(* The last global environment seen to be its own key normalisation (the
   same keys, physically the same datatypes).  [DTEnv.normalize_keys] is a
   function of the immutable map, so the fact holds of that value for good;
   any domain may overwrite the slot, and whatever it holds was certified. *)
let dtenv_normalised : DTEnv.t option Atomic.t = Atomic.make None

(* OCaml's predefined datatypes, which [init_dtenv] seeds into every process
   whatever its input language, by name and constructor names.  The
   constructor names identify a seeded entry: its sort parameter is a fresh
   variable, so a structural comparison with a second copy fails. *)
let seeded_builtin_conses =
  [ ("unit", [ "()" ]); ("option", [ "None"; "Some" ]); ("list", [ "[]"; "::" ]) ]

let is_seeded_builtin dt =
  match
    List.Assoc.find seeded_builtin_conses ~equal:String.equal
      (Datatype.name_of dt)
  with
  | None -> false
  | Some conses -> (
      (* as sets: [add_cons] does not keep the declared order *)
      try
        List.equal String.equal
          (List.sort conses ~compare:String.compare)
          (List.sort ~compare:String.compare
             (List.map (Datatype.conses_of dt) ~f:Datatype.name_of_cons))
      with exn_ when not (Common.Timer.is_async exn_) -> false)

(* The names of the seeded built-ins that [incoming] defines otherwise while
   [old] still holds the seeded definition.  A built-in that the input never
   declared is not the input's: an SMT-LIB file declaring its own [list] or
   [option] means that datatype by the name, so the seed must give way to it,
   as an OCaml type declaration hides an earlier type of the same name.
   Without this the merge refused the two definitions and every such input
   ended in an uncaught failure instead of a verdict.  A name whose entries
   are not the seed on the old side is not touched: two different
   definitions the input itself brings stay a refusal. *)
let overridden_builtins old (incoming : DTEnv.t) =
  Map.Poly.fold incoming ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
      let name = Datatype.name_of data in
      if
        List.Assoc.mem seeded_builtin_conses ~equal:String.equal name
        && (not (Set.mem acc name))
        && (not (is_seeded_builtin data))
        && Map.Poly.exists old ~f:(fun dt ->
               String.(Datatype.name_of dt = name) && is_seeded_builtin dt)
      then Set.add acc name
      else acc)

let rec update_dtenv (dtenv : DTEnv.t) =
  let old = get_dtenv () in
  let overridden = overridden_builtins old dtenv in
  if not (Set.is_empty overridden) then (
    (* the seeded definition and every instance of it leave first, as in
       [shadow_dtenv]; the next update finds no seed of that name *)
    let merged = DTEnv.force_merge (DTEnv.hide old overridden) dtenv in
    if not (Atomic.compare_and_set ref_dtenv old merged) then
      update_dtenv dtenv)
  else
  (* Declaration-name entries stay available to readers. Collected instances use
     tagged keys and cannot overwrite another instance with the same display. *)
  (* When [old] is its own key normalisation (the same keys and physically
     the same datatypes) and every entry [dtenv] brings is already there
     under its normalised key, with a datatype the merge would accept as the
     same (physically or structurally equal, the merge's own test), the merge
     gives [old]'s bindings again, so [old] is kept as it is: the environment
     stays physically the same value, which is what the memos keyed by its
     identity need -- the totality certificate's memo compared the whole
     environment structurally on every certified answer because each update
     had rebuilt it.  Both normalisations are computed as the merge computes
     them, so this raises exactly where the merge would.  [old]'s test is
     remembered for the last environment that passed it ([dtenv_normalised]):
     a value that passed once neither raises nor fails on it again, and
     normalising the whole global environment cost about as much as the rest
     of a datatype refresh, paid at every conversion of every formula. *)
  let incoming = DTEnv.normalize_keys dtenv in
  let old_is_normalised =
    (match Atomic.get dtenv_normalised with
     | Some certified -> phys_equal certified old
     | None -> false)
    ||
    let normal =
      Map.Poly.equal phys_equal (DTEnv.normalize_keys old) old
    in
    if normal then Atomic.set dtenv_normalised (Some old);
    normal
  in
  if
    old_is_normalised
    && Map.Poly.for_alli incoming ~f:(fun ~key ~data ->
           match Map.Poly.find old key with
           | Some dt -> phys_equal dt data || Stdlib.compare dt data = 0
           | None -> false)
  then ()
  else
    let merged = DTEnv.force_merge old dtenv in
    if not (Atomic.compare_and_set ref_dtenv old merged) then update_dtenv dtenv

(* [shadow_dtenv names dtenv] registers [dtenv] as [update_dtenv] does, after
   removing from the global environment every datatype named in [names]
   ([DTEnv.hide]).  The caller is a type declaration of those names, and
   [dtenv] holds their new definitions under the names.

   Contract: afterwards a lookup of a name of [names] finds the new definition
   and never the hidden one; every other entry is the merge of the two
   environments, refused as [update_dtenv] refuses it.  What it does NOT give:
   two datatypes of one name inside one solver query.  A constraint generated
   before the declaration may still carry the hidden definition in its sorts,
   and a query mixing it with the new one is refused when its datatypes are
   collected ([DTEnv.of_formulas] names the clash) -- a refusal, never a
   query read against the wrong constructors.  Retries with compare-and-set,
   as [update_dtenv]. *)
let rec shadow_dtenv names (dtenv : DTEnv.t) =
  let old = get_dtenv () in
  let merged = DTEnv.force_merge (DTEnv.hide old names) dtenv in
  if not (Atomic.compare_and_set ref_dtenv old merged) then
    shadow_dtenv names dtenv

let init_dtenv () =
  set_dtenv
    (DTEnv.mk_empty ()
    |> Map.Poly.add_exn ~key:"unit" ~data:(Datatype.mk_unit_dt ())
    |> Map.Poly.add_exn ~key:"option" ~data:(Datatype.mk_option_dt ())
    (* |> Map.Poly.add_exn ~key:"exn" ~data:(Datatype.mk_exn_dt ()) *)
    |> Map.Poly.add_exn ~key:"list" ~data:(Datatype.mk_list_dt ()))

let _ = init_dtenv ()
let ref_fenv = Atomic.make @@ FunEnv.mk_empty ()
let get_fenv () = Atomic.get ref_fenv

let () =
  Atomic.set defined_fvar_lookup (fun x -> Map.Poly.mem (get_fenv ()) x)

(* READING A MODEL: BY NAME AND SORT, NEVER BY NAME ALONE.

   A solver's model describes every symbol its context knows.  The Z3 contexts
   are pooled and reused, and an instance's context keeps the declarations of
   every query that ran on it; clause variables are named [x0], [x1], ... per
   clause, so one name exists at two sorts in one context (measured: [x0 : X]
   and [x0 : int] in one run, every query on the same instance) and a model can
   offer a name at a sort the query never used it at, or at two sorts at once.
   A reader that finds an entry by NAME then gets a value of the wrong sort --
   an example built on [cons nil (cons $1 nil)], a list where a list's element
   belongs, which denotes nothing; a refutation drawn from it refutes nothing,
   and the run ended in a sort mismatch when the term reached a solver again.

   So every read goes through the accessors below, which match the name AND the
   sort (compared as printed: a sort can be a datatype, and polymorphic compare
   does not order those reliably).  An entry at another sort is not evidence
   about the variable asked for; it is treated exactly as an absent entry, "the
   model says nothing", which every reader already handles (a default, a dummy,
   a fresh don't-care).  Where no name occurs at two sorts the accessors answer
   what a lookup by name answered.

   Contract of [model_find model (x, s)]: [None] when [model] has no entry
   [(x, s')] with [s'] printing as [s]; otherwise [Some v] for the FIRST such
   entry, [v = None] meaning the entry is declared and left unassigned.  Never
   returns a value of an entry whose sort differs from [s].

   Whole-model readers (a model applied as a substitution) use [model_subst]
   with the sort environment of what the substitution is applied to; a reader
   that wants the raw list for display only may iterate it.
   [script/check_model_lookups.sh] fails on a by-name scan of a model outside
   this file. *)
(* The collision census, off unless COAR_COUNT_MODEL_COLLISIONS is set: how
   often a read by name and sort finds the name only at another sort (a read by
   name alone would have taken that value), and how often a model leaving the
   Z3 interface or restricted to a target lost an entry for that reason.
   Printed to stderr at exit.  The counters are atomic because readers run in
   parallel domains. *)
let count_model_collisions =
  Stdlib.(Sys.getenv_opt "COAR_COUNT_MODEL_COLLISIONS" <> None)

let model_lookups = Atomic.make 0
let model_lookups_other_sort_only = Atomic.make 0
let model_restricts = Atomic.make 0
let model_restricts_dropping = Atomic.make 0
let query_models = Atomic.make 0
let query_models_dropping = Atomic.make 0
let query_model_entries_dropped = Atomic.make 0

(* of those, the entries whose name the query uses (at another sort): the
   lookups a reader of the query would have made at a wrong sort *)
let query_model_entries_dropped_in_query = Atomic.make 0

let print_model_collisions () =
    Out_channel.eprintf
      "model-collisions: lookups=%d other-sort-only=%d target-restricts=%d \
       target-restricts-dropping=%d z3-models=%d z3-models-dropping=%d \
       z3-entries-dropped=%d z3-entries-dropped-in-query=%d\n%!"
      (Atomic.get model_lookups)
      (Atomic.get model_lookups_other_sort_only)
      (Atomic.get model_restricts)
      (Atomic.get model_restricts_dropping)
      (Atomic.get query_models)
      (Atomic.get query_models_dropping)
      (Atomic.get query_model_entries_dropped)
      (Atomic.get query_model_entries_dropped_in_query)

(* at exit, and on SIGTERM (a run stopped by [timeout] is the common case of a
   census); only when the census is on *)
let () =
  if count_model_collisions then (
    Stdlib.at_exit print_model_collisions;
    Stdlib.Sys.set_signal Stdlib.Sys.sigterm
      (Stdlib.Sys.Signal_handle (fun _ -> Common.ProcessExit.exit 143)))

let model_find (model : model) ((x, s) : sort_bind) : Term.t option option =
  let want = lazy (Term.str_of_sort s) in
  let found =
    List.find_map model ~f:(fun ((y, s'), v) ->
        if
          Ident.tvar_equal x y
          && (phys_equal s s' || String.(Term.str_of_sort s' = Lazy.force want))
        then Some v
        else None)
  in
  if count_model_collisions then (
    Atomic.incr model_lookups;
    if
      Option.is_none found
      && List.exists model ~f:(fun ((y, _), _) -> Ident.tvar_equal x y)
    then Atomic.incr model_lookups_other_sort_only);
  found

(* [model_value model b]: the value [model] assigns [b] at [b]'s sort, [None]
   when it assigns none at that sort (absent, unassigned, or only at another
   sort). *)
let model_value model b = Option.join (model_find model b)

(* [model_restrict ~target model]: the entries of [model] that cannot be read
   at a wrong sort by a reader of [target]: an entry is dropped when [target]
   holds its name at another printed sort.  An entry whose name [target] does
   not mention is kept -- there is nothing of [target] to substitute it into,
   and filtering those out as well was tried at [model_subst] and cost an
   answer, because a variable the query did not constrain can still be one the
   target holds at the right sort.  Exact (the identity) when no name of
   [model] is held by [target] at another sort. *)
let model_restrict ~(target : sort_env_set) (model : model) : model =
  if Set.is_empty target || List.is_empty model then model
  else
    let names =
      Set.Poly.of_list @@ List.map model ~f:(fun ((x, _), _) -> x)
    in
    let target_sorts =
      Map.Poly.of_alist_multi
      @@ List.filter_map (Set.to_list target) ~f:(fun (x, srt) ->
             if Set.mem names x then Some (x, Term.str_of_sort srt) else None)
    in
    if Map.Poly.is_empty target_sorts then model
    else
      let kept =
        List.filter model ~f:(fun ((x, srt), _) ->
            match Map.Poly.find target_sorts x with
            | None -> true
            | Some ss -> List.mem ss (Term.str_of_sort srt) ~equal:String.equal)
      in
      if count_model_collisions then (
        Atomic.incr model_restricts;
        if List.length kept < List.length model then
          Atomic.incr model_restricts_dropping);
      kept

(* [model_assigned_subst ~target model]: the ASSIGNED entries of [model] as a
   substitution keyed by name, after [model_restrict ~target]; an entry the
   model leaves unassigned is left out rather than filled, and of two entries
   left for one name the first is kept.  [target] is the sort environment of
   what the substitution is applied to.  Exact (the first-binding substitution
   of the assigned entries) when no name collides with [target]. *)
let model_assigned_subst ~target model =
  Map.Poly.of_alist_reduce ~f:(fun first _ -> first)
  @@ List.filter_map (model_restrict ~target model) ~f:(function
       | (x, _), Some t -> Some (x, t)
       | _, None -> None)

(* [model_subst ~target model]: the model as a term substitution, keyed by
   name, for applying to terms whose free variables are [target] (the sort
   environment of what the substitution is APPLIED to, which need not be the
   query the model answered).  Two kinds of entries are dropped.  An entry
   [model_restrict ~target] drops, which is left over from an earlier query to
   a pooled solver.  An entry naming a function of the global function
   environment (a [define-fun-rec]) is that function's interpretation, which
   the theory fixes: it is not a variable, and substituting the model's value
   for it (a dummy when the model prints no value) replaced the defined
   function by an arbitrary one inside derived examples, which made a
   satisfiable recursive-function problem answer [unsat].  Of two entries left
   for one name the first is kept.  [freshvar] is passed to the fill-in
   [remove_dontcare]: an entry the solver left unassigned becomes a fresh
   don't-care variable rather than a dummy value, which keeps a derived example
   parametric.  Guarantees: every binding [x |-> v] has [v] built from an entry
   whose sort is the one [target] holds [x] at, when [target] holds [x]. *)
let model_subst ?(freshvar = false) ~target model =
  let fenv = get_fenv () in
  let model =
    List.filter model ~f:(fun ((x, _), _) -> not (Map.Poly.mem fenv x))
  in
  Map.Poly.of_alist_reduce ~f:(fun first _ -> first)
  @@ remove_dontcare ~freshvar
  @@ model_restrict ~target model

(* Blind overwrite, as [set_dtenv]: parse time only, [update_fenv] afterwards.
   Defined heads are read directly from this immutable map, so replacing an
   input also replaces the classification and no stale index survives. *)
let set_fenv fenv =
  Atomic.set ref_fenv fenv;
  Atomic.incr defined_fvars_version

(* Same shape as [update_dtenv]: retry with compare-and-set.  Names become
   defined only when the complete environment merge succeeds.  Two entries of
   one name must agree, with one exception: entries that differ only in the
   recorded property (the last component) keep the one already registered.  A
   property is a fact proved about the definition, and a pass may have
   strengthened it ([update_fenv_replacing]) before the input is read again in
   the same process, which then registers the definition with its original
   property; the definition is the same, so the stronger fact still holds of
   it.  Any other disagreement raises, as before. *)
let merge_fenv_keeping_properties (fenv : FunEnv.t) (old : FunEnv.t) =
  Map.Poly.merge_skewed fenv old
    ~combine:(fun ~key:_ ((p1, s1, b1, r1, _) as d1) ((p2, s2, b2, r2, _) as d2) ->
      if Stdlib.( = ) d1 d2 then d1
      else if Stdlib.( = ) (p1, s1, b1, r1) (p2, s2, b2, r2) then d2
      else failwith "force_merge")

let rec update_fenv fenv =
  let old = get_fenv () in
  let merged = merge_fenv_keeping_properties fenv old in
  if Atomic.compare_and_set ref_fenv old merged then
    Atomic.incr defined_fvars_version
  else update_fenv fenv

let init_fenv () = set_fenv @@ FunEnv.mk_empty ()

(* [datatypes_of_fenv fenv]: every datatype instance the entries of [fenv]
   mention in their formals, their results and their bodies, collected as
   [DTEnv.of_formulas] collects them (with the datatypes their parameters
   name).  Empty for an environment whose definitions are over integers,
   reals, booleans and arrays of those only.  Remembers its last answer by the
   physical identity of [fenv]: an environment is an immutable map, so the
   answer for that value never changes, and a solver asks it once per solver
   context it creates while the process-global environment rarely changes. *)
let datatypes_of_fenv_memo : (FunEnv.t * DTEnv.t) option Atomic.t =
  Atomic.make None

let datatypes_of_fenv (fenv : FunEnv.t) =
  match Atomic.get datatypes_of_fenv_memo with
  | Some (fenv', dts) when phys_equal fenv fenv' -> dts
  | _ ->
      let dts =
        if Map.Poly.is_empty fenv then DTEnv.mk_empty ()
        else
          DTEnv.of_formulas
          @@ Map.Poly.fold fenv ~init:[]
               ~f:(fun ~key ~data:(params, sret, body, _, _) acc ->
                 Formula.eq
                   (Term.mk_fvar_app key (List.map params ~f:snd) sret
                      (Term.of_sort_env params))
                   body
                 :: acc)
      in
      Atomic.set datatypes_of_fenv_memo (Some (fenv, dts));
      dts

(* [update_fenv] for entries that may already be present: each entry of
   [fenv] replaces the one of the same name, by the same compare-and-set
   retry, so it is safe after solver domains exist.  For a caller that
   changes an existing definition's recorded property (a proved lemma about
   it), which [update_fenv] refuses as a conflicting duplicate.
   It also registers, by [update_dtenv], every datatype instance the entries'
   signatures and bodies mention.  Every question to the SMT solver declares the
   datatypes of the process-global datatype environment and then every function
   of [fenv] it is handed; a solver-time pass that builds a function over an
   instance no formula has registered yet (a list of pairs, read off a
   predicate's signature) made the declaration of that function's body fail
   with "not found among the datatypes declared to the solver", raised out of
   an unrelated validity question.  Parse-time definitions ([update_fenv]) do
   not need this: the reader registers the datatypes of the declarations it
   reads.  Postcondition: the datatypes of each entry's formals, result and
   body are in [get_dtenv ()]. *)
let register_fenv_datatypes (fenv : FunEnv.t) =
  if not (Map.Poly.is_empty fenv) then update_dtenv (datatypes_of_fenv fenv)

let rec update_fenv_replacing fenv =
  register_fenv_datatypes fenv;
  let old = get_fenv () in
  let merged =
    Map.Poly.merge_skewed old fenv ~combine:(fun ~key:_ _ data -> data)
  in
  if Atomic.compare_and_set ref_fenv old merged then
    Atomic.incr defined_fvars_version
  else update_fenv_replacing fenv

(* The termination measures an SMT-LIB input declares for its recursive
   definitions, by function name: [(define-fun-rec f (x...) S (! body
   :decreases m))] records [m], an [Int] term over [f]'s formals.  A measure is
   a claim the input makes, not a fact: a consumer that relies on it must prove
   that every recursive call decreases it under the call's path condition while
   it is non-negative.  Each top-level reading starts with an empty map; a
   parsed constraint problem keeps that snapshot and reinstalls it while it is
   solved.  Child domains inherit the snapshot of the solve that spawned them. *)
let declared_measures_key :
    (Ident.tvar, Term.t) Map.Poly.t Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> Map.Poly.empty)

let get_declared_measures () = Domain.DLS.get declared_measures_key

let set_declared_measures measures =
  Domain.DLS.set declared_measures_key measures

let reset_declared_measures () = set_declared_measures Map.Poly.empty

let with_declared_measures measures ~f =
  let saved = get_declared_measures () in
  set_declared_measures measures;
  Common.Timer.protect ~finally:(fun () -> set_declared_measures saved) f

let add_declared_measure name measure =
  set_declared_measures
    (Map.Poly.set (get_declared_measures ()) ~key:name ~data:measure)

(* The lemmas an SMT-LIB input states about its recursive functions, each
   [forall ys. phi] stored as [(ys, phi)].  A user lemma is a CLAIM, never an
   assumption: a consumer may use one only after proving it of the standard
   interpretation (the lemma pass proves it by well-founded induction and
   records it as the function's property only then), and an unproved one is
   ignored.  So the list need not be specific to one input: a stale entry
   from another file can only be proved of the function it then names, which
   makes it true of that function.  Written at parse time with a
   compare-and-set merge that keeps one copy of each entry (a re-reading
   registers the same entries again), read-only afterwards. *)
let ref_user_lemmas : (sort_env_list * Formula.t) list Atomic.t = Atomic.make []

let get_user_lemmas () = List.rev (Atomic.get ref_user_lemmas)

let rec add_user_lemma ((env, phi) as lemma) =
  let old = Atomic.get ref_user_lemmas in
  let present =
    List.exists old ~f:(fun (env', phi') ->
        try Stdlib.(env = env' && phi = phi') with Invalid_argument _ -> false)
  in
  if
    (not present)
    && not (Atomic.compare_and_set ref_user_lemmas old (lemma :: old))
  then add_user_lemma lemma

(* The lemmas an SMT-LIB CHC input states about its predicates
   ([(set-info :coar-lemma phi)]), each a closed formula over the declared
   unknowns.  Like [ref_user_lemmas] these are CLAIMS: the one consumer (the
   relational proof search of MuCyc) proves each about the least solution
   before using it and drops the unproved ones, so a stale entry from another
   input can cost time but never an answer, and a lemma naming a predicate
   the problem lacks is refused there.  Appended at parse time with a
   compare-and-set (a re-reading registers the same entries again, and one
   copy of each is kept), read-only afterwards. *)
let ref_pred_lemmas : Formula.t list Atomic.t = Atomic.make []

let get_pred_lemmas () = List.rev (Atomic.get ref_pred_lemmas)

let rec add_pred_lemma phi =
  let old = Atomic.get ref_pred_lemmas in
  let present =
    List.exists old ~f:(fun phi' ->
        try Stdlib.(phi = phi') with Invalid_argument _ -> false)
  in
  if
    (not present)
    && not (Atomic.compare_and_set ref_pred_lemmas old (phi :: old))
  then add_pred_lemma phi

(* The non-recursive [define-fun] definitions of the last SMT-LIB input read
   in the current domain.
   The reader inlines them into the assertions and keeps only the recursive
   ones in [ref_fenv], so once parsing is done this is the only record of
   their bodies; the qualifier generation reads it to instantiate a
   definition at an unknown's own argument terms, where the inlined copies
   sit under binders the unknown does not see.  A parse replaces the current
   domain's value; child work inherits the complete parsed environment. *)
let inlined_defs_key =
  Domain.DLS.new_key ~split_from_parent:Fun.id (fun () -> FunEnv.mk_empty ())

let get_inlined_defs () = Domain.DLS.get inlined_defs_key
let set_inlined_defs defs = Domain.DLS.set inlined_defs_key defs

(* The assertions of the last SMT-LIB file read as a constraint problem in
   the current domain
   ([PCSP.Parser.from_smt2_file]), after sort inference and before any
   preprocessing.  A
   preprocessing step may remove a quantifier a clause stated (a negated
   universal premise is skolemised into free variables), so this is the only
   record of the quantified facts the input wrote; the Houdini pre-pass reads
   it to offer those facts as candidates.  A parse replaces only the current
   domain's record; a child inherits the complete record present at its spawn.

   The record is either the assertions as read or a digest of them that keeps
   only what the pre-pass reads: the maximal quantified subformulas that apply
   no unknown, in the order the pre-pass collects them, the maximal
   existential subformulas that apply no unknown, and the sorted integer
   literals.  The solver replaces the first by the second before it starts
   ([Houdini.Candidates.digest_input_assertions]), because the
   assertions as read are a whole copy of the input beside the problem built
   from it: on a generated input of thousands of clauses that copy was a third
   of the live heap through preprocessing.  A digest gives the pre-pass the
   same candidates, so which form is held changes no question asked.  Reading
   another file ([set_input_assertions]) replaces either form. *)
type input_assertions =
  | InputAsRead of Formula.t list
  | InputDigest of {
      quantified : Formula.t list;
      existentials : Formula.t list;
          (** the maximal existential subformulas that apply no unknown *)
      int_literals : Term.t list;
    }

let input_record_key =
  Domain.DLS.new_key ~split_from_parent:Fun.id (fun () -> InputAsRead [])

let get_input_record () = Domain.DLS.get input_record_key
let set_input_record record = Domain.DLS.set input_record_key record
let set_input_assertions phis = set_input_record (InputAsRead phis)

let with_input_record record f =
  let saved = get_input_record () in
  set_input_record record;
  Common.Timer.protect ~finally:(fun () -> set_input_record saved) f

let with_saved_input_record f = with_input_record (get_input_record ()) f

type term_subst_elem = Ident.tvar * Term.t
type term_subst_set = term_subst_elem Set.Poly.t
type term_subst_list = term_subst_elem list
type term_subst_map = (Ident.tvar, Term.t) Map.Poly.t
type func_subst_elem = Ident.tvar * (sort_env_list * Term.t)
type func_subst_set = func_subst_elem Set.Poly.t
type func_subst_list = func_subst_elem list
type func_subst_map = FuncSubst.t
type pred_subst_elem = Ident.pvar * (sort_env_list * Formula.t)
type pred_subst_set = pred_subst_elem Set.Poly.t
type pred_subst_list = pred_subst_elem list
type pred_subst_map = PredSubst.t

(* A term printed as its own tree rather than as the syntax it denotes:
   [FunApp(Add, Var(x, int), (int 1))] where [str_of] would give [x + 1].
   Nothing calls it, and that is what it is for -- when a pretty printer is
   what is hiding the problem, the structure is what has to be read.  Kept
   from work that only ever had it commented out. *)
(* DUBIOUS as code: a debugging printer with no caller, and its symbol case
   covers a handful of symbols and answers "Other" for the rest, so its
   output is not a faithful rendering of the term either. *)
let raw_str_of_fun_sym = function
  | T_array.AStore _ -> "AStore"
  | T_array.ASelect _ -> "ASelect"
  | T_array.AConst _ -> "AConst"
  | T_array.ALambda _ -> "ALambda"
  | FunCall s -> sprintf "(funcall %s)" s
  | FVar (tv, _, _) -> sprintf "(fvar %s)" (Ident.name_of_tvar tv)
  | T_int.Add -> "Add"
  | T_int.Sub -> "Sub"
  | T_int.Int z -> sprintf "(int %s)" (Z.to_string z)
  | _ -> "Other"

(* PORTED, UNCALLED -- see the note above [raw_str_of_fun_sym]. *)
let rec raw_str_of_term (t : Term.t) =
  match t with
  | Term.Var (tv, sort, _) ->
      sprintf "Var(%s, %s)" (Ident.name_of_tvar tv) (Term.str_of_sort sort)
  | Term.FunApp (sym, args, _) ->
      sprintf "FunApp(%s)"
      @@ String.concat ~sep:", "
      @@ (raw_str_of_fun_sym sym :: List.map args ~f:raw_str_of_term)
  | Term.LetTerm (tv, _, def, body, _) ->
      sprintf "LetTerm(%s, %s, %s)" (Ident.name_of_tvar tv)
        (raw_str_of_term def) (raw_str_of_term body)
