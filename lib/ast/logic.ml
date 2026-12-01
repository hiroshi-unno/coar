(* The higher-order term language: simply typed lambda terms with
   polymorphism ([TyApp], [TyLam]) and effect-annotated arrow sorts, in which
   constants, formulas, predicates and candidate solutions are all terms.
   The constraint solver's clauses, templates and candidate solutions live
   here; the parsers, the frontends and the solver interface use the
   first-order language [LogicOld].  The two are both load-bearing and are
   converted with [ExtTerm.of_old_*] and [ExtTerm.to_old_*]; the latter take
   two sort environments, the unknowns' and then the ordinary variables',
   and exchanging them is not a type error.

   Symbols ([sym]), sorts and literals are extensible variants: each theory
   module ([BoolTerm], [IntTerm], ..., [RegexTerm]) adds its constructors and
   [ExtTerm] includes them all, so a match on them can never be exhaustive
   and a new symbol fails at run time in every consumer that does not know
   it.

   Binding forms are [Bin] (lambda, the quantifiers and the fixpoint
   binders) and [Let].  [Term.subst] is capture-avoiding -- it renames every
   binder it passes, drawing names outside the input and substitution -- and
   simultaneous, and beta-reduces the redexes the substitution creates;
   [rename] is not capture-avoiding.  The faster forms beside it
   ([subst_sharing], [subst_up_to_bound_names], [subst_rename_on_capture])
   state, each in its own comment, how their result relates to [subst]'s.
   [fvs_of] counts neither a name of the process-global function
   environment nor a registered dummy term as free. *)
open Core
open Common.Ext
open Common.Util
open Common.Combinator

module Sort = struct
  type t = ..
  and e = ..
  and o = ..

  type c = { op_sig : o; val_type : t; cont_eff : e }
  type t += SVar of Ident.svar | SArrow of t * c | SForAll of Ident.svar * t
  type e += EVar of Ident.evar | Pure | Eff of c * c

  type o +=
    | OpSig of
        (string, t) ALMap.t
        * Ident.rvar option (* Some r: open / None: closed *)

  let empty_closed_opsig = OpSig (ALMap.empty, None)

  let is_empty_closed_opsig = function
    | OpSig (map, None) -> ALMap.is_empty map
    | _ -> false

  let is_empty_opsig = function
    | OpSig (map, _) -> ALMap.is_empty map
    | _ -> false

  let is_pure = function Pure -> true | _ -> false
  let is_eff = function Eff _ -> true | _ -> false
  let is_pure_triple c = is_pure c.cont_eff && is_empty_opsig c.op_sig
  let mk_cont_eff c1 c2 = Eff (c1, c2)
  let mk_fresh_svar () = SVar (Ident.mk_fresh_svar ())

  let mk_arrow ?(opsig = empty_closed_opsig) ?(cont = Pure) s1 s2 =
    SArrow (s1, { op_sig = opsig; val_type = s2; cont_eff = cont })

  let rec mk_fun = function
    | [ s ] -> s
    | s :: ss -> mk_arrow s (mk_fun ss)
    | _ -> assert false

  let mk_forall v sort = SForAll (v, sort)
  let is_arrow = function SArrow _ -> true | _ -> false

  let rec arity_of = function
    | SVar _ -> assert false
    | SArrow (_s, c) -> 1 + arity_of c.val_type
    | SForAll (_, s) -> arity_of s
    | _ -> 0 (* assert false*)

  let rec ret_of = function SArrow (_s, c) -> ret_of c.val_type | sort -> sort

  let rec args_of = function
    | SArrow (s, c) -> s :: args_of c.val_type
    | _ -> []

  let rec args_ret_of = function
    | SArrow (s, c) ->
        let args, ret = args_ret_of c.val_type in
        (s :: args, ret)
    | s -> ([], s)
end

type sort_bind = Ident.tvar * Sort.t
type sort_env_set = sort_bind Set.Poly.t
type sort_env_list = sort_bind list
type sort_env_map = (Ident.tvar, Sort.t) Map.Poly.t

(* Whether a failed variable lookup in [ExtTerm.to_old_*] prints the
   environments it searched (to stderr) before raising.  Off by default: some
   callers catch that failure as an ordinary outcome and retry, so the dump
   would flood a normal run's stderr; solvers turn it on when their
   configuration is verbose. *)
let print_unbound_envs = Stdlib.Domain.DLS.new_key (fun () -> false)

let print_unbound_envs_here () = Stdlib.Domain.DLS.get print_unbound_envs

let with_print_unbound_envs enabled f =
  let previous = print_unbound_envs_here () in
  Stdlib.Domain.DLS.set print_unbound_envs enabled;
  Exn.protect ~f ~finally:(fun () ->
      Stdlib.Domain.DLS.set print_unbound_envs previous)

let mk_fresh_sort_env_list : Sort.t list -> sort_env_list =
  List.map ~f:(fun sort -> (Ident.mk_fresh_tvar (), sort))

let sort_env_list_of_sorts ?(pre = "") sorts =
  let param_ident_count = ref 0 in
  let mk_param_ident () =
    incr param_ident_count;
    Ident.Tvar (pre ^ "x" ^ string_of_int !param_ident_count)
  in
  List.map sorts ~f:(fun sort -> (mk_param_ident (), sort))

let str_of_sort_env_list str_of_sort =
  String.concat_map_list ~sep:" " ~f:(fun (tvar, sort) ->
      String.paren
      @@ sprintf "%s: %s" (Ident.name_of_tvar tvar) (str_of_sort sort))

let str_of_sort_env_map str_of_sort =
  Map.Poly.to_alist >> str_of_sort_env_list str_of_sort

let str_of_term_subst str_of_term =
  Map.Poly.to_alist
  >> String.concat_map_list ~sep:"\n" ~f:(fun (tvar, term) ->
      sprintf "%s |-> %s" (Ident.name_of_tvar tvar) (str_of_term term))

type sym = ..
type termlit = ..
type termlit += FunLit of (termlit -> termlit) | SFunLit of (Sort.t -> termlit)
type info = ..
type info += Dummy
(*type info += ID of int*)

type binder = Mu | Nu | MuOrNu | Lambda | Forall | Exists

type term =
  | Var of Ident.tvar * info
  | Con of sym * info
  | App of term * term * info
  | Bin of binder * Ident.tvar * Sort.t * term * info
  | Let of Ident.tvar * Sort.t * term * term * info
  | TyApp of term * Sort.t * info
  | TyLam of Ident.svar * term * info

type term_bind = Ident.tvar * term
type term_subst_set = term_bind Set.Poly.t
type term_subst_list = term_bind list
type term_subst_map = (Ident.tvar, term) Map.Poly.t
type pred_subst_set = (sort_bind * term) Set.Poly.t
type pred_subst_list = (sort_bind * term) list
type pred_subst_map = (sort_bind, term) Map.Poly.t
type cand_map = (Ident.tvar, Sort.t * term) Map.Poly.t
type cand_list = (Ident.tvar * (Sort.t * term)) list
type model_elem = sort_bind * term option
type model = model_elem list

module type TermType = sig
  (** Sorts *)

  val open_arity_of_sym : (sym -> Sort.t) -> sym -> int

  val open_sort_of :
    (sym -> Sort.t) ->
    (Ident.svar * Sort.t -> Sort.t -> Sort.t) ->
    sort_env_map ->
    term ->
    Sort.t

  val open_head_sort_of :
    (sym -> Sort.t) ->
    (Ident.svar * Sort.t -> Sort.t -> Sort.t) ->
    sort_env_map ->
    term ->
    Sort.t
  (** [open_head_sort_of] returns what [open_sort_of] returns on every term it
      returns a sort for, reading only the spine: an application's argument and
      a [let]'s definition are not visited, since neither decides the result.
      Where [open_sort_of] raises because of such a subterm, this returns. *)

  val sym_sort_map : (sym, Sort.t) Map.Poly.t
  val arity_of_sym : sym -> int
  val sort_of_sym : sym -> Sort.t

  (** Printing *)

  val open_str_of_sort : (Sort.t -> string) -> Sort.t -> string
  val open_is_acompound : (Sort.t -> bool) -> Sort.t -> bool

  val open_str_of_sort_acompound :
    (Sort.t -> bool) -> (Sort.t -> string) -> Sort.t -> string
  val open_str_of : (Sort.t -> string) -> (sym -> string) -> term -> string
  val str_of_sym : sym -> string
  val str_of_termlit : termlit -> string
  val str_of_sort : Sort.t -> string
  val str_of : term -> string

  (** Construction *)

  val mk_var : Ident.tvar -> term
  val mk_con : sym -> term
  val mk_app : term -> term -> term
  val mk_apps : term -> term list -> term
  val mk_sym_app : sym -> term list -> term
  val mk_var_app : Ident.tvar -> term list -> term
  val mk_bind : binder -> Ident.tvar -> Sort.t -> term -> term
  val mk_binds : binder -> sort_env_list -> term -> term
  val mk_mixed_binds : (binder * Ident.tvar * Sort.t) list -> term -> term
  val let_quants : term -> (binder * Ident.tvar * Sort.t) list * term
  val num_binds : term -> int
  val mk_let : Ident.tvar -> Sort.t -> term -> term -> term
  val mk_tyapp : term -> Sort.t -> term
  val mk_tylam : Ident.svar -> term -> term
  val mk_lambda : sort_env_list -> term -> term

  (** Destruction *)

  val let_var : term -> Ident.tvar * info
  val let_con : term -> sym * info
  val let_app : term -> term * term * info
  val let_apps : term -> term * term list
  val let_sym_app : term -> sym * term list
  val let_var_app : term -> Ident.tvar * term list
  val let_bin : term -> binder * Ident.tvar * Sort.t * term * info
  val let_let : term -> Ident.tvar * Sort.t * term * term * info
  val let_tyapp : term -> term * Sort.t * info
  val let_tylam : term -> Ident.svar * term * info
  val let_lam : term -> sort_env_list * term

  (** Substitution *)

  val rename : Ident.tvar_map -> term -> term

  val rename_shared : Ident.tvar_map -> term -> term
  (** [rename_shared map t] equals [rename map t], with a subterm [t] reaches
      on several paths renamed once (a table for this call) *)

  val subst :
    ?beta_red:bool -> term_subst_map -> ?next:(term -> term) -> term -> term

  val multi_beta : bool Atomic.t
  (** [subst]'s reduction of a many-argument application in one traversal;
      on, and switched off only to compare in a test *)

  val multi_beta_taken : int Atomic.t

  val freshness_by_index : bool Atomic.t
  (** how [subst] and its relatives decide that a drawn bound name is new: by
      the largest generated number spelled in the input first (on), or by the
      set of every name spelled there (off, the default); the same names either
      way, see [substitution_freshness] *)

  val census_report : unit -> string
  (* the counts and seconds of the name censuses taken, under
     [COAR_CGEN_PROFILE] (an instrument) *)

  val largest_generated_index : term -> int
  (* an upper bound of the number of every generated name ([#tvar<k>])
     spelled in the term, -1 when none; the exact largest unless a bound was
     remembered for the term (see [substitution_freshness]) *)

  val largest_index_remembered : term -> int option
  (* the bound remembered for this physical term in this domain, if any; for
     a test that the memo keeps its entries across garbage collections *)
  val beta_reduction : ?next:(term -> term) -> term -> term
  val refresh : sort_env_map * term -> sort_env_map * term
  val unify : term -> term -> term_subst_map option

  (** Evaluation *)

  val open_assert_sort_check :
    (Sort.t -> termlit -> unit) -> Sort.t -> termlit -> unit

  val open_eval :
    (sym -> termlit) ->
    (termlit -> term) ->
    (sym, Sort.t) Map.Poly.t ->
    term ->
    termlit

  val is_termlit : termlit -> bool
  val of_termlit : termlit -> term
  val assert_sort_check : Sort.t -> termlit -> unit
  val eval_sym : sym -> termlit
  val eval : (sym, Sort.t) Map.Poly.t -> term -> termlit

  (** Observation *)

  val is_var : term -> bool
  val is_con : term -> bool
  val is_app : term -> bool
  val is_lam : term -> bool
  val is_bin : term -> bool
  val is_let : term -> bool
  val is_tyapp : term -> bool
  val is_tylam : term -> bool
  val is_var_app : term -> bool

  val svs_of :
    (sym -> Ident.svar_set) ->
    (Sort.t -> Ident.svar_set) ->
    term ->
    Ident.svar_set

  val occurs_free : Ident.tvar -> term -> bool
  val subst_sharing : (Ident.tvar, term) Map.Poly.t -> term -> term
  val subst_sharing_linear : (Ident.tvar, term) Map.Poly.t -> term -> term
  val subst_up_to_bound_names : term_subst_map -> term -> term
  val subst_rename_on_capture : term_subst_map -> term -> term
  val subst_up_to_bound_names_linear : term_subst_map -> term -> term
  val fvs_of : term -> Ident.tvar_set

  val fvs_within : (Ident.tvar -> bool) -> term -> Ident.tvar_set
  (** [fvs_of] cut down to the variables the predicate holds of, in one walk *)

  val fvs_of_shared : unit -> term -> Ident.tvar_set
  (** [fvs_of_shared ()] is [fvs_of] remembering each node's set by physical
      identity while the returned function lives *)

  val find : f:(term -> bool) -> term -> term option
  val pvar_of_atom : term -> Ident.tvar
  val ast_size : term -> int
  val ast_size_up_to : int -> term -> int

  val share_equal_subterms : term -> term
  (** [share_equal_subterms t] is a term equal to [t] ([Stdlib.( = )]) in which
      structurally equal subterms are one physical value (a hash-consed copy;
      the table lives for the call only).  Returns [t] itself if a node holds a
      value polymorphic comparison cannot compare (a function literal). *)

  val let_sort_env_of :
    term ->
    (Ident.tvar, Sort.t, Comparator.Poly.comparator_witness) Map.Poly.map

  val let_env_of : ?map:term_subst_map -> term -> term_subst_map

  (** Transformation *)

  val reduce_sort_map : sort_env_map * term -> sort_env_map * term
end

module Term : TermType = struct
  (** Sorts *)

  let open_arity_of_sym sort_of_sym sym = Sort.arity_of @@ sort_of_sym sym

  let rec open_sort_of sort_of_sym subst_sort var_env = function
    | Var (v, _) -> (
        try Map.Poly.find_exn var_env v
        with exn_ when not (Common.Timer.is_async exn_) ->
          failwith @@ Ident.name_of_tvar v ^ " not found")
    | Con (sym, _) -> sort_of_sym sym
    | App (t1, t2, _) -> (
        match
          ( open_sort_of sort_of_sym subst_sort var_env t1,
            open_sort_of sort_of_sym subst_sort var_env t2 )
        with
        | Sort.SArrow (_, c), _ when Sort.is_pure_triple c -> c.val_type
        | _ -> failwith "The sort of App is unmached")
    | Bin (bind, tvar, sort, term, _) -> (
        match bind with
        | Lambda ->
            let new_var_env = Map.Poly.add_exn var_env ~key:tvar ~data:sort in
            open_sort_of sort_of_sym subst_sort new_var_env term
        | _ -> failwith "The sort of Bin is not implemented yet")
    | Let (v, sort, t1, t2, _) ->
        if not Stdlib.(sort = open_sort_of sort_of_sym subst_sort var_env t1)
        then failwith "The sort of let-expression is wrong"
        else
          let new_var_env = Map.Poly.add_exn var_env ~key:v ~data:sort in
          open_sort_of sort_of_sym subst_sort new_var_env t2
    | TyApp (term, sort, _) -> (
        match term with
        | Con (sym, _) -> (
            match sort_of_sym sym with
            | Sort.SForAll (svar, s1) -> subst_sort (svar, sort) s1
            | _ -> failwith "TyApp can be used only for SForAll")
        | TyApp _ -> failwith "it is not implemented yet"
        | TyLam _ -> failwith "it is not implemented yet"
        | _ -> failwith "The sort of term cannot apply another sort")
    | TyLam _ -> failwith "it is not implemented yet"

  (* The sort of an application is the result sort of its function's sort,
     whatever the argument's sort is ([open_sort_of] computes the argument's
     sort and then returns [c.val_type] on both branches of its comparison),
     and a [let]'s sort is its body's.  So the spine decides the sort, and a
     caller that only needs the sort of a large term -- the conversion asks it
     at every [ite] and [case] node, of a whole branch -- need not walk the
     arguments, nor compare their sorts structurally at each application. *)
  let rec open_head_sort_of sort_of_sym subst_sort var_env = function
    | App (t1, _, _) -> (
        match open_head_sort_of sort_of_sym subst_sort var_env t1 with
        | Sort.SArrow (_, c) when Sort.is_pure_triple c -> c.val_type
        | _ -> failwith "The sort of App is unmached")
    | Bin (Lambda, tvar, sort, term, _) ->
        let new_var_env = Map.Poly.add_exn var_env ~key:tvar ~data:sort in
        open_head_sort_of sort_of_sym subst_sort new_var_env term
    | Let (v, sort, _, t2, _) ->
        let new_var_env = Map.Poly.add_exn var_env ~key:v ~data:sort in
        open_head_sort_of sort_of_sym subst_sort new_var_env t2
    | term -> open_sort_of sort_of_sym subst_sort var_env term

  let sym_sort_map = Map.Poly.empty
  let sort_of_sym = Map.Poly.find_exn sym_sort_map
  let arity_of_sym = open_arity_of_sym sort_of_sym

  (** Printing *)

  let str_of_binder = function
    | Mu -> "Mu"
    | Nu -> "Nu"
    | MuOrNu -> "MuOrNu"
    | Lambda -> "Lam"
    | Forall -> "forall"
    | Exists -> "exists"

  let rec open_str_of str_of_sort str_of_sym = function
    | Var (Ident.Tvar id, _) -> String.paren id
    | Con (sym, _) -> String.paren (str_of_sym sym)
    | App (t1, t2, _) ->
        String.paren
        @@ sprintf "%s, %s"
             (open_str_of str_of_sort str_of_sym t1)
             (open_str_of str_of_sort str_of_sym t2)
    | Bin (bind, Ident.Tvar id, sort, t1, _) ->
        sprintf "%s %s:%s. (%s)" (str_of_binder bind) id (str_of_sort sort)
          (open_str_of str_of_sort str_of_sym t1)
    | Let (Ident.Tvar id, sort, t1, t2, _) ->
        sprintf "Let %s:%s = %s (%s)" id (str_of_sort sort)
          (open_str_of str_of_sort str_of_sym t1)
          (open_str_of str_of_sort str_of_sym t2)
    | TyApp (term, sort, _) ->
        sprintf "%s[%s]"
          (String.paren @@ open_str_of str_of_sort str_of_sym term)
          (str_of_sort sort)
    | TyLam (Ident.Svar s, term, _) ->
        sprintf "%s. %s" s
          (String.paren @@ open_str_of str_of_sort str_of_sym term)

  let rec open_str_of_sort str_of_sort = function
    | Sort.SVar (Ident.Svar s) -> s
    | Sort.SArrow (s, c) ->
        sprintf "(%s) -> %s%s%s"
          (open_str_of_sort str_of_sort s)
          (if Sort.is_empty_opsig c.op_sig then "" else "_ |> ")
          (open_str_of_sort str_of_sort c.val_type)
          (if Sort.is_pure c.cont_eff then "" else " / _")
    | Sort.SForAll (Ident.Svar v, s) ->
        String.paren
        @@ sprintf "forall %s. %s" v (open_str_of_sort str_of_sort s)
    | sort -> str_of_sort sort

  (* The parameterised form of the printer above: [is_acompound] says which
     sorts have to be parenthesised when they appear inside a compound one, so a
     theory can decide that -- an array, say -- without this function knowing
     about it.  Preserved beside the printer rather than replacing it, since
     every caller of that one passes no predicate. *)
  let open_is_acompound is_acompound = function
    | Sort.SVar _ -> false
    | Sort.SArrow (_, _) | Sort.SForAll (_, _) -> true
    | sort -> is_acompound sort

  (* Sort printing parameterised by which sorts need parentheses as an
     argument. Added for the array work; the existing printers are untouched
     and nothing uses this yet. *)
  let rec open_str_of_sort_acompound is_acompound str_of_sort sort =
    let paren s =
      if open_is_acompound is_acompound sort then String.paren s else s
    in
    match sort with
    | Sort.SVar (Ident.Svar s) -> s
    | Sort.SArrow (s, c) ->
        paren
        @@ sprintf "(%s) -> %s%s%s"
             (open_str_of_sort_acompound is_acompound str_of_sort s)
             (if Sort.is_empty_opsig c.op_sig then "" else "_ |> ")
             (open_str_of_sort_acompound is_acompound str_of_sort c.val_type)
             (if Sort.is_pure c.cont_eff then "" else " / _")
    | Sort.SForAll (Ident.Svar v, s) ->
        String.paren
        @@ sprintf "forall %s. %s" v
             (open_str_of_sort_acompound is_acompound str_of_sort s)
    | sort -> paren (str_of_sort sort)

  let str_of_sym _ = failwith "Term.str_of_sym"
  let str_of_termlit _ = failwith "Term.str_of_termlit"
  let str_of_sort _ = failwith "Term.str_of_sort"
  let str_of = open_str_of str_of_sort str_of_sym

  (** Construction *)

  let info_id_count = ref 0

  (*let get_info_id () = incr info_id_count; !info_id_count*)
  let mk_var var =
    incr info_id_count;
    Var (var, Dummy (*ID (get_info_id ())*))

  let mk_con sym =
    incr info_id_count;
    Con (sym, Dummy (*ID (get_info_id ())*))

  let mk_app t1 t2 =
    incr info_id_count;
    App (t1, t2, Dummy (*ID (get_info_id ())*))

  let mk_apps t ts = List.fold ~f:mk_app ~init:t ts
  let mk_sym_app sym args = mk_apps (mk_con sym) args
  let mk_var_app var args = mk_apps (mk_var var) args

  let mk_bind bind var sort term =
    incr info_id_count;
    Bin (bind, var, sort, term, Dummy (*ID (get_info_id ())*))

  let mk_let var sort t1 t2 =
    incr info_id_count;
    Let (var, sort, t1, t2, Dummy (*ID (get_info_id ())*))

  let mk_tyapp term sort =
    incr info_id_count;
    TyApp (term, sort, Dummy (*ID (get_info_id ())*))

  let mk_tylam svar term =
    incr info_id_count;
    TyLam (svar, term, Dummy (*ID (get_info_id ())*))

  let mk_lambda args term =
    List.fold_right args ~init:term ~f:(Tuple2.uncurry @@ mk_bind Lambda)

  (** Destruction *)

  let let_var = function Var (var, info) -> (var, info) | _ -> assert false
  let let_con = function Con (sym, info) -> (sym, info) | _ -> assert false

  let let_app = function
    | App (t1, t2, info) -> (t1, t2, info)
    | _ -> assert false

  let rec let_apps = function
    | App (t1, t2, _) ->
        let t, ts = let_apps t1 in
        (t, ts @ [ t2 ])
    | t -> (t, [])

  let let_sym_app t =
    let t, ts = let_apps t in
    match t with Con (sym, _) -> (sym, ts) | _ -> assert false

  let let_var_app t =
    let t, ts = let_apps t in
    match t with Var (x, _) -> (x, ts) | _ -> assert false

  let let_bin = function
    | Bin (bind, var, sort, term, info) -> (bind, var, sort, term, info)
    | _ -> assert false

  let let_let = function
    | Let (var, sort, t1, t2, info) -> (var, sort, t1, t2, info)
    | _ -> assert false

  let let_tyapp = function
    | TyApp (term, sort, info) -> (term, sort, info)
    | _ -> assert false

  let let_tylam = function
    | TyLam (svar, term, info) -> (svar, term, info)
    | _ -> assert false

  let let_lam =
    let rec aux args = function
      | Bin (Lambda, tvar, sort, term, _) -> aux ((tvar, sort) :: args) term
      | term -> (List.rev args, term)
    in
    aux []

  (* The quantifier prefix, outermost first, and the body under it -- the
     analogue of [let_lam] for [Forall] and [Exists].  A term that is a lambda
     abstraction over a quantified body is taken apart by the two in turn. *)
  let let_quants =
    let rec aux args = function
      | Bin (((Forall | Exists) as b), tvar, sort, term, _) ->
          aux ((b, tvar, sort) :: args) term
      | term -> (List.rev args, term)
    in
    aux []

  (* How many binders of any kind a term begins with. *)
  let rec num_binds = function Bin (_, _, _, t, _) -> 1 + num_binds t | _ -> 0

  (** Observation *)

  let is_var = function Var (_, _) -> true | _ -> false
  let is_con = function Con (_, _) -> true | _ -> false
  let is_app = function App (_, _, _) -> true | _ -> false
  let is_lam = function Bin (Lambda, _, _, _, _) -> true | _ -> false
  let is_bin = function Bin (_, _, _, _, _) -> true | _ -> false
  let is_let = function Let (_, _, _, _, _) -> true | _ -> false
  let is_tyapp = function TyApp (_, _, _) -> true | _ -> false
  let is_tylam = function TyLam (_, _, _) -> true | _ -> false

  let rec is_var_app = function
    | Var (_, _) -> true
    | App (t, _, _) -> is_var_app t
    | _ -> false

  let svs_of svs_of_sym svs_of_sort term =
    let rec aux ~next = function
      | Var (_, _) -> next Set.Poly.empty
      | Con (sym, _) -> next @@ svs_of_sym sym
      | App (t1, t2, _) ->
          aux t1 ~next:(fun svs1 ->
              aux t2 ~next:(fun svs2 -> next @@ Set.union svs1 svs2))
      | Bin (_, _, sort, t1, _) ->
          aux t1 ~next:(fun svs ->
              next @@ Set.Poly.union_list [ svs; svs_of_sort sort ])
      | Let (_, sort, t1, t2, _) ->
          aux t1 ~next:(fun svs1 ->
              aux t2 ~next:(fun svs2 ->
                  next @@ Set.Poly.union_list [ svs1; svs2; svs_of_sort sort ]))
      | TyApp (term, _, _) | TyLam (_, term, _) -> aux term ~next
    in
    aux term ~next:Fn.id

  (* Does [x] occur free in [term]?  [Set.mem (fvs_of t) x] answers the same
     question by building the whole set first; this stops at the first
     occurrence and allocates nothing, which matters where the question is
     asked once per term per elimination round. *)
  let rec occurs_free x = function
    | Var (var, _) ->
        Stdlib.(var = x)
        && (not (LogicOld.is_dummy_term var None))
        && (not @@ Map.Poly.mem (LogicOld.get_fenv ()) var)
    | Con (_, _) -> false
    | App (t1, t2, _) -> occurs_free x t1 || occurs_free x t2
    | Bin (_, var, _, t, _) -> Stdlib.(var <> x) && occurs_free x t
    | Let (var, _, t1, t2, _) ->
        occurs_free x t1 || (Stdlib.(var <> x) && occurs_free x t2)
    | TyApp (t, _, _) | TyLam (_, t, _) -> occurs_free x t

  (* The free term variables of [term]: every [Var] not bound by an enclosing
     binder of [term], less the dummy terms and the names of the
     process-global function environment.  A [Bin] binds its variable in its
     body; a [Let] binds its variable in its body only, its definition being
     outside the name's scope (as in SMT-LIB's [let], and as [rename], [subst]
     and [occurs_free] read it), so in [let x = x + 1 in b] the definition's
     [x] is free.  Guarantees [Set.mem (fvs_of t) x] iff [occurs_free x t]. *)
  let fvs_of term =
    let rec aux ~next = function
      | Var (var, _) ->
          if
            LogicOld.is_dummy_term var None
            || Map.Poly.mem (LogicOld.get_fenv ()) var
          then next Set.Poly.empty
          else next @@ Set.Poly.singleton var
      | Con (_, _) -> next Set.Poly.empty
      | App (t1, t2, _) ->
          aux t1 ~next:(fun fvs1 ->
              aux t2 ~next:(fun fvs2 -> next @@ Set.union fvs1 fvs2))
      | Bin (_, var, _, t1, _) ->
          aux t1 ~next:(fun fvs -> next @@ Set.remove fvs var)
      | Let (var, _, t1, t2, _) ->
          aux t1 ~next:(fun fvs1 ->
              aux t2 ~next:(fun fvs2 ->
                  next @@ Set.union fvs1 (Set.remove fvs2 var)))
      | TyApp (term, _, _) | TyLam (_, term, _) -> aux term ~next
    in
    aux term ~next:Fn.id

  (* [fvs_of_shared ()] is a function [fv] with [Set.mem (fv t) x] iff
     [Set.mem (fvs_of t) x] for every [t] and [x] (the same sets, as sets:
     built by the same unions and removals in the same order), which
     remembers the set of every application, binder and [let] node it reads by
     physical identity for as long as [fv] lives, so a term that shares
     subterms is read once per physical node rather than once per path.  It
     reads the function environment and the dummy terms as [fvs_of] does,
     and assumes neither changes while [fv] is in use. *)
  let fvs_of_shared () =
    let module Tbl = Stdlib.Hashtbl.Make (struct
      type t = term

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    let tbl = Tbl.create 16 in
    let rec aux ~next t =
      match t with
      | Var (var, _) ->
          if
            LogicOld.is_dummy_term var None
            || Map.Poly.mem (LogicOld.get_fenv ()) var
          then next Set.Poly.empty
          else next @@ Set.Poly.singleton var
      | Con (_, _) -> next Set.Poly.empty
      | TyApp (term, _, _) | TyLam (_, term, _) -> aux term ~next
      | App _ | Bin _ | Let _ -> (
          match Tbl.find_opt tbl t with
          | Some s -> next s
          | None ->
              let next s =
                Tbl.replace tbl t s;
                next s
              in
              match t with
              | App (t1, t2, _) ->
                  aux t1 ~next:(fun fvs1 ->
                      aux t2 ~next:(fun fvs2 -> next @@ Set.union fvs1 fvs2))
              | Bin (_, var, _, t1, _) ->
                  aux t1 ~next:(fun fvs -> next @@ Set.remove fvs var)
              | Let (var, _, t1, t2, _) ->
                  aux t1 ~next:(fun fvs1 ->
                      aux t2 ~next:(fun fvs2 ->
                          next @@ Set.union fvs1 (Set.remove fvs2 var)))
              | _ -> assert false)
    in
    fun t -> aux t ~next:Fn.id

  (* [fvs_within within t] is [fvs_of t] cut down to the variables [within]
     holds of: [Set.mem (fvs_within within t) x] iff [within x] and
     [Set.mem (fvs_of t) x].  One walk of [t] as a tree, keeping the binders
     passed that [within] holds of (a [let] binds its variable in its body
     only, as [fvs_of] has it) and building no set but the result,
     where [fvs_of] builds a set at every node.  For a caller asking about a
     few names, such as the unknowns of a problem. *)
  let fvs_within within t =
    let acc = ref Set.Poly.empty in
    let rec go bound = function
      | Var (var, _) ->
          if
            within var
            && (not (List.mem bound var ~equal:Stdlib.( = )))
            && (not (LogicOld.is_dummy_term var None))
            && not (Map.Poly.mem (LogicOld.get_fenv ()) var)
          then acc := Set.add !acc var
      | Con _ -> ()
      | App (t1, t2, _) ->
          go bound t1;
          go bound t2
      | Bin (_, var, _, t1, _) ->
          go (if within var then var :: bound else bound) t1
      | Let (var, _, t1, t2, _) ->
          go bound t1;
          go (if within var then var :: bound else bound) t2
      | TyApp (t1, _, _) | TyLam (_, t1, _) -> go bound t1
    in
    go [] t;
    !acc

  let rec find ~f t =
    if f t then Some t
    else
      match t with
      | Var (_, _) | Con (_, _) -> None
      | App (t1, t2, _) | Let (_, _, t1, t2, _) -> (
          match find ~f t1 with Some t -> Some t | None -> find ~f t2)
      | Bin (_, _, _, t1, _) | TyApp (t1, _, _) | TyLam (_, t1, _) -> find ~f t1

  let rec pvar_of_atom = function
    | Var (tvar, _) -> tvar
    | App (t, _, _) -> pvar_of_atom t
    | _ -> assert false

  let rec ast_size = function
    | Var (_, _) | Con (_, _) -> 1
    | App (t1, t2, _) | Let (_, _, t1, t2, _) -> 1 + ast_size t1 + ast_size t2
    | Bin (_, _, _, term, _) | TyApp (term, _, _) | TyLam (_, term, _) ->
        1 + ast_size term

  (* [ast_size_up_to cap t] is [min (ast_size t) (cap + 1)], computed in time
     proportional to its result rather than to [t]'s size.  [ast_size] counts
     the term as a tree, and a term built by substituting a definition into
     another one shares the substituted subterm physically wherever the
     variable occurred, so a chain of such definitions is small in memory
     while its tree -- which every traversal here walks, conversion and
     substitution included -- doubles with each link; asking [ast_size] of
     such a term costs what the traversal it is meant to guard would. *)
  let ast_size_up_to cap t =
    let exception Over in
    let n = ref 0 in
    let rec go t =
      incr n;
      if !n > cap then raise Over;
      match t with
      | Var _ | Con _ -> ()
      | App (t1, t2, _) | Let (_, _, t1, t2, _) ->
          go t1;
          go t2
      | Bin (_, _, _, t1, _) | TyApp (t1, _, _) | TyLam (_, t1, _) -> go t1
    in
    try
      go t;
      !n
    with Over -> cap + 1

  (* Each node is keyed by its constructor, its own fields other than
     subterms (info included, so only equal nodes meet) and the ids of its
     already shared subterms; the first node met with a key is the one kept.
     [seen] remembers, by address, the image of every node visited, so a
     subterm that is already one value is walked once and not as a tree (an
     address that moves when the minor collector promotes the node only
     costs a second walk).  Contract: the result is [Stdlib.( = )] to [t] and
     draws no fresh name. *)
  let share_equal_subterms t =
    let module Phys = Stdlib.Hashtbl.Make (struct
      type t = term

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    let seen : (term * int) Phys.t = Phys.create 16 in
    let canon = Common.Ext.Hashtbl.PolyDeep.create () in
    let next = ref 0 in
    let intern key node =
      match Hashtbl.find canon key with
      | Some img -> img
      | None ->
          incr next;
          let img = (node, !next) in
          Hashtbl.set canon ~key ~data:img;
          img
    in
    let rec go t =
      match Phys.find_opt seen t with
      | Some img -> img
      | None ->
          let img =
            match t with
            | Var (x, i) -> intern (`V (x, i)) t
            | Con (s, i) -> intern (`C (s, i)) t
            | App (t1, t2, i) ->
                let t1', n1 = go t1 in
                let t2', n2 = go t2 in
                intern
                  (`A (n1, n2, i))
                  (if phys_equal t1 t1' && phys_equal t2 t2' then t
                   else App (t1', t2', i))
            | Bin (b, x, s, t1, i) ->
                let t1', n1 = go t1 in
                intern
                  (`B (b, x, s, n1, i))
                  (if phys_equal t1 t1' then t else Bin (b, x, s, t1', i))
            | Let (x, s, t1, t2, i) ->
                let t1', n1 = go t1 in
                let t2', n2 = go t2 in
                intern
                  (`L (x, s, n1, n2, i))
                  (if phys_equal t1 t1' && phys_equal t2 t2' then t
                   else Let (x, s, t1', t2', i))
            | TyApp (t1, s, i) ->
                let t1', n1 = go t1 in
                intern
                  (`TA (n1, s, i))
                  (if phys_equal t1 t1' then t else TyApp (t1', s, i))
            | TyLam (x, t1, i) ->
                let t1', n1 = go t1 in
                intern
                  (`TL (x, n1, i))
                  (if phys_equal t1 t1' then t else TyLam (x, t1', i))
          in
          Phys.replace seen t img;
          img
    in
    try fst (go t) with Invalid_argument _ -> t

  (** Construction *)

  (* [mk_binds] with the binder chosen per variable, and WITHOUT dropping the
     ones the body does not mention: a caller rebuilding a prefix it has just
     taken apart wants the binders it took, not the used ones. *)
  let mk_mixed_binds bounds body =
    List.fold_right bounds ~init:body ~f:(fun (binder, tvar, sort) acc ->
        mk_bind binder tvar sort acc)

  let mk_binds binder bounds body =
    let ftv = fvs_of body in
    List.filter bounds ~f:(fst >> Set.mem ftv)
    |> List.fold_right ~init:body ~f:(Tuple2.uncurry (mk_bind binder))

  (** Substitution *)

  let rec rename map = function
    | Var (var, info) -> (
        match Map.Poly.find map var with
        | None -> Var (var, info)
        | Some var' -> mk_var var')
    | Con (_, _) as c -> c
    | App (t1, t2, info) -> App (rename map t1, rename map t2, info)
    | Bin (bind, var, sort, term, info) ->
        Bin (bind, var, sort, rename (Map.Poly.remove map var) term, info)
    | Let (var, sort, t1, t2, info) ->
        Let (var, sort, rename map t1, rename (Map.Poly.remove map var) t2, info)
    | TyApp (term, sort, info) -> TyApp (rename map term, sort, info)
    | TyLam (svar, term, info) -> TyLam (svar, rename map term, info)

  (* whether no node on the application spine of [t] is a redex
     [App (Bin (Lambda, ..), _)]; reads the spine only *)
  let rec spine_redex_free = function
    | App (Bin (Lambda, _, _, _, _), _, _) -> false
    | App (fn, _, _) -> spine_redex_free fn
    | _ -> true

  (* [subst env t] substitutes [env] in [t] simultaneously, renaming every
     binder it passes to a fresh name (drawn in the order the binders are met,
     left to right, a [Let]'s definition before its binder) and reducing the
     redexes on the application spine of every application it rebuilds.
     Assumes nothing of [t]; the result is capture-free because every binder
     it keeps is fresh.

     The renaming of a binder is carried down as a map [ren] from the bound
     names met so far to their fresh names, applied at each variable, rather
     than by renaming the binder's whole body before entering it: the result
     is the same term and the same fresh names are drawn in the same order,
     since renaming draws no name and a fresh name is never a key of [env];
     the cost is one traversal of the term instead of one per enclosing
     binder.  Why: beta-reducing an n-parameter lambda applied to n arguments
     substitutes, at step k, into a body under n - k binders, and renaming
     that body at every binder made one application cost about n^2
     traversals of its body; the Houdini pre-pass builds one such application
     for every candidate atom of an unknown with dozens of parameters. *)
  (* [multi_beta] (on; off only to compare against the one-step reduction in a
     test): [subst] reduces an application of a substituted lambda to several
     arguments in one traversal of its body where [multi_beta_plan] says the
     result and the fresh names are those of the one-argument steps. *)
  let multi_beta = Atomic.make true

  (* how many applications [subst] reduced at once (read by a test) *)
  let multi_beta_taken = Atomic.make 0

  (* [multi_beta_plan env ren t], for an application spine [t = h c1 .. cm]
     that [subst_ren env ren] is about to rebuild, whose head [h] is a
     variable [subst_ren] replaces by [L = \x1 .. \xk. B] from [env]:
     [Some (xs, R, args, rest, skip)] when the first [j >= 2] arguments can be
     reduced at once, [xs] being [x1 .. xj], [R] the term [\x(j+1) .. \xk. B]
     under them, [args] [c1 .. cj], [rest] the other arguments with their
     nodes' infos, and [skip] the number of fresh names the first [j - 1]
     one-argument steps draw and then discard; [None] otherwise.

     Why it is exact.  One step [i] substitutes [ci'] (the argument after
     [subst_ren]) for the lambda's variable in [\x(i+1) .. \xk. B(i-1)],
     renaming every binder there to a fresh name in preorder (a [Let]'s
     definition before its binder).  The plan is given only when (a) no
     argument [c1 .. cj] holds a binder or a variable [env] replaces, so
     [subst_ren] rebuilds it structurally equal, draws no name and reduces
     nothing, and a later step passes its copies unchanged (their free
     variables are never the fresh names that step binds or substitutes); (b)
     [R] holds no redex [App (Bin (Lambda ..), _)], and none appears, since a
     substituted argument is never a lambda; (c) [x1 .. xj] are pairwise
     distinct, so one simultaneous map is the same substitution as the
     sequence (an inner binder of the same name shadows in both, through
     [ren]); (d) no fresh-name replay is active, so a fresh name is distinct
     from every name already present.  Then step [i] draws
     [binders(R) + (j - i)] names (the binders of [R] and the lambdas
     [x(i+1) .. xj] still in front of it) and keeps none of them past step
     [i + 1], and step [j]'s draws, in the same preorder over [R], name the
     result: so moving the counter on by their sum and substituting
     [x1 .. xj := c1' .. cj'] into [R] once ([multi_beta_subst], which also
     copies an earlier argument at each occurrence as the later steps do)
     gives the same term, node sharing included, and leaves the counter
     where the steps leave it.  Cost: one traversal of [R] instead of
     [j]; an application of a candidate definition to a hundred arguments
     traversed its body a hundred times. *)
  let multi_beta_plan env ren t =
    let rec spine t acc =
      match t with App (f, a, i) -> spine f ((a, i) :: acc) | h -> (h, acc)
    in
    let head, cs = spine t [] in
    match head with
    | Var (v, _) when not (Map.Poly.mem ren v) -> (
        match Map.Poly.find env v with
        | Some (Bin (Lambda, _, _, _, _) as lam)
          when not (Ident.replaying_fresh_names ()) ->
            let rec inert = function
              | Var (x, _) -> Map.Poly.mem ren x || not (Map.Poly.mem env x)
              | Con _ -> true
              | App (a, b, _) -> inert a && inert b
              | TyApp (a, _, _) | TyLam (_, a, _) -> inert a
              | Bin _ | Let _ -> false
            in
            (* the lambdas in front, at most one per argument, while the
               argument is inert *)
            let rec take xs lam cs =
              match (lam, cs) with
              | Bin (Lambda, x, _, body, _), (c, _) :: cs' when inert c ->
                  take (x :: xs) body cs'
              | _ -> (List.rev xs, lam, cs)
            in
            let xs, rest_lam, rest = take [] lam cs in
            let j = List.length xs in
            if j < 2 then None
            else if
              List.contains_dup xs
                ~compare:(fun (Ident.Tvar a) (Ident.Tvar b) ->
                  String.compare a b)
            then None
            else
              let exception Redex in
              let rec binders acc = function
                | Var _ | Con _ -> acc
                | App (Bin (Lambda, _, _, _, _), _, _) -> raise Redex
                | App (a, b, _) -> binders (binders acc a) b
                | Bin (_, _, _, a, _) -> binders (acc + 1) a
                | Let (_, _, a, b, _) -> binders (binders (acc + 1) a) b
                | TyApp (a, _, _) | TyLam (_, a, _) -> binders acc a
              in
              (match binders 0 rest_lam with
              | exception Redex -> None
              | nb ->
                  let skip = ((j - 1) * nb) + ((j - 1) * j / 2) in
                  Some
                    ( xs,
                      rest_lam,
                      List.map (List.take cs j) ~f:fst,
                      rest,
                      skip ))
        | _ -> None)
    | _ -> None

  (* [freshness_by_index] (off by default; set for the whole process by the
     template synthesizer's [parametric.freshness_by_index]): how
     [substitution_freshness] decides that a drawn name is new.  Off, every
     substitution builds the set of every name spelled in its input and in its
     map (keys and values) before its first fresh name.  On, it first computes
     only the largest number [n] of a generated name ([#tvar<digits>]) spelled
     there, remembering that number per term by physical identity
     ([largest_generated_index]), and returns a drawn [#tvar<k>] with
     [k > n] without the set; the set is built, exactly as before, only for a
     draw it cannot so decide.  The names drawn, and so the result, are the
     same either way (the argument is at [substitution_freshness]); only the
     work differs.  Why: constraint generation substitutes the same hole and
     template lambdas into every atom of every example clause, and each
     substitution -- each one-argument beta step too -- traversed those
     lambdas again and added every name met to a balanced set; on a
     Rust-derived input whose holes take ten and more parameters, stack
     samples of a constraint generation that ran past the time limit fell
     in that census about as often as in the substitution itself. *)
  let freshness_by_index = Atomic.make false (* global-ok: process-wide switch, set once from a synthesizer config before solving *)
  let freshness_by_index_fired = Atomic.make false (* global-ok: a once-per-process trace flag *)

  (* An instrument, read once: with [COAR_CGEN_PROFILE] set, the censuses
     [substitution_freshness] forces are counted and timed ([census_report]),
     the full name set and the largest-index computation apart.  It changes
     nothing it measures. *)
  let census_profile_on =
    Lazy.from_val
      (match Sys.getenv "COAR_CGEN_PROFILE" with
      | None | Some "" -> false
      | Some _ -> true)

  let census_counts = Array.init 4 ~f:(fun _ -> Atomic.make 0) (* global-ok: instrument counters *)

  let census_timed slot f =
    if not (Lazy.force census_profile_on) then f ()
    else
      let t0 = Common.Clock.now_float () in
      Exn.protect ~f ~finally:(fun () ->
          let us =
            Float.to_int
              (1e6
              *. Time_float.Span.to_sec
                   (Time_float.diff (Common.Clock.now_float ()) t0))
          in
          Atomic.incr census_counts.(2 * slot);
          ignore (Atomic.fetch_and_add census_counts.((2 * slot) + 1) us : int))

  (* an instrument: lookups of [largest_index_memo] (below) that found a
     bound, and lookups that did not, under [COAR_CGEN_PROFILE] *)
  let memo_lookups = Array.init 2 ~f:(fun _ -> Atomic.make 0) (* global-ok: instrument counters *)

  let census_report () =
    let g i = Atomic.get census_counts.(i) in
    sprintf "census-set %d %.3f census-index %d %.3f memo-hit %d memo-miss %d"
      (g 0)
      (Float.of_int (g 1) /. 1e6)
      (g 2)
      (Float.of_int (g 3) /. 1e6)
      (Atomic.get memo_lookups.(0))
      (Atomic.get memo_lookups.(1))

  (* the number [k] of a generated name [#tvar<k>] ([Ident.is_generated_tvar]),
     read as [substitution_freshness]'s census always read it *)
  let generated_index v =
    if Ident.is_generated_tvar v then
      int_of_string_opt
        (String.subo (Ident.name_of_tvar v)
           ~pos:(String.length Ident.default_tvar_prefix))
    else None

  (* Keys are compared by physical identity but hashed by structure
     ([Stdlib.Hashtbl.hash]: a bounded walk of the first meaningful nodes,
     which reads no address).  An address hash
     ([Common.Ext.Hashtbl.phys_hash]) picks the bucket from where the value
     lies when it is added; a value still in the minor heap moves when it is
     promoted, every later lookup then hashes to another bucket, and the
     entry is never found again.  The terms this memo serves -- the
     templates and the substitution results a constraint generation builds
     -- are built just before their first census, so their entries were
     made while the keys were young and were lost at the next minor
     collection, and each census read its input again.  A structural hash
     keeps an entry reachable across promotion and compaction; terms of one
     shape share a bucket, which costs a walk of physical comparisons per
     lookup, and there is one lookup per census. *)
  module TermEphemeron = Stdlib.Ephemeron.K1.Make (struct
    type t = term

    let equal = phys_equal
    let hash (t : t) = Stdlib.Hashtbl.hash t
  end)

  (* per domain: a term (by physical identity, held weakly) -> an upper bound
     of the [generated_index] of every name spelled in it (-1: none): the
     exact largest for a term read by [largest_generated_index] (kept only
     for terms of at least 64 nodes), or the bound [subst] knows for its
     result ([substitution_freshness]'s [record]); emptied at 4096 entries *)
  let largest_index_memo : int TermEphemeron.t Stdlib.Domain.DLS.key =
    Stdlib.Domain.DLS.new_key (fun () -> TermEphemeron.create 256)

  (* [largest_generated_index t]: a number at least the [generated_index] of
     every variable, binder or [let] name spelled anywhere in [t] (-1 when
     none): the exact largest when [t] is read here, an upper bound when the
     memo holds one [subst] recorded.  Terms are immutable, so a bound kept
     for a physical term stays a bound, wherever the collector moves it. *)
  let largest_generated_index t =
    let memo = Stdlib.Domain.DLS.get largest_index_memo in
    match TermEphemeron.find_opt memo t with
    | Some n ->
        if Lazy.force census_profile_on then Atomic.incr memo_lookups.(0);
        n
    | None ->
        if Lazy.force census_profile_on then Atomic.incr memo_lookups.(1);
        let module Seen = Stdlib.Hashtbl.Make (struct
          type t = term

          let equal = phys_equal
          let hash = Common.Ext.Hashtbl.phys_hash
        end) in
        let seen = Seen.create 64 in
        let best = ref (-1) in
        let nodes = ref 0 in
        let note v =
          match generated_index v with
          | Some n when n > !best -> best := n
          | _ -> ()
        in
        let rec visit = function
          | [] -> ()
          | t :: pending ->
              if Seen.mem seen t then visit pending
              else (
                Seen.add seen t ();
                incr nodes;
                match t with
                | Var (v, _) -> note v; visit pending
                | Bin (_, v, _, body, _) -> note v; visit (body :: pending)
                | Let (v, _, def, body, _) ->
                    note v;
                    visit (def :: body :: pending)
                | App (a, b, _) -> visit (a :: b :: pending)
                | TyApp (a, _, _) | TyLam (_, a, _) -> visit (a :: pending)
                | Con _ -> visit pending)
        in
        visit [ t ];
        if !nodes >= 64 then (
          if TermEphemeron.length memo >= 4096 then TermEphemeron.reset memo;
          TermEphemeron.replace memo t !best);
        !best

  let largest_index_remembered t =
    TermEphemeron.find_opt (Stdlib.Domain.DLS.get largest_index_memo) t

  (* Fresh binders avoid every spelling in the input and substitution,
     including bound names and keys. A replay's counter need not be ahead of
     source names. Read shared nodes once and defer the census until needed.

     With [freshness_by_index] the census is first only the largest number
     [n] of a generated name spelled in [input], [env]'s keys or [env]'s
     values, and a draw [#tvar<k>] with [k > n] is returned without the name
     set.  Exact, i.e. [fresh] returns the same name in the same order as
     without it: (1) a name spelled there that equals [#tvar<k>] is generated
     and reads as [k], so [k > n] means none does; (2) an unprefixed draw
     outside a replay comes from the process-global counter, which only
     grows (the diagnostic checks that rewind it do so between whole
     builds, never inside a substitution), so it differs from every name
     drawn earlier in this substitution, which the set would also hold; (3) any other draw -- [k <=
     n], or a replay's name, which is not generated -- asks the full set as
     before.  [uniform_draws] compares the same [n] with the counter as
     before: the set's largest generated number is read when the set is
     built, before [fresh] adds a drawn name to it.

     [census_of] (default [input]) is the term whose number stands for
     [input]'s: it must spell every name [input] spells, e.g. a lambda whose
     body is [input].  Its number is then a bound of [input]'s rather than
     the exact largest, and a bound is exact by the same argument as [record]
     below: a larger [n] only sends more draws to the full set, and can only
     turn [uniform_draws] from [true] to [false], which declines [subst]'s
     many-argument reduction for the one-argument steps whose result and
     draws it equals. *)
  let substitution_freshness_recording ?(census_of = Fn.id) env input =
    let census_of = census_of input in
    let occupied = lazy (census_timed 0 @@ fun () ->
      let module Seen = Stdlib.Hashtbl.Make (struct
        type t = term
        let equal = phys_equal
        let hash = Common.Ext.Hashtbl.phys_hash
      end) in
      let seen = Seen.create 128 in
      let names = ref (Map.key_set env) in
      let rec visit = function
        | [] -> ()
        | t :: pending ->
            if Seen.mem seen t then visit pending
            else (
              Seen.add seen t ();
              match t with
              | Var (v, _) -> names := Set.add !names v; visit pending
              | Bin (_, v, _, body, _) ->
                  names := Set.add !names v; visit (body :: pending)
              | Let (v, _, def, body, _) ->
                  names := Set.add !names v; visit (def :: body :: pending)
              | App (a, b, _) -> visit (a :: b :: pending)
              | TyApp (a, _, _) | TyLam (_, a, _) -> visit (a :: pending)
              | Con _ -> visit pending)
      in
      visit (input :: Map.Poly.data env);
      let largest = Set.fold !names ~init:(-1) ~f:(fun acc v ->
        match generated_index v with
        | Some n -> Int.max acc n
        | None -> acc) in
      (names, largest)) in
    let by_index = Atomic.get freshness_by_index in
    let largest =
      lazy
        (if not by_index then snd (Lazy.force occupied)
         else
           census_timed 1 @@ fun () ->
           Map.Poly.fold env ~init:(largest_generated_index census_of)
             ~f:(fun ~key ~data acc ->
               let acc =
                 match generated_index key with
                 | Some n -> Int.max acc n
                 | None -> acc
               in
               Int.max acc (largest_generated_index data)))
    in
    let rec fresh () =
      let v = Ident.mk_fresh_tvar () in
      match generated_index v with
      | Some k when by_index && k > Lazy.force largest ->
          (* the firing event (an instrument), once per process: a draw
             decided without the name set *)
          if not (Atomic.exchange freshness_by_index_fired true) then
            Common.PhaseTime.event "freshness-by-index";
          v
      | _ ->
          let names, _ = Lazy.force occupied in
          if Set.mem !names v then fresh ()
          else (names := Set.add !names v; v)
    in
    (* The batched beta step skips discarded draws arithmetically. That is
       exact only while none of those draws could collide with source names. *)
    let uniform_draws () = Lazy.force largest < Atomic.get Ident.tvar_count in
    (* [record r], for the result [r] of substituting [env] into [input]: a
       name spelled in [r] is spelled in [input] or in [env]'s range, or was
       drawn here, below the counter as it is now; so the larger of
       [largest] and the counter minus one bounds every generated number in
       [r], and is kept for [r] unless the memo already holds a bound for it.
       A bound that is not the exact largest only sends more draws to the
       full set, and can make [uniform_draws] of a later substitution into
       [r] answer [false] where the exact number would answer [true], which
       declines [subst]'s many-argument reduction for the one-argument
       steps whose term and counter it equals; so the names drawn stay the
       same.  Only once [largest] was computed, i.e. where a census was
       taken. *)
    let record r =
      if by_index && Lazy.is_val largest then
        let memo = Stdlib.Domain.DLS.get largest_index_memo in
        if Option.is_none (TermEphemeron.find_opt memo r) then (
          if TermEphemeron.length memo >= 4096 then TermEphemeron.reset memo;
          TermEphemeron.replace memo r
            (Int.max (Lazy.force largest) (Atomic.get Ident.tvar_count - 1)))
    in
    (fresh, uniform_draws, record)

  let substitution_freshness env input =
    let fresh, uniform_draws, _ = substitution_freshness_recording env input in
    (fresh, uniform_draws)

  (* [multi_beta_subst [x1 .. xj] [c1 .. cj] r] is the last of the [j]
     one-argument steps of [multi_beta_plan] taken alone: [r] with every
     binder renamed to a fresh name in preorder and [x1 .. xj] replaced, under
     the plan's conditions (no redex in [r], the [ci] without binders).  It is
     node for node the term the steps build, sharing included: an argument
     substituted at an earlier step was rebuilt by every later step, so each
     of its occurrences is a fresh copy (a variable or application node
     rebuilt, a constant node kept), while the last argument is put in as it
     is, as the last step puts it; and an application is built without the
     spine reduction, which the steps would have found redex-free. *)
  let multi_beta_subst ~fresh xs cs r ~next =
    let rec copy = function
      | Var (v, info) -> Var (v, info)
      | App (a, b, info) -> App (copy a, copy b, info)
      | TyApp (a, s, info) -> TyApp (copy a, s, info)
      | TyLam (sv, a, info) -> TyLam (sv, copy a, info)
      | (Con _ | Bin _ | Let _) as t -> t
    in
    let last = List.last_exn xs in
    let env = Map.Poly.of_alist_exn (List.zip_exn xs cs) in
    let rec go ren t ~next =
      match t with
      | Var (var, info) -> (
          next
          @@
          match Map.Poly.find ren var with
          | Some var' -> mk_var var'
          | None -> (
              match Map.Poly.find env var with
              | None -> Var (var, info)
              | Some c -> if Ident.tvar_equal var last then c else copy c))
      | Bin (bind, var, sort, body, info) ->
          let var' = fresh () in
          go (Map.Poly.set ren ~key:var ~data:var') body ~next:(fun t ->
              next @@ Bin (bind, var', sort, t, info))
      | Let (var, sort, t1, t2, info) ->
          go ren t1 ~next:(fun t1 ->
              let var' = fresh () in
              go (Map.Poly.set ren ~key:var ~data:var') t2 ~next:(fun t2 ->
                  next @@ Let (var', sort, t1, t2, info)))
      | App (t1, t2, info) ->
          go ren t1 ~next:(fun t1 ->
              go ren t2 ~next:(fun t2 -> next @@ App (t1, t2, info)))
      | TyApp (term, sort, info) ->
          go ren term ~next:(fun t -> next @@ TyApp (t, sort, info))
      | TyLam (svar, term, info) ->
          go ren term ~next:(fun t -> next @@ TyLam (svar, t, info))
      | Con _ -> next t
    in
    go Map.Poly.empty r ~next

  let rec subst ?(beta_red = true) env ?(next = Fn.id) t =
    subst_census ~beta_red ~census_of:Fn.id env ~next t

  (* [subst] with the name census of [census_of t] standing for [t]'s (see
     [substitution_freshness_recording]) *)
  and subst_census ~beta_red ~census_of env ~next t =
    let fresh, uniform_draws, record =
      substitution_freshness_recording ~census_of env t
    in
    subst_ren ~fresh ~uniform_draws ~beta_red env Map.Poly.empty
      ~next:(fun r -> record r; next r) t

  and subst_ren ~fresh ~uniform_draws ~beta_red env ren ~next = function
    | Var (var, info) -> (
        next
        @@
        match Map.Poly.find ren var with
        | None -> (
            match Map.Poly.find env var with
            | None -> Var (var, info)
            | Some t -> t)
        | Some var' -> (
            match Map.Poly.find env var' with
            | None -> mk_var var'
            | Some t -> t))
    | Bin (bind, var, sort, term, info) ->
        let var' = fresh () in
        subst_ren ~fresh ~uniform_draws ~beta_red env (Map.Poly.set ren ~key:var ~data:var') term
          ~next:(fun t -> next @@ Bin (bind, var', sort, t, info))
    | Let (var, sort, t1, t2, info) ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren t1 ~next:(fun t1 ->
            let var' = fresh () in
            subst_ren ~fresh ~uniform_draws ~beta_red env (Map.Poly.set ren ~key:var ~data:var') t2
              ~next:(fun t2 -> next @@ Let (var', sort, t1, t2, info)))
    | App (t1, t2, info) as t -> (
        match
          if beta_red && Atomic.get multi_beta then
            Option.filter (multi_beta_plan env ren t)
              ~f:(fun _ -> uniform_draws ())
          else None
        with
        | None -> subst_app ~fresh ~uniform_draws ~beta_red env ren t1 t2 info ~next
        | Some (xs, rest_lam, args, rest, skip) ->
            Atomic.incr multi_beta_taken;
            subst_list ~fresh ~uniform_draws ~beta_red env ren args ~next:(fun args' ->
                Ident.skip_fresh_tvars skip;
                multi_beta_subst ~fresh xs args' rest_lam ~next:(fun r ->
                    continue_spine ~fresh ~uniform_draws ~beta_red env ren r rest ~next)))
    | TyApp (term, sort, info) ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren term ~next:(fun t ->
            next @@ TyApp (t, sort, info))
    | TyLam (svar, term, info) ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren term ~next:(fun t ->
            next @@ TyLam (svar, t, info))
    | t -> next t

  (* the application case of [subst_ren] as it is without the many-argument
     reduction below: the function part, then the argument, then the
     reduction of the spine.  An inner node of the spine is entered here
     directly rather than through [subst_ren]: the plan was asked of the
     outermost node, and an inner node's plan has the same head and a prefix
     of its arguments, so it could only reduce fewer of them *)
  and subst_app ~fresh ~uniform_draws ~beta_red env ren t1 t2 info ~next =
    let k1 ~next =
      match t1 with
      | App (a, b, i) -> subst_app ~fresh ~uniform_draws ~beta_red env ren a b i ~next
      | _ -> subst_ren ~fresh ~uniform_draws ~beta_red env ren t1 ~next
    in
    k1 ~next:(fun t1 ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren t2 ~next:(fun t2 ->
            (if beta_red then beta_reduction ~next else next)
            @@ App (t1, t2, info)))

  and subst_list ~fresh ~uniform_draws ~beta_red env ren ts ~next =
    match ts with
    | [] -> next []
    | t :: ts ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren t ~next:(fun t' ->
            subst_list ~fresh ~uniform_draws ~beta_red env ren ts ~next:(fun ts' -> next (t' :: ts')))

  (* the arguments of a spine left after the many-argument reduction (which
     runs only with [beta_red]), applied one at a time exactly as [subst_app]
     applies them *)
  and continue_spine ~fresh ~uniform_draws ~beta_red env ren r rest ~next =
    match rest with
    | [] -> next r
    | (c, info) :: rest ->
        subst_ren ~fresh ~uniform_draws ~beta_red env ren c ~next:(fun c' ->
            beta_reduction
              ~next:(fun t -> continue_spine ~fresh ~uniform_draws ~beta_red env ren t rest ~next)
              (App (r, c', info)))

  (* [beta_reduction t] reduces the redexes along the application spine of
     [t] (the chain of function positions from [t] down to its head).  Where
     that spine holds no redex -- no node [App (Bin (Lambda, ..), _)] -- the
     reduction would rebuild the spine node by node into a term structurally
     equal to [t] and draw no fresh name, so [t] itself is handed to [next].

     Why: the substitutions call this at every application node they rebuild,
     and an application of an unknown to n arguments is a spine of n nodes, so
     rebuilding it at every node allocated about n^2/2 nodes per application;
     on Rust-derived clauses, whose unknowns take a hundred arguments and
     more, quantifier elimination's one-point rounds spent minutes there.
     The test reads the spine without allocating. *)
  and beta_reduction ?(next = Fn.id) t =
    if spine_redex_free t then next t else beta_reduce_spine ~next t

  and beta_reduce_spine ~next = function
    | App (fn, arg, info) ->
        beta_reduce_spine fn ~next:(function
          | Bin (Lambda, var, _sort, term', _) as lam ->
              (* the census of the lambda stands for its body's.  A lambda
                 here is a definition from a substitution map, read once
                 and remembered, or the result of the previous step of this
                 spine, for which [subst] remembered a bound; the body is a
                 subterm built by that step and seen nowhere before, so its
                 own census read it whole at every step: an application of
                 a definition of some 34 thousand nodes to 27 arguments,
                 one step per argument where the many-argument reduction
                 declines, read about 0.9 million nodes, and those reads
                 were two thirds of constraint generation's substitution
                 time on a TLA+ liveness problem *)
              subst_census ~beta_red:true
                ~census_of:(fun _ -> lam)
                (Map.Poly.singleton var arg) term' ~next
          | t -> next @@ App (t, arg, info))
    | t -> next t

  (* [subst] rebuilds every node it passes and renames every binder, which costs
     a traversal and a fresh name even where the substitution cannot apply.  This
     one returns the subtree it was given, physically, wherever the substituted
     variables do not occur free in it; the subtrees it does enter are handed to
     [subst] itself, so the capture-avoidance and the beta-reduction there are
     unchanged.  Skipping a subtree also skips the beta-reduction [subst] would
     have performed inside it -- a substitution that applies nowhere still reduces
     redexes today -- so this is not a drop-in for every caller, and the one it
     was written for holds the result for its next round, where the preserved
     sharing is what pays. *)
  let rec subst_sharing env t =
    match t with
    | Var (var, _) -> (
        match Map.Poly.find env var with Some u -> u | None -> t)
    | Con _ -> t
    | App (t1, t2, info) ->
        let t1' = subst_sharing env t1 in
        let t2' = subst_sharing env t2 in
        if phys_equal t1 t1' && phys_equal t2 t2' then t
        else beta_reduction @@ App (t1', t2', info)
    | Bin _ | Let _ | TyApp _ | TyLam _ ->
        (* a binder is handed to [subst], which renames it and avoids capture;
           the test that decides whether to is the only place a free-variable set
           is built, and it is built once for the whole subtree rather than at
           every node of it *)
        if Set.are_disjoint (Map.key_set env) (fvs_of t) then t else subst env t

  (* [subst_sharing] without handing a binder to [subst]: a binder is entered
     like any other node, and renamed (to a fresh name) only when its name is
     free in a term of [env]'s range, which is the only case where keeping it
     could capture.

     Contract: where [t] is beta-normal, the result is alpha-equivalent to
     [subst_sharing env t] (and to [subst env t]); a subtree in which no
     variable of [env] occurs free, and none is renamed, is returned
     physically.  A redex already present in a subtree [subst_sharing] would
     have handed to [subst] is not reduced here, so on a term that is not
     beta-normal the two agree only up to beta-reduction.

     Why: [subst] renames every binder it passes with a traversal of the
     binder's body, so under binders nested d deep a substitution costs about
     d traversals of the subtree; quantifier elimination's one-point rounds
     substitute a variable into disjuncts whose binders Rust-derived clauses
     nest deep, one variable per round, and on a 4.7 MB input those rounds
     spent 15 s and more in the substitution alone. *)
  let subst_sharing_linear env t =
    let fresh, _ = substitution_freshness env t in
    let avoid =
      Map.Poly.fold env ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
          Set.union acc (fvs_of data))
    in
    (* whether a variable of [env] occurs free in [t]: a binder that could
       capture is renamed only then, so a subtree the substitution does not
       reach comes back physically *)
    let reaches env t = Map.Poly.existsi env ~f:(fun ~key ~data:_ -> occurs_free key t) in
    let rec go env t =
      if Map.Poly.is_empty env then t
      else
        match t with
        | Var (var, _) -> (
            match Map.Poly.find env var with Some u -> u | None -> t)
        | Con _ -> t
        | App _ -> fst (go_app env t)
        | Bin (b, v, srt, body, info) ->
            let env = Map.Poly.remove env v in
            if Map.Poly.is_empty env then t
            else if Set.mem avoid v && reaches env body then
              let v' = fresh () in
              Bin (b, v', srt, go (Map.Poly.set env ~key:v ~data:(mk_var v')) body, info)
            else
              let body' = go env body in
              if phys_equal body body' then t else Bin (b, v, srt, body', info)
        | Let (v, srt, t1, t2, info) ->
            let t1' = go env t1 in
            let env2 = Map.Poly.remove env v in
            if Map.Poly.is_empty env2 then
              if phys_equal t1 t1' then t else Let (v, srt, t1', t2, info)
            else if Set.mem avoid v && reaches env2 t2 then
              let v' = fresh () in
              Let
                ( v',
                  srt,
                  t1',
                  go (Map.Poly.set env2 ~key:v ~data:(mk_var v')) t2,
                  info )
            else
              let t2' = go env2 t2 in
              if phys_equal t1 t1' && phys_equal t2 t2' then t
              else Let (v, srt, t1', t2', info)
        | TyApp (t1, srt, info) ->
            let t1' = go env t1 in
            if phys_equal t1 t1' then t else TyApp (t1', srt, info)
        | TyLam (sv, t1, info) ->
            let t1' = go env t1 in
            if phys_equal t1 t1' then t else TyLam (sv, t1', info)
    (* an application node, with whether its result's spine is known to hold
       no redex.  The result is what [beta_reduction (App (go t1, go t2))]
       gives (and [t] itself when neither part changed); a result built here
       from a part whose spine is redex-free and whose head is not a lambda is
       that reduction's result without the rebuild, and is itself redex-free,
       so a spine whose arguments change is read once, at its lowest changed
       node, rather than once per node above it *)
    and go_app env t =
      match t with
      | App (t1, t2, info) ->
          let t1', clean1 =
            match t1 with
            | App _ -> go_app env t1
            | _ ->
                (* a variable may be replaced by an application, whose spine
                   is then unknown *)
                let u = go env t1 in
                (u, match u with App _ -> false | _ -> true)
          in
          let t2' = go env t2 in
          if phys_equal t1 t1' && phys_equal t2 t2' then (t, false)
          else
            let is_lambda =
              match t1' with Bin (Lambda, _, _, _, _) -> true | _ -> false
            in
            if (not is_lambda) && (clean1 || spine_redex_free t1') then
              (App (t1', t2', info), true)
            else (beta_reduction @@ App (t1', t2', info), false)
      | _ -> (go env t, false)
    in
    go env t

  (* A parameter-independent body can still mention free variables. Direct
     insertion is safe only if no input binder can capture those variables
     and the remaining substitution cannot rewrite them a second time. *)
  let shortcut_needs_substitution closed rest input =
    let introduced =
      Map.Poly.fold closed ~init:Set.Poly.empty
        ~f:(fun ~key:_ ~data:(_, body) acc -> Set.union acc (fvs_of body))
    in
    if not (Set.is_empty (Set.inter introduced (Map.key_set rest))) then true
    else if Set.is_empty introduced then false
    else
      let module Seen = Stdlib.Hashtbl.Make (struct
        type t = term
        let equal = phys_equal
        let hash = Common.Ext.Hashtbl.phys_hash
      end) in
      let seen = Seen.create 128 in
      let rec visit = function
        | [] -> false
        | t :: pending ->
            if Seen.mem seen t then visit pending
            else (
              Seen.add seen t ();
              match t with
              | Bin (_, v, _, body, _) ->
                  Set.mem introduced v || visit (body :: pending)
              | Let (v, _, def, body, _) ->
                  Set.mem introduced v || visit (def :: body :: pending)
              | App (a, b, _) -> visit (a :: b :: pending)
              | TyApp (a, _, _) | TyLam (_, a, _) -> visit (a :: pending)
              | Var _ | Con _ -> visit pending)
      in
      visit [ input ]

  (* [subst env t] up to the names of bound variables, for an [env] of
     lambda terms substituted into a beta-normal [t] -- the shape a template
     hole map has.

     Contract: where [t] is beta-normal and no variable of [env] occurs in the
     function position of an application whose result is applied again, the
     result is alpha-equivalent to [subst env t], and it is the same term
     wherever neither [t] nor any substituted lambda body has a binder.

     [subst] reduces [(\x1 .. \xn. b) a1 .. an] one argument at a time, and
     each step renames every binder still ahead of it with a traversal of
     [b], so one full application costs about n^2/2 traversals of [b].  Here
     an application of a lambda whose body mentions none of its parameters,
     to exactly as many arguments as it has parameters, is replaced by that
     body in one step, which is what the reduction would arrive at.  Every
     other occurrence -- of a lambda whose body reads a parameter, or a
     partial application of any -- is left to [subst], as are the binders of
     [t] when such occurrences remain.  The variables of [env] must not be
     rebound inside [t] (fresh names, as template holes are). *)
  let subst_up_to_bound_names env term =
    let original = term in
    let closed, rest =
      Map.Poly.partition_map env ~f:(fun lam ->
          let params, body = let_lam lam in
          if
            Set.for_all (fvs_of body) ~f:(fun x ->
                not (List.Assoc.mem params ~equal:Ident.tvar_equal x))
          then First (List.length params, body)
          else Second lam)
    in
    if shortcut_needs_substitution closed rest term then subst env term
    else
    (* an occurrence of a closed entry that [go] could not replace, a partial
       application; [subst] below then takes the whole of [env] *)
    let leftover = ref false in
    let term =
      if Map.Poly.is_empty closed then term
      else
        let rec go t =
          match t with
          | App (t1, t2, info) -> (
              match let_apps t with
              | Var (x, _), args -> (
                  match Map.Poly.find closed x with
                  | Some (n, body) when n = List.length args -> body
                  | _ -> App (go t1, go t2, info))
              | _ -> App (go t1, go t2, info))
          | Var (x, _) -> (
              match Map.Poly.find closed x with
              | Some (0, body) -> body
              | Some _ ->
                  leftover := true;
                  t
              | None -> t)
          | Con _ -> t
          | Bin (b, v, srt, body, info) -> Bin (b, v, srt, go body, info)
          | Let (v, srt, t1, t2, info) -> Let (v, srt, go t1, go t2, info)
          | TyApp (t1, srt, info) -> TyApp (go t1, srt, info)
          | TyLam (sv, t1, info) -> TyLam (sv, go t1, info)
        in
        go term
    in
    if !leftover then subst env original
    else if Map.Poly.is_empty rest then term
    else subst rest term

  (* [subst env t] up to the names of bound variables, in time linear in the
     size of what is built.

     Contract: where [t] and every term in [env]'s range are beta-normal, the
     result is alpha-equivalent to [subst env t]: every variable of [env] free
     in [t] is replaced, capture-avoidingly, and every redex the replacement
     creates -- a lambda of [env] applied to arguments, and whatever redex
     that reduction creates in turn -- is reduced.  A redex already present
     in [t] or in [env]'s range is not guaranteed to be reduced.

     [subst] renames every binder it passes, with a traversal of the binder's
     body, and reduces [(\x1 .. \xn. b) a1 .. an] one argument at a time, each
     step a further such traversal of [b]; a lambda whose body nests binders d
     deep therefore costs about n times d traversals of its body per
     application.  A solution recovered by predicate elimination can be a
     body of 190,000 nodes with binders nested 467 deep, and substituting it
     into one constraint took a minute.  Here all of an application's
     arguments are substituted into the body in one traversal, and a binder
     is renamed only when its name is free in a term that may be substituted
     under it, which is the only case where keeping it could capture.

     Partially applied to [env] it computes the variables free in [env]'s
     range, a traversal of every term there, and returns the substitution;
     a caller substituting one [env] into many terms applies it once and
     reuses the function, which converts each term exactly as a fresh
     application would (the set is all it keeps, and it draws no name). *)
  let subst_rename_on_capture env =
    let fvs_of_terms ts =
      List.fold ts ~init:Set.Poly.empty ~f:(fun acc t ->
          Set.union acc (fvs_of t))
    in
    (* [avoid] holds every variable free in [env]'s range *)
    let rec go fresh env avoid t =
      if Map.Poly.is_empty env then t
      else
        match t with
        | Var (x, _) -> (
            match Map.Poly.find env x with Some u -> u | None -> t)
        | Con _ -> t
        | App _ ->
            let head, args = let_apps t in
            apply fresh (go fresh env avoid head) (List.map args ~f:(go fresh env avoid))
        | Bin (b, v, srt, body, info) ->
            let env = Map.Poly.remove env v in
            if Set.mem avoid v then
              let v' = fresh () in
              Bin
                ( b,
                  v',
                  srt,
                  go fresh (Map.Poly.set env ~key:v ~data:(mk_var v')) avoid body,
                  info )
            else Bin (b, v, srt, go fresh env avoid body, info)
        | Let (v, srt, t1, t2, info) ->
            let t1 = go fresh env avoid t1 in
            let env2 = Map.Poly.remove env v in
            if Set.mem avoid v then
              let v' = fresh () in
              Let
                ( v',
                  srt,
                  t1,
                  go fresh (Map.Poly.set env2 ~key:v ~data:(mk_var v')) avoid t2,
                  info )
            else Let (v, srt, t1, go fresh env2 avoid t2, info)
        | TyApp (t1, srt, info) -> TyApp (go fresh env avoid t1, srt, info)
        | TyLam (sv, t1, info) -> TyLam (sv, go fresh env avoid t1, info)
    (* [head args] with [head] and [args] already substituted, reducing a
       lambda head by all the arguments it takes at once *)
    and apply fresh head args =
      match (head, args) with
      | Bin (Lambda, _, _, _, _), _ :: _ ->
          let params, body = let_lam head in
          let k = Int.min (List.length params) (List.length args) in
          let now_params, later_params = List.split_n params k in
          let now, later = List.split_n args k in
          (* a later parameter of the same name shadows an earlier one, so
             the binding made last wins, as reducing one at a time gives *)
          let env =
            List.fold2_exn now_params now ~init:Map.Poly.empty
              ~f:(fun env (x, _) a -> Map.Poly.set env ~key:x ~data:a)
          in
          apply fresh
            (go fresh env (fvs_of_terms now) (mk_lambda later_params body))
            later
      | _ -> mk_apps head args
    in
    let avoid =
      Map.Poly.fold env ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
          Set.union acc (fvs_of data))
    in
    fun term ->
      let fresh, _ = substitution_freshness env term in
      go fresh env avoid term

  (* [subst_up_to_bound_names] with every substitution it would hand to
     [subst] -- the entries whose body reads their parameters, and the whole
     map where a closed entry is partially applied -- done by
     [subst_rename_on_capture] instead. Same contract, including that no key of
     [env] is rebound inside [term]: where [term] and
     [env]'s range are beta-normal, the result is alpha-equivalent to
     [subst env term]; in time linear in what is built, and it draws a fresh
     name only for a binder that could capture. *)
  let subst_up_to_bound_names_linear env term =
    let closed, rest =
      Map.Poly.partition_map env ~f:(fun lam ->
          let params, body = let_lam lam in
          if
            Set.for_all (fvs_of body) ~f:(fun x ->
                not (List.Assoc.mem params ~equal:Ident.tvar_equal x))
          then First (List.length params, body)
          else Second lam)
    in
    if shortcut_needs_substitution closed rest term then
      subst_rename_on_capture env term
    else
    let leftover = ref false in
    let term' =
      if Map.Poly.is_empty closed then term
      else
        let rec go t =
          match t with
          | App (t1, t2, info) -> (
              match let_apps t with
              | Var (x, _), args -> (
                  match Map.Poly.find closed x with
                  | Some (n, body) when n = List.length args -> body
                  | _ -> App (go t1, go t2, info))
              | _ -> App (go t1, go t2, info))
          | Var (x, _) -> (
              match Map.Poly.find closed x with
              | Some (0, body) -> body
              | Some _ ->
                  leftover := true;
                  t
              | None -> t)
          | Con _ -> t
          | Bin (b, v, srt, body, info) -> Bin (b, v, srt, go body, info)
          | Let (v, srt, t1, t2, info) -> Let (v, srt, go t1, go t2, info)
          | TyApp (t1, srt, info) -> TyApp (go t1, srt, info)
          | TyLam (sv, t1, info) -> TyLam (sv, go t1, info)
        in
        go term
    in
    if !leftover then subst_rename_on_capture env term
    else if Map.Poly.is_empty rest then term'
    else subst_rename_on_capture rest term'

  (* Rename the environment and its free occurrences together. Replacement
     names avoid every input binder and environment key, including raw names
     not reserved by a reader; the map is injective and cannot capture. *)
  let refresh_with ~rename (senv, t) =
    let reserved = Map.Poly.mapi senv ~f:(fun ~key ~data:_ -> mk_var key) in
    let fresh, _ = substitution_freshness reserved t in
    let map = Map.Poly.map senv ~f:(fun _ -> fresh ()) in
    (Map.rename_keys_map map senv, rename map t)

  (* [rename_shared map t] is [rename map t] (an equal value), with a subterm
     that [t] reaches on several paths renamed once per map in force there
     ([PhysMemo], keyed by the node's identity and the map's), so a shared
     input gives a shared output instead of a tree.  Exact: [rename] is a
     pure function of the node and the map and draws no name.  Why: the
     constraint problem a fixpoint-logic reduction builds shares large
     bodies on many paths (the optimizer's inlining output), and renaming
     its variables as a tree took gigabytes on SV-COMP inputs. *)
  let rename_shared map t =
    let tbl = PhysMemo.create_small () in
    let under map var =
      if Map.Poly.mem map var then Map.Poly.remove map var else map
    in
    let rec go map t =
      match t with
      | Var _ | Con _ -> rename map t
      | _ -> PhysMemo.memo tbl t map () (fun () -> node map t)
    and node map = function
      | App (t1, t2, info) ->
          let t1' = go map t1 in
          App (t1', go map t2, info)
      | Bin (bind, var, sort, term, info) ->
          Bin (bind, var, sort, go (under map var) term, info)
      | Let (var, sort, t1, t2, info) ->
          let t1' = go map t1 in
          Let (var, sort, t1', go (under map var) t2, info)
      | TyApp (term, sort, info) -> TyApp (go map term, sort, info)
      | TyLam (svar, term, info) -> TyLam (svar, go map term, info)
      | (Var _ | Con _) as t -> rename map t
    in
    go map t

  (* The names are drawn one per environment key, in key order, before the
     renaming, which draws none; so keeping the renaming shared
     ([rename_shared]) gives the same names in the same order and an equal
     value, only more shared. *)
  let refresh (senv, t) =
    LogicOld.share_checked "term-refresh"
      ~show:(fun (senv, t) ->
        String.concat ~sep:","
          (List.map (Map.Poly.keys senv) ~f:Ident.name_of_tvar)
        ^ " |- " ^ str_of t)
      ~plain:(fun () -> refresh_with ~rename (senv, t))
      ~shared:(fun () -> refresh_with ~rename:rename_shared (senv, t))

  let rec unify t1 t2 =
    match (t1, t2) with
    | Var (tvar, _), t | t, Var (tvar, _) ->
        (* ToDo: occurs check *)
        Map.Poly.singleton tvar t |> Option.some
    | App (Var (tvar1, _), t1, _), App (Var (tvar2, _), t2, _) ->
        if Stdlib.(tvar1 = tvar2) then unify t1 t2 else None
    | Con (s1, _), Con (s2, _) ->
        if Stdlib.(s1 = s2) then Some Map.Poly.empty else None
    | App (t11, t12, _), App (t21, t22, _) -> (
        match (unify t11 t21, unify t12 t22) with
        | Some th1, Some th2 ->
            Map.fold th1 ~init:th2 ~f:(fun ~key ~data map ->
                match Map.Poly.add ~key ~data map with
                | `Ok map' -> map'
                | _ -> map)
            |> Option.some
        | _, _ -> None)
    | _ -> None

  (** Evaluation *)

  let open_assert_sort_check assert_sort_check_of sort = function
    | FunLit _ -> (
        match sort with Sort.SArrow (_, _) -> () | _ -> assert false)
    | SFunLit _ -> assert false
    | lit -> assert_sort_check_of sort lit

  let rec open_eval eval_sym of_termlit type_env = function
    | Var _ -> failwith "Term variables should be removed before evaluation "
    | Con (sym, _) -> eval_sym sym
    | App (Bin (Lambda, v, _sort, term, _), t2, _) ->
        open_eval eval_sym of_termlit type_env
        @@ subst (Map.Poly.singleton v t2) term
    | App (t1, t2, _) -> (
        match open_eval eval_sym of_termlit type_env t1 with
        | FunLit flit -> flit (open_eval eval_sym of_termlit type_env t2)
        | _ -> failwith "the term cannot be applyed")
    | Let (x, _, t1, t2, _) ->
        let l1 = open_eval eval_sym of_termlit type_env t1 in
        open_eval eval_sym of_termlit type_env
        @@ subst (Map.Poly.singleton x @@ of_termlit l1) t2
    | Bin (_, _, _, _, _) -> failwith "eval of Lam is not implemented yet"
    | TyApp (term, sort, _) -> (
        match open_eval eval_sym of_termlit type_env term with
        | SFunLit sfun -> sfun sort
        | _ -> failwith "invalid type for TyApp")
    | TyLam (_, _, _) -> failwith "invalid type for TyLam"

  let is_termlit _ = false
  let of_termlit _ = failwith "Term.of_termlit"
  let assert_sort_check _ _ = failwith "Term.assert_sort_check"
  let eval_sym _ = failwith "Term.eval_sym"
  let eval _ _ = failwith "Term.eval"

  (* assume that term is let-normalized and alpha-renamed *)

  (** Observation *)

  let rec let_sort_env_of = function
    | Let (v, s, _, b, _) ->
        Map.Poly.add_exn ~key:v ~data:s @@ let_sort_env_of b
    | _ -> Map.Poly.empty

  (* assume that term is let-normalized and alpha-renamed *)
  let rec let_env_of ?(map = Map.Poly.empty) = function
    | Let (var, _, def, body, _) ->
        let_env_of ~map:(Map.Poly.set map ~key:var ~data:(subst map def)) body
    | _ -> Map.Poly.empty

  (** Transformation *)

  let reduce_sort_map (senv, t) =
    (Map.Poly.filter_keys senv ~f:(Set.mem @@ fvs_of t), t)
end

(* What the function-reconstruction pre-check asks of a problem's clausal
   form, kept per set of clauses [S] whose clauses are read as pairs
   [(P(c), N(c))] of sets of unknowns, each unknown named by an int (the
   unknowns its positive and its negative atoms apply).  Every field is a
   function of [S] alone; [BoolTerm.cnf_name_facts_union] and
   [BoolTerm.cnf_name_facts_product] compute the fields of a union and of
   the pairwise union [{c1 + c2 | c1 in S1, c2 in S2}] from the operands'
   fields, which is what lets [BoolTerm.cnf_pvar_name_facts_of] answer for
   the clausal form without building it.  Why not the set of pairs itself:
   on a dual termination problem that set held 259,638 distinct pairs
   (about 320 MB) after a few hundred of the walk's disjunctions and its
   computation did not finish in 110 s, while the fields below are bounded by
   the square of the number of unknowns.  The fields:
   - [nonempty]: [S] has a clause;
   - [pos], [neg]: the unknowns in [P(c)], resp. [N(c)], of some [c];
   - [always_pos]: the intersection of every [P(c)] (meaningful only when
     [nonempty]);
   - [co_pos]: [p] to the intersection of the [P(c)] with [p] in [P(c)], for
     [p] in [pos];
   - [neg_only]: the [r] with [r] in [N(c)] and not in [P(c)] for some [c];
   - [accompanied]: the [g] in [N(c)] of some [c] other than the clause
     [({}, {g})];
   - [pos_with]: [a] to the [x <> a] with [a] in [P(c)] and [x] in
     [P(c) + N(c)] for some [c];
   - [neg_only_with_pos]: [r] to the [p] with [r] in [N(c)], [r] not in
     [P(c)] and [p] in [P(c)] for some [c].
   A map holds no key whose set is empty, and an empty [S] has every field
   empty. *)
type cnf_name_facts = {
  nonempty : bool;
  pos : Int.Set.t;
  neg : Int.Set.t;
  always_pos : Int.Set.t;
  co_pos : Int.Set.t Int.Map.t;
  neg_only : Int.Set.t;
  accompanied : Int.Set.t;
  pos_with : Int.Set.t Int.Map.t;
  neg_only_with_pos : Int.Set.t Int.Map.t;
}

module type BoolTermType = sig
  include TermType

  type sym +=
    | True
    | False
    | Not
    | And
    | Or
    | Imply
    | Iff
    | Xor
    | IfThenElse
    | Eq
    | Neq

  type Sort.t += SBool
  type termlit += BoolLit of bool

  (** Construction *)

  val mk_bool : bool -> term
  val mk_and : unit -> term
  val mk_or : unit -> term
  val mk_not : unit -> term
  val mk_imply : unit -> term
  val mk_xor : unit -> term
  val mk_iff : unit -> term
  val mk_ite : Sort.t -> term
  val mk_bool_ite : unit -> term
  val mk_eq : Sort.t -> term
  val mk_neq : Sort.t -> term
  val mk_bool_eq : unit -> term
  val mk_bool_neq : unit -> term
  val and_of : term list -> term
  val or_of : term list -> term
  val or_of_parts : (term * term) list -> term

  val fold_or_of_parts :
    bool:(bool -> 'a) -> or_:('a -> 'a -> 'a) -> (term * 'a) list -> 'a
  val neg_of : term -> term
  val imply_of : term -> term -> term
  val eq_of : Sort.t -> term -> term -> term
  val neq_of : Sort.t -> term -> term -> term
  val ite_of : Sort.t -> term -> term -> term -> term
  val mk_forall : sort_env_list -> term -> term
  val mk_exists : sort_env_list -> term -> term
  val forall : sort_env_list -> term -> term
  val exists : sort_env_list -> term -> term

  (** Destruction *)

  val let_not : term -> term

  (** Observation *)

  val is_bool : term -> bool
  val is_bool_sort : Sort.t -> bool
  val is_true : term -> bool
  val is_false : term -> bool
  val is_not : term -> bool
  val is_pvar_app : sort_env_map -> sort_env_map -> term -> bool
  val conjuncts_of : term -> term list
  val disjuncts_of : term -> term list

  (** Transformation *)

  val cnf_of :
    sort_env_map ->
    sort_env_map ->
    term ->
    (term Set.Poly.t * term Set.Poly.t * term) Set.Poly.t

  val cnf_of_guarded :
    sort_env_map ->
    sort_env_map ->
    term ->
    (term Set.Poly.t * term Set.Poly.t * term) Set.Poly.t

  val neg_atom_pure_contexts :
    sort_env_map ->
    sort_env_map ->
    term ->
    empty:'a ->
    union:('a -> 'a -> 'a) ->
    f:(term -> 'a) ->
    (term * 'a) list option
  (** [neg_atom_pure_contexts exi_senv uni_senv t ~empty ~union ~f] reads,
      without building it, what [cnf_of exi_senv uni_senv t] says about its
      negated unknown applications.  Assumes [t] is in NNF, [union] is
      associative, commutative and idempotent with unit [empty], and [f] is
      disjunctive: [f (or_of l)] is the [union] of [f] over [l] (so
      [f (or_of []) = f false = empty]).  [Some l]: for every atom [a] in the
      negative part of some clause of [cnf_of], [l] has an entry for [a], and
      the [union] of [a]'s entries is the [union], over the clauses [(ps, ns,
      pure)] of [cnf_of] with [a] in [ns], of [f pure]; every atom of [l] is in
      the negative part of some clause.  [None] when [t] holds a [let] (whose
      clauses rename atoms).  The cost is linear in [t] times the cost of
      [union] and of [f] on each pure part [cnf_of] builds outside a
      disjunction, where [cnf_of] builds the product of the clause sets of a
      disjunction's operands. *)
  val cnf_pvar_names_of :
    sort_env_map ->
    sort_env_map ->
    term ->
    (Ident.tvar Set.Poly.t * Ident.tvar Set.Poly.t) Set.Poly.t
  (** the image of [cnf_of] under the map from a clause to the names of the
      unknowns its positive and its negative atoms apply, computed without
      the clauses *)

  val cnf_clause_bound : sort_env_map -> sort_env_map -> term -> int
  (** the number of clauses [cnf_of] builds on [t] (in NNF) before equal
      ones meet, so an upper bound on its result's size, saturating at
      [2^40]; read by the same walker as [cnf_of], without the clauses *)

  val cnf_has_disjunctive_head :
    ?keep:(term -> bool) -> sort_env_map -> sort_env_map -> term -> bool option
  (** [Some b]: [b] is whether some clause of [cnf_of exi_senv uni_senv t]
      ([t] in NNF) has two or more distinct positive applications of
      unknowns; [None] when [t] holds a [let] binding an unknown's argument
      context, whose clauses rename atoms.  Read by the same walker as
      [cnf_of], without the clauses, in time linear in [t] times the number
      of distinct positive atoms.  [~keep]: only the positive atoms [keep]
      accepts are counted, the others read as if they were absent from their
      clauses' heads; the default accepts all *)

  val cnf_pure_fvs_of :
    sort_env_map -> sort_env_map -> term -> Ident.tvar Set.Poly.t option
  (** [Some s]: [s] is the union of [Term.fvs_of] over the pure parts of the
      clauses of [cnf_of exi_senv uni_senv t] ([t] in NNF); [None] when [t]
      holds a [let] level, which rewrites the clauses.  Read by the same
      walker as [cnf_of], without the clauses, in time linear in [t] times
      the size of the sets *)

  val cnf_member_pairs_of :
    classify:(pos:bool -> term -> 'l option) ->
    sort_env_map ->
    sort_env_map ->
    term ->
    ('l * 'l) Set.Poly.t option
  (** [Some s]: [s] is the set of pairs [(l1, l2)], [l1 <= l2] by
      [Stdlib.compare], such that some clause of [cnf_of exi_senv uni_senv t]
      ([t] in NNF) has two distinct atom members (a positive and a negative
      atom are distinct members) to which [classify ~pos] gives [Some l1] and
      [Some l2]; members given [None] are left out.  [None] when [t] holds a
      [let] level, which rewrites the clauses.  Read by the same walker as
      [cnf_of], without the clauses, in time linear in [t] times the square
      of the number of labels *)

  val cnf_body_names_heads_of :
    (Ident.tvar -> int) ->
    sort_env_map ->
    sort_env_map ->
    term ->
    (int list * [ `Zero | `One of term | `Many ]) Set.Poly.t option
  (** [Some s]: [s] is the image of [cnf_of exi_senv uni_senv t] ([t] in
      NNF) under the map from a clause to the strictly increasing list of the
      ids of the unknowns its negative atoms apply, paired with its positive
      atoms abstracted to none, the one atom, or two or more distinct ones;
      [None] when [t] holds a [let] level *)

  val cnf_pvar_name_ids_of :
    (Ident.tvar -> int) ->
    sort_env_map ->
    sort_env_map ->
    term ->
    (int list * int list) Set.Poly.t
  (** [cnf_pvar_name_ids_of id_of]: [cnf_pvar_names_of] with each name set
      given as the strictly increasing list of [id_of] of its names; [id_of]
      must be injective on the names met *)

  val cnf_name_facts_empty : cnf_name_facts
  (** the facts of the empty set of clauses *)

  val cnf_name_facts_unit : cnf_name_facts
  (** the facts of the set holding one clause without atoms *)

  val cnf_name_facts_pos : int -> cnf_name_facts
  (** the facts of [{({a}, {})}] *)

  val cnf_name_facts_neg : int -> cnf_name_facts
  (** the facts of [{({}, {g})}] *)

  val cnf_name_facts_union : cnf_name_facts -> cnf_name_facts -> cnf_name_facts
  (** the facts of [S1 union S2] from those of [S1] and [S2] *)

  val cnf_name_facts_product :
    cnf_name_facts -> cnf_name_facts -> cnf_name_facts
  (** the facts of [{c1 + c2 | c1 in S1, c2 in S2}] from those of [S1] and
      [S2] *)

  val cnf_name_facts_of_pairs : (int list * int list) list -> cnf_name_facts
  (** the facts of a set of clauses given as its pairs, directly from the
      definitions (the reference the algebra is tested against) *)

  val cnf_pvar_name_facts_of :
    (Ident.tvar -> int) ->
    sort_env_map ->
    sort_env_map ->
    term ->
    cnf_name_facts
  (** [cnf_pvar_name_facts_of id_of exi_senv uni_senv t]: the
      [cnf_name_facts] of [cnf_pvar_name_ids_of id_of exi_senv uni_senv t],
      computed without that set; raises where it raises.  The cost is the
      walk of [t] times a union or product of facts at each node, each
      polynomial in the number of unknowns met, where the set of pairs can
      grow exponentially in the number of disjunctions *)

  val nnf_of : term -> term

  val nnf_of_shared : unit -> term -> term
  (** [nnf_of_shared ()] is a function [nnf] with [nnf t] equal to [nnf_of t]
      for every [t], which remembers the image of every node it meets, and of
      the negation of every node, by physical identity for as long as [nnf]
      lives *)

  val elim_imp : term -> term

  val with_shared_nnf_cnf : (unit -> 'a) -> 'a
  (** [with_shared_nnf_cnf f] runs [f] with tables, local to this domain and
      dropped when [f] returns or raises, in which [nnf_of] remembers the
      image of every node it meets and [cnf_of] whether a subterm mentions an
      unknown, both by physical identity: the same results as outside, the
      images shared wherever their arguments were *)
end

module BoolTerm : BoolTermType = struct
  include Term

  type sym +=
    | True
    | False
    | Not
    | And
    | Or
    | Imply
    | Iff
    | Xor
    | IfThenElse
    | Eq
    | Neq

  type Sort.t += SBool
  type termlit += BoolLit of bool

  (** Sorts *)

  let bb = Sort.mk_arrow SBool SBool
  let bbb = Sort.mk_arrow SBool bb

  let sym_sort_map =
    Map.Poly.of_alist_exn
      [
        (True, SBool);
        (False, SBool);
        (Not, bb);
        (And, bbb);
        (Or, bbb);
        (Imply, bbb);
        (Iff, bbb);
        (Xor, bbb);
        ( IfThenElse,
          let var = Ident.mk_fresh_svar () in
          Sort.SForAll
            ( var,
              Sort.mk_arrow SBool
              @@ Sort.mk_arrow (Sort.SVar var)
              @@ Sort.mk_arrow (Sort.SVar var)
              @@ Sort.SVar var ) );
        ( Eq,
          let var = Ident.mk_fresh_svar () in
          Sort.SForAll
            ( var,
              Sort.mk_arrow (Sort.SVar var)
              @@ Sort.mk_arrow (Sort.SVar var) SBool ) );
        ( Neq,
          let var = Ident.mk_fresh_svar () in
          Sort.SForAll
            ( var,
              Sort.mk_arrow (Sort.SVar var)
              @@ Sort.mk_arrow (Sort.SVar var) SBool ) );
      ]

  let sort_of_sym = Map.Poly.find_exn sym_sort_map
  let arity_of_sym = Term.open_arity_of_sym sort_of_sym

  (** Printing *)

  let str_of_sym = function
    | True -> "True"
    | False -> "False"
    | Not -> "Not"
    | And -> "And"
    | Or -> "Or"
    | Imply -> "Imply"
    | Iff -> "Iff"
    | Xor -> "Xor"
    | IfThenElse -> "IfThenElse"
    | Eq -> "Eq"
    | Neq -> "Neq"
    | _ -> failwith "BoolTerm.str_of_sym"

  let str_of_termlit = function
    | BoolLit true -> "true"
    | BoolLit false -> "false"
    | _ -> assert false

  let str_of_sort_theory = function
    | SBool -> "bool"
    | _ -> failwith "unknown sort in BoolTerm.str_of_sort_theory"

  let str_of_sort = open_str_of_sort str_of_sort_theory
  let str_of = open_str_of str_of_sort str_of_sym

  (** Construction *)

  let mk_bool b = if b then mk_con True else mk_con False
  let mk_and () = mk_con And
  let mk_or () = mk_con Or
  let mk_not () = mk_con Not
  let mk_imply () = mk_con Imply
  let mk_xor () = mk_con Xor
  let mk_iff () = mk_con Iff
  let mk_ite = mk_tyapp (mk_con IfThenElse)
  let mk_bool_ite () = mk_ite SBool
  let mk_eq = mk_tyapp (mk_con Eq)
  let mk_neq = mk_tyapp (mk_con Neq)
  let mk_bool_eq () = mk_eq SBool
  let mk_bool_neq () = mk_neq SBool

  let and_of phis =
    let rec aux acc = function
      | [] -> ( match acc with None -> mk_bool true | Some phi -> phi)
      | Con (True, _) :: phis' -> aux acc phis'
      | Con (False, _) :: _ -> mk_bool false
      | phi :: phis' -> (
          match acc with
          | None -> aux (Some phi) phis'
          | Some phi' -> aux (Some (mk_apps (mk_and ()) [ phi'; phi ])) phis')
    in
    aux None phis

  let or_of phis =
    let rec aux acc = function
      | [] -> ( match acc with None -> mk_bool false | Some phi -> phi)
      | Con (False, _) :: phis' -> aux acc phis'
      | Con (True, _) :: _ -> mk_bool true
      | phi :: phis' -> (
          match acc with
          | None -> aux (Some phi) phis'
          | Some phi' -> aux (Some (mk_apps (mk_or ()) [ phi'; phi ])) phis')
    in
    aux None phis

  (* [or_of_parts parts], for [parts] a list of pairs [(phi, phi')]: the
     disjunction [or_of] builds from the [phi]s -- the same constants dropped,
     the same stop at a [true], the same left-nested shape -- with each [phi]
     replaced by its [phi'].

     Contract: for a map [f] that sends every constant to itself and
     distributes over an application of [Or] to two arguments,
     [or_of_parts (List.map phis ~f:(fun p -> (p, f p)))] is [f (or_of phis)].
     A caller substituting into many disjunctions that share most of their
     disjuncts substitutes the shared ones once and assembles each
     disjunction with this. *)
  let or_of_parts parts =
    let rec aux acc = function
      | [] -> ( match acc with None -> mk_bool false | Some phi -> phi)
      | (Con (False, _), _) :: parts' -> aux acc parts'
      | (Con (True, _), _) :: _ -> mk_bool true
      | (_, phi) :: parts' -> (
          match acc with
          | None -> aux (Some phi) parts'
          | Some phi' -> aux (Some (mk_apps (mk_or ()) [ phi'; phi ])) parts')
    in
    aux None parts

  (* [or_of_parts] with the result built in another representation: [bool b]
     stands for the constant [b] and [or_ a b] for the disjunction of two
     parts already built.  The constants are recognised on each pair's first
     component, as [or_of_parts] recognises them.

     Contract: for a map [g] with [g (mk_bool b) = bool b] and
     [g (Or t1 t2) = or_ (g t1) (g t2)],
     [fold_or_of_parts ~bool ~or_ (List.map parts ~f:(fun (p, p') -> (p, g p')))]
     is [g (or_of_parts parts)]. *)
  let fold_or_of_parts ~bool ~or_ parts =
    let rec aux acc = function
      | [] -> ( match acc with None -> bool false | Some phi -> phi)
      | (Con (False, _), _) :: parts' -> aux acc parts'
      | (Con (True, _), _) :: _ -> bool true
      | (_, phi) :: parts' -> (
          match acc with
          | None -> aux (Some phi) parts'
          | Some phi' -> aux (Some (or_ phi' phi)) parts')
    in
    aux None parts

  let rec neg_of = function
    | Let (v, s, d, b, i) -> Let (v, s, d, neg_of b, i)
    | term -> mk_app (mk_not ()) term

  let imply_of t1 t2 = mk_apps (mk_imply ()) [ t1; t2 ]
  let eq_of ty t1 t2 = mk_apps (mk_eq ty) [ t1; t2 ]
  let neq_of ty t1 t2 = mk_apps (mk_neq ty) [ t1; t2 ]
  let ite_of ty t1 t2 t3 = mk_apps (mk_ite ty) [ t1; t2; t3 ]

  let mk_forall args term =
    List.fold_right args ~init:term ~f:(Tuple2.uncurry (mk_bind Forall))

  let mk_exists args term =
    List.fold_right args ~init:term ~f:(Tuple2.uncurry (mk_bind Exists))

  let forall = mk_binds Forall
  let exists = mk_binds Exists

  (** Destruction *)

  let let_not t =
    match let_app t with Con (Not, _), t, _ -> t | _, _, _ -> assert false

  (** Evaluation *)

  let is_termlit = function BoolLit _ -> true | _ -> false
  let of_termlit = function BoolLit b -> mk_bool b | _ -> assert false

  let assert_sort_check_of_theory sort lit =
    match (sort, lit) with SBool, BoolLit _ -> () | _ -> assert false

  let assert_sort_check = open_assert_sort_check assert_sort_check_of_theory

  let eval_sym = function
    | True -> BoolLit true
    | False -> BoolLit false
    | Not ->
        FunLit (function BoolLit x -> BoolLit (not x) | _ -> assert false)
    | And ->
        FunLit
          (function
          | BoolLit x ->
              FunLit
                (function BoolLit y -> BoolLit (x && y) | _ -> assert false)
          | _ -> assert false)
    | Or ->
        FunLit
          (function
          | BoolLit x ->
              FunLit
                (function BoolLit y -> BoolLit (x || y) | _ -> assert false)
          | _ -> assert false)
    | Imply ->
        FunLit
          (function
          | BoolLit x ->
              FunLit
                (function
                | BoolLit y -> BoolLit ((not x) || y)
                | _ -> assert false)
          | _ -> assert false)
    | Iff ->
        FunLit
          (function
          | BoolLit x ->
              FunLit
                (function
                | BoolLit y -> BoolLit Stdlib.(x = y)
                | _ -> assert false)
          | _ -> assert false)
    | Xor ->
        FunLit
          (function
          | BoolLit x ->
              FunLit
                (function
                | BoolLit y -> BoolLit Stdlib.(x <> y)
                | _ -> assert false)
          | _ -> assert false)
    | IfThenElse ->
        SFunLit
          (fun sort ->
            FunLit
              (function
              | BoolLit t1 ->
                  FunLit
                    (fun l2 ->
                      assert_sort_check sort l2;
                      FunLit
                        (fun l3 ->
                          assert_sort_check sort l3;
                          if t1 then l2 else l3))
              | _ -> assert false))
    | Eq ->
        SFunLit
          (fun sort ->
            FunLit
              (fun l1 ->
                assert_sort_check sort l1;
                FunLit
                  (fun l2 ->
                    assert_sort_check sort l2;
                    BoolLit Stdlib.(l1 = l2))))
    | Neq ->
        SFunLit
          (fun sort ->
            FunLit
              (fun l1 ->
                assert_sort_check sort l1;
                FunLit
                  (fun l2 ->
                    assert_sort_check sort l2;
                    BoolLit Stdlib.(l1 <> l2))))
    | _ -> assert false

  let eval = open_eval eval_sym of_termlit

  (** Observation *)

  let is_bool term =
    if is_con term then
      let sym, _ = let_con term in
      Stdlib.(sym = True) || Stdlib.(sym = False)
    else false

  let is_bool_sort = function SBool -> true | _ -> false

  let is_true term =
    if is_con term then
      let sym, _ = let_con term in
      Stdlib.(sym = True)
    else false

  let is_false term =
    if is_con term then
      let sym, _ = let_con term in
      Stdlib.(sym = False)
    else false

  let is_not term =
    if is_app term then
      let t, _, _ = let_app term in
      if is_con t then
        let sym, _ = let_con t in
        Stdlib.(sym = Not)
      else false
    else false

  let rec is_pvar_app exi_senv uni_senv = function
    | Var (tvar, _) -> (
        match (Map.Poly.find exi_senv tvar, Map.Poly.find uni_senv tvar) with
        | Some sort, None -> is_bool_sort @@ Sort.ret_of sort
        | None, Some _ -> false
        | Some _, Some _ ->
            failwith
              (sprintf "[is_pvar_app] %s is bound twice"
                 (Ident.name_of_tvar tvar))
        | None, None ->
            failwith
              (sprintf "[is_pvar_app] %s is not bound" (Ident.name_of_tvar tvar))
        )
    | App (t, _, _) -> is_pvar_app exi_senv uni_senv t
    | _ -> false

  let rec is_fvar_app fenv = function
    | Var (tvar, _) -> Map.Poly.mem fenv tvar
    | App (t, _, _) -> is_fvar_app fenv t
    | _ -> false

  (* The operands of a nest of applications of a symbol [is_op] accepts, left
     to right.  The list is built onto an accumulator: [and_of] and [or_of]
     nest to the left, and appending the left operand's list at every level,
     as a [concat_map] does, made this quadratic in the number of operands,
     which on a resolvent of tens of thousands of disjuncts was most of the
     time of the passes that start by listing them. *)
  let operands_of is_op t =
    let rec go t acc =
      match t with
      | App (_, _, _) -> (
          match let_apps t with
          | Con (op, _), args when is_op op ->
              List.fold_right args ~init:acc ~f:go
          | _, _ -> t :: acc)
      | t -> t :: acc
    in
    go t []

  let conjuncts_of = operands_of (function And -> true | _ -> false)
  let disjuncts_of = operands_of (function Or -> true | _ -> false)

  (** Transformation *)

  (* [Set.mem (fvs_of term) x] without building the set, stopping at the first
     occurrence.  As in [fvs_of] (and unlike [occurs_free]), a [Let] binds its
     variable in its definition as well as in its body. *)
  let rec mem_fvs_of x = function
    | Var (var, _) ->
        Stdlib.(var = x)
        && (not (LogicOld.is_dummy_term var None))
        && (not @@ Map.Poly.mem (LogicOld.get_fenv ()) var)
    | Con (_, _) -> false
    | App (t1, t2, _) -> mem_fvs_of x t1 || mem_fvs_of x t2
    | Bin (_, var, _, t, _) -> Stdlib.(var <> x) && mem_fvs_of x t
    | Let (var, _, t1, t2, _) ->
        Stdlib.(var <> x) && (mem_fvs_of x t1 || mem_fvs_of x t2)
    | TyApp (t, _, _) | TyLam (_, t, _) -> mem_fvs_of x t

  (* With [COAR_CHECK_CNF_LET_CHAIN=1], [insert_let] also builds the
     free-variable set and [aux_let_chain] also asks each level's test as [aux]
     asked it before; after each chain the running counts (levels, their
     disagreements, occurrence tests, their disagreements) are printed to
     stderr.  A nonzero second or fourth count refutes the argument at
     [aux_let_chain] or [mem_fvs_of]. *)
  let check_cnf_let_chain =
    lazy
      (match Sys.getenv "COAR_CHECK_CNF_LET_CHAIN" with
      | Some ("1" | "true" | "yes") -> true
      | _ -> false)

  let cnf_let_chain_counts = Array.init 6 ~f:(fun _ -> Atomic.make 0)

  (* [cnf_of] calls this once per [let] level per literal and argument, so the
     occurrence test is [mem_fvs_of]: the same answer as the free-variable set,
     without building one per call *)
  let insert_let var sort def info term =
    let occurs = mem_fvs_of var term in
    if Lazy.force check_cnf_let_chain then (
      Atomic.incr cnf_let_chain_counts.(2);
      let in_set = Set.mem (fvs_of term) var in
      if Bool.(in_set <> occurs) then
        Atomic.incr cnf_let_chain_counts.(3));
    if occurs then
      let var' = Ident.mk_fresh_tvar () in
      Let (var', sort, def, rename (Map.Poly.singleton var var') term, info)
    else term

  let insert_let_var_app var sort def info atom =
    let x, ts = let_var_app atom in
    mk_var_app x @@ List.map ts ~f:(insert_let var sort def info)

  (* Physical tables for [nnf_of] and for the unknown test of [cnf_of]: on a
     set of clauses whose pure parts are disjunctions of the same physical
     subformulas, both walked every shared subformula once per clause, and
     [nnf_of] rebuilt it once per clause, so a set that shares its parts
     came out of one pass with every part copied.  Keys are compared by
     physical identity, and hashed by address
     ([Common.Ext.Hashtbl.phys_hash]), which only spreads the buckets.  The unknown test is remembered with the set of unknowns it
     was asked for, and reused for an equal set. *)
  module NnfPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = term

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  type nnf_cnf_tables = {
    nnf_tbl : term NnfPhysTbl.t;
    none_tbl : (Ident.tvar Set.Poly.t * bool) NnfPhysTbl.t;
  }

  let nnf_cnf_scope : nnf_cnf_tables option Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  let with_shared_nnf_cnf f =
    match Domain.DLS.get nnf_cnf_scope with
    | Some _ -> f ()
    | None ->
        Domain.DLS.set nnf_cnf_scope
          (Some
             {
               nnf_tbl = NnfPhysTbl.create 16;
               none_tbl = NnfPhysTbl.create 16;
             });
        Exn.protect ~f ~finally:(fun () -> Domain.DLS.set nnf_cnf_scope None)

  let rec nnf_of t =
    match Domain.DLS.get nnf_cnf_scope with
    | None -> nnf_of_node t
    | Some tbls -> (
        match NnfPhysTbl.find_opt tbls.nnf_tbl t with
        | Some t' -> t'
        | None ->
            let t' = nnf_of_node t in
            NnfPhysTbl.add tbls.nnf_tbl t t';
            t')

  and nnf_of_node t =
    nnf_of_node_with ~pos:nnf_of ~neg:(fun u -> nnf_of (neg_of u)) t

  (* [nnf_of_node_with ~pos ~neg t]: one step of [nnf_of] at the root of [t],
     [pos u] standing for [nnf_of u] and [neg u] for [nnf_of (neg_of u)] on
     the parts *)
  and nnf_of_node_with ~pos ~neg = function
    | App (Con (Not, _), Con (True, _), _) ->
        (* not true -> false *)
        mk_bool false
    | App (Con (Not, _), Con (False, _), _) ->
        (* not false -> true *)
        mk_bool true
    | App (Con (Not, _), App (Con (Not, _), t, _), _) ->
        (* not (not t) -> t *)
        pos t
    | App (Con (Not, _), App (App (Con (And, _), t1, _), t2, _), _) ->
        (* not (t1 and t2) -> (not t1) or (not t2) *)
        mk_apps (mk_or ()) [ neg t1; neg t2 ]
    | App (Con (Not, _), App (App (Con (Or, _), t1, _), t2, _), _) ->
        (* not (t1 or t2) -> (not t1) and (not t2) *)
        mk_apps (mk_and ()) [ neg t1; neg t2 ]
    | App (Con (Not, _), App (App (Con (Imply, _), t1, _), t2, _), _) ->
        (* not (t1 => t2) -> t1 and (not t2) *)
        mk_apps (mk_and ()) [ pos t1; neg t2 ]
    | App (Con (Not, _), App (App (Con (Iff, _), t1, _), t2, _), _) ->
        (* not (t1 <=> t2) -> t1 <> t2 *)
        mk_apps (mk_neq SBool) [ pos t1; pos t2 ]
    | App (Con (Not, _), App (App (Con (Xor, _), t1, _), t2, _), _) ->
        (* not (t1 xor t2) -> t1 = t2 *)
        mk_apps (mk_eq SBool) [ pos t1; pos t2 ]
    | App (Con (Not, _), Bin (Forall, x, s, t, _), _) ->
        mk_bind Exists x s (neg t)
    | App (Con (Not, _), Bin (Exists, x, s, t, _), _) ->
        mk_bind Forall x s (neg t)
    | App (Con (Not, _), Let (v, s, d, b, _), _) ->
        mk_let v s (pos d) (neg b)
    | App (Con (Not, _), t, _) as term -> (
        match let_apps t with
        | TyApp (Con (Eq, _), s, _), [ t1; t2 ] ->
            pos @@ mk_apps (mk_neq s) [ t1; t2 ]
        | TyApp (Con (Neq, _), s, _), [ t1; t2 ] ->
            pos @@ mk_apps (mk_eq s) [ t1; t2 ]
        | _ -> term)
    | App (App (Con (And, _), t1, _), t2, _) ->
        mk_apps (mk_and ()) [ pos t1; pos t2 ]
    | App (App (Con (Or, _), t1, _), t2, _) ->
        mk_apps (mk_or ()) [ pos t1; pos t2 ]
    | App (App (Con (Imply, _), t1, _), t2, _) ->
        mk_apps (mk_or ()) [ neg t1; pos t2 ]
    | App (App (Con (Iff, _), t1, _), t2, _) ->
        (* t1 <=> t2 -> t1 = t2 *)
        pos @@ mk_apps (mk_eq SBool) [ t1; t2 ]
    | App (App (Con (Xor, _), t1, _), t2, _) ->
        (* t1 xor t2 -> t1 <> t2 *)
        pos @@ mk_apps (mk_neq SBool) [ t1; t2 ]
    | Bin (b, x, s, t, _) -> mk_bind b x s (pos t)
    | Let (v, s, d, b, _) -> mk_let v s (pos d) (pos b)
    | term -> (
        match let_apps term with
        | TyApp (Con (Eq, _), SBool, _), [ t1; t2 ] ->
            mk_apps (mk_eq SBool) [ pos t1; pos t2 ]
        (* t1 = t2 -> (t1 and t2) or (not t1 and not t2) *)
        (*mk_apps (mk_or ()) [mk_apps (mk_and ()) [nnf_of t1; nnf_of t2];
                             mk_apps (mk_and ()) [nnf_of @@ neg_of t1; nnf_of @@ neg_of t2]]*)
        (* t1 = t2 -> (not t1 or t2) and (t1 or not t2) *)
        (*mk_apps (mk_and ()) [mk_apps (mk_or ()) [nnf_of @@ neg_of t1; nnf_of t2];
                             mk_apps (mk_or ()) [nnf_of t1; nnf_of @@ neg_of t2]]*)
        | TyApp (Con (Neq, _), SBool, _), [ t1; t2 ] ->
            mk_apps (mk_neq SBool) [ pos t1; pos t2 ]
        (* t1 <> t2 -> (t1 and not t2) or (not t1 and t2) *)
        (*mk_apps (mk_or ()) [mk_apps (mk_and ()) [nnf_of t1; nnf_of @@ neg_of t2];
                             mk_apps (mk_and ()) [nnf_of @@ neg_of t1; nnf_of t2]]*)
        (* t1 <> t2 -> (t1 or t2) and (not t1 or not t2) *)
        (*mk_apps (mk_and ()) [mk_apps (mk_or ()) [nnf_of t1; nnf_of t2];
                             mk_apps (mk_or ()) [nnf_of @@ neg_of t1; nnf_of @@ neg_of t2]]*)
        | _ -> term)

  let nnf_of_shared () =
    let tpos = NnfPhysTbl.create 16 and tneg = NnfPhysTbl.create 16 in
    let rec pos t =
      match NnfPhysTbl.find_opt tpos t with
      | Some t' -> t'
      | None ->
          let t' = nnf_of_node_with ~pos ~neg t in
          NnfPhysTbl.add tpos t t';
          t'
    and neg t =
      match NnfPhysTbl.find_opt tneg t with
      | Some t' -> t'
      | None ->
          let t' = nnf_of_node_with ~pos ~neg (neg_of t) in
          NnfPhysTbl.add tneg t t';
          t'
    in
    pos

  (* Does [t] mention one of [unknowns] freely?  [fvs_of] answers that by
     building the whole free-variable set of [t] and handing it to a
     disjointness test against the key set of the signature, rebuilt from the
     map at every call -- two full walks and two sets thrown away at every node
     of the recursion below, where on the great majority of nodes the subterm
     mentions no unknown at all.  Asked directly, the question stops at the
     first unknown met and allocates nothing on the way.  The exclusions are
     [fvs_of]'s: a variable bound inside [t] (a [Let] binds its variable in its
     body only, its definition being outside the name's scope), a dummy
     variable, and a name of the process-global function environment; the
     cheap membership test comes
     first so that the two lookups are paid only for a variable that is an
     unknown. *)
  let rec mentions_none_of unknowns bound = function
    | Var (var, _) ->
        (not (Set.mem unknowns var))
        || Set.mem bound var
        || LogicOld.is_dummy_term var None
        || Map.Poly.mem (LogicOld.get_fenv ()) var
    | Con (_, _) -> true
    | App (t1, t2, _) ->
        mentions_none_of unknowns bound t1 && mentions_none_of unknowns bound t2
    | Bin (_, var, _, t1, _) -> mentions_none_of unknowns (Set.add bound var) t1
    | Let (var, _, t1, t2, _) ->
        mentions_none_of unknowns bound t1
        && mentions_none_of unknowns (Set.add bound var) t2
    | TyApp (t, _, _) | TyLam (_, t, _) -> mentions_none_of unknowns bound t

  (* [mentions_none_of unknowns Set.Poly.empty t], remembered in a scope of
     [with_shared_nnf_cnf] at application nodes, whose answer is the
     conjunction of their two sides' (an application binds nothing); a
     binder is asked as before *)
  let rec mentions_none_of_closed unknowns t =
    match (t, Domain.DLS.get nnf_cnf_scope) with
    | App (t1, t2, _), Some tbls -> (
        match NnfPhysTbl.find_opt tbls.none_tbl t with
        | Some (us, b) when phys_equal us unknowns || Set.equal us unknowns ->
            b
        | _ ->
            let b =
              mentions_none_of_closed unknowns t1
              && mentions_none_of_closed unknowns t2
            in
            NnfPhysTbl.replace tbls.none_tbl t (unknowns, b);
            b)
    | _ -> mentions_none_of unknowns Set.Poly.empty t

  let wrap_let_level var sort def info res =
    Set.Poly.map res ~f:(fun (ps, ns, phis) ->
        ( Set.Poly.map ~f:(insert_let_var_app var sort def info) ps,
          Set.Poly.map ~f:(insert_let_var_app var sort def info) ns,
          Set.Poly.singleton @@ insert_let var sort def info @@ or_of
          @@ Set.to_list phis ))

  let wrap_let_levels_one levels (ps, ns, phis) =
        let phi = or_of @@ Set.to_list phis in
        let fvs = ref (fvs_of phi) in
        let outer_first = ref [] in
        let wrap_pure var sort def info =
          if Set.mem !fvs var then (
            let var' = Ident.mk_fresh_tvar () in
            fvs := Set.union (fvs_of def) (Set.remove !fvs var);
            outer_first := (var, var', sort, def, info) :: !outer_first)
        in
        (* the free variables of the literals' arguments, kept as [fvs] is
           for the pure part: a level whose variable is not among them
           leaves every argument as it is ([insert_let] returns its term and
           draws no name), so the literals are not rebuilt for it (4,279
           levels over a literal of about 3,000 arguments, none of them
           mentioning a bound variable, took longer than 30 s of one
           HWMCC'25 bit-vector input).  The names are drawn in an explicit
           order, pure part, then [ns], then [ps]: the order in which the
           native compiler evaluates [wrap_let_level]'s tuple.  A tuple here
           would leave the order to the compiler, and it was found to differ
           between the two functions. *)
        let arg_fvs =
          ref
            (Set.Poly.union_list
            @@ List.concat_map (Set.to_list ps @ Set.to_list ns)
                 ~f:(fun atom -> List.map (snd (let_var_app atom)) ~f:fvs_of)
            )
        in
        let ps, ns =
          List.fold levels ~init:(ps, ns)
            ~f:(fun (ps, ns) (var, sort, def, info) ->
              if Set.mem !arg_fvs var then (
                wrap_pure var sort def info;
                let ns =
                  Set.Poly.map ~f:(insert_let_var_app var sort def info) ns
                in
                let ps =
                  Set.Poly.map ~f:(insert_let_var_app var sort def info) ps
                in
                arg_fvs := Set.union (fvs_of def) (Set.remove !arg_fvs var);
                (ps, ns))
              else (
                wrap_pure var sort def info;
                (ps, ns)))
        in
        let rec build map = function
          | [] -> rename map phi
          | (var, var', sort, def, info) :: inner ->
              Let
                ( var',
                  sort,
                  rename map def,
                  build (Map.Poly.set map ~key:var ~data:var') inner,
                  info )
        in
        Set.Poly.singleton
          (ps, ns, Set.Poly.singleton @@ build Map.Poly.empty !outer_first)

  (* [wrap_let_level] for each of [levels] (innermost first) in turn.  On a
     single clause, the pure part is wrapped in one pass at the end instead
     of once per level: [insert_let] renames the whole wrapped term at every
     level whose variable occurs in it, so a chain of n levels cost n walks of
     the growing term (823 levels, 12.7 s of one HWMCC'25 bit-vector input).
     The result is the same term with the same fresh names:
     - the occurrence test reads a free-variable set kept alongside, updated
       as [fvs_of] gives it for the wrapped term:
       [fvs_of (let x' = d in rename {x |-> x'} p)] is
       [fvs_of d + (fvs_of p - x)] when [x] occurs and [x'] is fresh;
     - the renamings commute into one: [rename {x |-> x'}] passes under a
       binder of the fresh [x'] unchanged, so the result is
       [let x1' = d1 in let x2' = rho1 d2 in ... rhok p] with [rhoi] the
       renamings of the levels outside level [i+1], an inner level overriding
       an outer one of the same variable, and [rename] with a map is the
       composition of [rename] with its entries;
     - every fresh name is drawn at the point [wrap_let_level] draws it,
       inside the same tuple, so the names and their order are the same.
     Several clauses are wrapped level by level as before: [Set.Poly.map]
     visits them in their order, which the wrapped terms decide. *)
  let wrap_let_levels levels res =
    let level_by_level res =
      List.fold levels ~init:res ~f:(fun res (var, sort, def, info) ->
          wrap_let_level var sort def info res)
    in
    match Set.to_list res with
    | [ clause ] ->
        if Lazy.force check_cnf_let_chain then (
          (* both ways from the same fresh-name state *)
          let scope = Ident.fresh_replay_scope () in
          let replay f = Ident.with_replayed_fresh_names ~scope f in
          let one = replay (fun () -> wrap_let_levels_one levels clause) in
          let each = replay (fun () -> level_by_level res) in
          Atomic.incr cnf_let_chain_counts.(4);
          let same =
            match (Set.to_list one, Set.to_list each) with
            | [ (ps1, ns1, phis1) ], [ (ps2, ns2, phis2) ] ->
                Set.equal ps1 ps2 && Set.equal ns1 ns2
                && Set.equal phis1 phis2
            | _ -> false
          in
          if not same then Atomic.incr cnf_let_chain_counts.(5));
        wrap_let_levels_one levels clause
    | _ -> level_by_level res

  (* The clausal form's case analysis, over any algebra of clause sets
     [ops].  [cnf_of] is its instance on concrete clauses
     (positive atoms, negative atoms, pure disjuncts); [cnf_pvar_names_of]
     its instance on each clause's names of unknowns.  One walker for both,
     so that the names form is the image of the concrete form by
     construction: every decision (which subterm is an atom, which is pure,
     which equivalence is expanded) is taken by the same code on the same
     term, and the algebras differ only in what they record.  Requirements on
     an instance, for the image property: [top] is the empty set (a true
     disjunct), [bot] the one empty clause, [conj] a union, [disj] the
     pairwise union of the two sides' clauses, [let_] a map over the clauses,
     [let_levels levels] the same result as [let_] applied for each of
     [levels] in turn (innermost first; it exists so that the concrete
     instance can wrap a long [let] chain in one pass), and none of them drops
     or merges two clauses whose recorded parts differ. *)
  type 'r cnf_ops = {
    top : 'r;
    bot : 'r;
    pure : term -> 'r;
    pos : term -> 'r;
    neg : term -> 'r;
    conj : 'r -> 'r -> 'r;
    disj : 'r -> 'r -> 'r;
    let_ : Ident.tvar -> Sort.t -> term -> info -> 'r -> 'r;
    let_levels : (Ident.tvar * Sort.t * term * info) list -> 'r -> 'r;
  }

  let rec aux ops exi_senv unknowns senv t k =
    match t with
    | Con (True, _) | App (Con (Not, _), Con (False, _), _) -> k ops.top
    | Con (False, _) | App (Con (Not, _), Con (True, _), _) -> k ops.bot
    | Let _ -> aux_let_chain ops exi_senv unknowns senv t k
    | t when mentions_none_of_closed unknowns t -> k (ops.pure t)
    | App (Con (Not, _), t, _) ->
        if is_pvar_app exi_senv senv t then k (ops.neg t)
        else (* not reachable? *) k (ops.pure (neg_of t))
    | App (App (Con (And, _), t1, _), t2, _) ->
        aux ops exi_senv unknowns senv t1 (fun res1 ->
            aux ops exi_senv unknowns senv t2 (fun res2 ->
                k (ops.conj res1 res2)))
    | App (App (Con (Or, _), t1, _), t2, _) ->
        aux ops exi_senv unknowns senv t1 (fun res1 ->
            aux ops exi_senv unknowns senv t2 (fun res2 ->
                k (ops.disj res1 res2)))
    | t -> (
        if is_pvar_app exi_senv senv t then k (ops.pos t)
        else if mentions_none_of_closed unknowns t then k (ops.pure t)
        else
          let fenv = LogicOld.get_fenv () in
          match let_apps t with
          | TyApp (Con (Eq, _), SBool, _), [ t1; t2 ]
            when (not (is_fvar_app fenv t1)) && not (is_fvar_app fenv t2) ->
              (* t1 = t2 -> (not t1 or t2) and (t1 or not t2) *)
              aux ops exi_senv unknowns senv
                (mk_apps (mk_and ())
                   [
                     mk_apps (mk_or ()) [ nnf_of @@ neg_of t1; nnf_of t2 ];
                     mk_apps (mk_or ()) [ nnf_of t1; nnf_of @@ neg_of t2 ];
                   ])
                k
          | TyApp (Con (Neq, _), SBool, _), [ t1; t2 ]
            when (not (is_fvar_app fenv t1)) && not (is_fvar_app fenv t2) ->
              (* t1 <> t2 -> (t1 or t2) and (not t1 or not t2) *)
              aux ops exi_senv unknowns senv
                (mk_apps (mk_and ())
                   [
                     mk_apps (mk_or ()) [ nnf_of t1; nnf_of t2 ];
                     mk_apps (mk_or ())
                       [ nnf_of @@ neg_of t1; nnf_of @@ neg_of t2 ];
                   ])
                k
          | _ -> (* not reachable *) k (ops.pure t))

  (* [aux] on a chain [let x1 = d1 in ... let xn = dn in b] ([b] not a [let]):
     the same continuations, sets and order as reading it one [let] at a time
     (a level whose suffix mentions no unknown is one pure literal; otherwise
     the body's clauses are wrapped in the level's binding), but the unknown
     test of every suffix is taken from one pass.  Asked per level, each test
     walked the whole rest of the chain, so a chain of n [let]s over a body of
     size m cost n * (m + the definitions) (351 levels, 67 million nodes on a
     CHC-COMP 2025 bit-vector input).
     Exact when no [xj] names an unknown: [mentions_none_of] consults its bound
     set only for a variable that is an unknown, so binding [xj] changes none
     of its answers, and the test of the suffix from [j] is the conjunction of
     the tests of [dj], ..., [dn] and [b], each with nothing bound.  Otherwise
     the chain is read one level at a time as before. *)
  and aux_let_chain ops exi_senv unknowns senv t k =
    let rec chain levels = function
      | Let (var, sort, def, body, info) as t ->
          chain ((t, var, sort, def, info) :: levels) body
      | body -> (levels, body)
    in
    let inner_first, body = chain [] t in
    if
      List.exists inner_first ~f:(fun (_, var, _, _, _) ->
          Set.mem unknowns var)
    then
      match t with
      | Let (var, sort, def, body, info)
        when not (mentions_none_of_closed unknowns t) ->
          aux ops exi_senv unknowns
            (Map.Poly.set senv ~key:var ~data:sort)
            body
            (fun res -> k (ops.let_ var sort def info res))
      | t ->
          k (ops.pure t)
    else
      let _, levels =
        List.fold inner_first
          ~init:(mentions_none_of_closed unknowns body, [])
          ~f:(fun (none_rest, levels) (t, var, sort, def, info) ->
            let none = mentions_none_of_closed unknowns def && none_rest in
            (none, (t, var, sort, def, info, none) :: levels))
      in
      if Lazy.force check_cnf_let_chain then (
        List.iter levels ~f:(fun (t, _, _, _, _, none) ->
            Atomic.incr cnf_let_chain_counts.(0);
            let asked = mentions_none_of unknowns Set.Poly.empty t in
            if Bool.(asked <> none) then
              Atomic.incr cnf_let_chain_counts.(1)));
      (* [wrapped] holds the levels read so far, innermost first, which is
         the order their bindings are wrapped around the result in *)
      let rec go senv wrapped = function
        | (t, _, _, _, _, true) :: _ ->
            k (ops.let_levels wrapped (ops.pure t))
        | (_, var, sort, def, info, false) :: levels ->
            go
              (Map.Poly.set senv ~key:var ~data:sort)
              ((var, sort, def, info) :: wrapped)
              levels
        | [] ->
            aux ops exi_senv unknowns senv body (fun res ->
                k (ops.let_levels wrapped res))
      in
      let res = go senv [] levels in
      if Lazy.force check_cnf_let_chain then
        Stdlib.Printf.eprintf
          "[cnf-let-chain] levels=%d disagreeing=%d occurrence-tests=%d \
           disagreeing=%d one-pass-wraps=%d disagreeing=%d\n\
           %!"
          (Atomic.get cnf_let_chain_counts.(0))
          (Atomic.get cnf_let_chain_counts.(1))
          (Atomic.get cnf_let_chain_counts.(2))
          (Atomic.get cnf_let_chain_counts.(3))
          (Atomic.get cnf_let_chain_counts.(4))
          (Atomic.get cnf_let_chain_counts.(5));
      res

  let concrete_cnf_ops ~guarded =
    {
      top = Set.Poly.empty;
      bot = Set.Poly.singleton (Set.Poly.empty, Set.Poly.empty, Set.Poly.empty);
      pure =
        (fun t ->
          Set.Poly.singleton
            (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton t));
      pos =
        (fun t ->
          Set.Poly.singleton
            (Set.Poly.singleton t, Set.Poly.empty, Set.Poly.empty));
      neg =
        (fun t ->
          Set.Poly.singleton
            (Set.Poly.empty, Set.Poly.singleton t, Set.Poly.empty));
      conj =
        (fun res1 res2 ->
          let phis, cls =
            Set.union res1 res2
            |> Set.partition_tf ~f:(fun (ps, ns, _) ->
                Set.is_empty ps && Set.is_empty ns)
            |> Tuple2.map_both
                 ~f1:(Set.Poly.map ~f:(trd3 >> Set.to_list >> or_of))
                 ~f2:Fn.id
          in
          if Set.is_empty phis then cls
          else
            let pure = and_of @@ Set.to_list phis in
            let cls =
              if guarded && not (Set.is_empty cls) then
                let guard = nnf_of @@ neg_of pure in
                Set.Poly.map cls ~f:(fun (ps, ns, phis') ->
                    (ps, ns, Set.add phis' guard))
              else cls
            in
            Set.add cls
              (Set.Poly.empty, Set.Poly.empty, Set.Poly.singleton pure));
      disj =
        (fun res1 res2 ->
          Set.cartesian_map res1 res2
            ~f:(fun (ps1, ns1, phis1) (ps2, ns2, phis2) ->
              (Set.union ps1 ps2, Set.union ns1 ns2, Set.union phis1 phis2)));
      let_ = wrap_let_level;
      let_levels = wrap_let_levels;
    }

  let concrete_cnf_ops_plain = concrete_cnf_ops ~guarded:false
  let concrete_cnf_ops_guarded = concrete_cnf_ops ~guarded:true

  let cnf_with ~guarded exi_senv uni_senv t =
    Set.Poly.map ~f:(fun (pos, neg, phis) ->
        (pos, neg, or_of @@ Set.to_list phis))
    @@ aux
         (if guarded then concrete_cnf_ops_guarded else concrete_cnf_ops_plain)
         exi_senv (Map.key_set exi_senv) uni_senv t Fn.id

  (* the unknown an atom [is_pvar_app] accepted applies *)
  let rec pvar_head_of = function
    | Var (x, _) -> x
    | App (t, _, _) -> pvar_head_of t
    | _ -> assert false

  (* [cnf_pvar_names_of exi_senv uni_senv t] is the image of
     [cnf_of exi_senv uni_senv t] under the map taking a clause
     [(ps, ns, phi)] to the pair of the names of the unknowns its atoms apply,
     [(names ps, names ns)], each name set in canonical shape.
     Contract: exactly that set, raising where [cnf_of] raises; computed
     without building any clause.  Why exact: the same walker takes every
     decision of [cnf_of] on the same terms ([aux]), and the map commutes
     with each of [cnf_of]'s operations -- a true disjunct gives the empty
     set in both, a false one the one empty clause; a conjunction is a union
     (where [cnf_of] merges its atom-free clauses into one, the image of each
     is the pair of empty sets); a disjunction is the pairwise union of the
     two sides' clauses, and the names of a union of atom sets are the union
     of their names; a [let] rewrites an atom's arguments but not the unknown
     it applies.  Why: the image is small (it has at most one element per
     pair of name sets) where the clausal form can multiply into tens of
     thousands of clauses, and some questions about a problem -- which
     unknowns share a clause, and in which positions -- are answered by the
     image alone. *)
  (* The walk itself, with each unknown named by an int: a name set is the
     strictly increasing list of its unknowns' ints, so equal name sets are
     equal lists and the set of pairs holds one member per distinct pair, as
     a set of pairs of canonical name sets would, while comparing and uniting
     them touches ints rather than names in trees of sets.  On a dual
     termination problem with 12,617 distinct pairs, building and comparing
     the pairs as sets of names was most of the walk's time. *)
  let cnf_pvar_name_ids_of id_of exi_senv uni_senv t =
    (* the union of two strictly increasing lists, strictly increasing *)
    let rec merge l1 l2 =
      match (l1, l2) with
      | [], l | l, [] -> l
      | x1 :: r1, x2 :: r2 ->
          if x1 < x2 then x1 :: merge r1 l2
          else if x2 < x1 then x2 :: merge l1 r2
          else x1 :: merge r1 r2
    in
    let empty : int list * int list = ([], []) in
    let ops =
      {
        top = Set.Poly.empty;
        bot = Set.Poly.singleton empty;
        pure = (fun _ -> Set.Poly.singleton empty);
        pos = (fun t -> Set.Poly.singleton ([ id_of (pvar_head_of t) ], []));
        neg = (fun t -> Set.Poly.singleton ([], [ id_of (pvar_head_of t) ]));
        conj = Set.union;
        disj =
          (fun res1 res2 ->
            Set.cartesian_map res1 res2 ~f:(fun (ps1, ns1) (ps2, ns2) ->
                (merge ps1 ps2, merge ns1 ns2)));
        let_ = (fun _ _ _ _ res -> res);
        let_levels = (fun _ res -> res);
      }
    in
    aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id

  (* The counting instance of the walker: [top] none, [bot], [pure], [pos]
     and [neg] one clause, [conj] the sum, [disj] the product, [let_] and
     [let_levels] the identity, each saturating at [2^40].  By induction on
     the walk it is the number of clauses [cnf_of] builds before equal ones
     meet in its sets, so an upper bound on [Set.length (cnf_of ...)] (equal
     when no two built clauses coincide).  A diagnostic: nothing decides on
     it. *)
  let cnf_clause_bound exi_senv uni_senv t =
    let cap = 1 lsl 40 in
    let ops =
      {
        top = 0;
        bot = 1;
        pure = (fun _ -> 1);
        pos = (fun _ -> 1);
        neg = (fun _ -> 1);
        conj = (fun a b -> Int.min cap (a + b));
        disj =
          (fun a b ->
            if a = 0 || b = 0 then 0 else if a > cap / b then cap else a * b);
        let_ = (fun _ _ _ _ res -> res);
        let_levels = (fun _ res -> res);
      }
    in
    aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id

  (* The instance of the walker that decides whether the clausal form has a
     clause with two or more distinct positive atoms, a disjunctive head.  A
     clause set is abstracted by [(none, one, many, exact)]: [none], some
     clause has no positive atom; [one], the atoms that are the only positive
     atom of some clause; [many], some clause has two or more; [exact] false
     once a [let] level has rewritten atoms, after which the answer is not
     claimed.  Exact on the rest, by induction on the walk, since each
     operation commutes with the abstraction: a conjunction is a union of
     clause sets (merging atom-free clauses keeps one atom-free clause); a
     disjunction is the pairwise union of the two sides' clauses, empty when
     either side has none, and a pair's union of positive atoms is empty iff
     both are, is the one atom [p] iff each side contributes nothing or just
     [p], and has two or more iff a side already has two or more or the two
     sides contribute distinct atoms; atoms are compared by the structural
     equality the concrete sets use.
     Why: a constraint format with at most one head atom per clause refuses
     such a problem, and the distributive clausal form a refusal would read
     the answer from can be exponential in the formula -- the dual of a game
     whose state has [k] guarded successors is a disjunction of [k]
     conjunctions with an unknown in each, at least [2^k] clauses -- while
     this walk is linear. *)
  (* [~keep] restricts the question to the positive atoms it accepts: an atom
     it refuses is read as [neg] reads one, a clause member that is not a
     counted positive atom, which is what the clause's counted head is
     without it, so the argument above holds of the restricted heads. *)
  let cnf_has_disjunctive_head ?(keep = fun _ -> true) exi_senv uni_senv t =
    let nonempty (none, one, many, _) = none || many || not (Set.is_empty one) in
    let ops =
      {
        top = (false, Set.Poly.empty, false, true);
        bot = (true, Set.Poly.empty, false, true);
        pure = (fun _ -> (true, Set.Poly.empty, false, true));
        pos =
          (fun t ->
            if keep t then (false, Set.Poly.singleton t, false, true)
            else (true, Set.Poly.empty, false, true));
        neg = (fun _ -> (true, Set.Poly.empty, false, true));
        conj =
          (fun (n1, o1, m1, e1) (n2, o2, m2, e2) ->
            (n1 || n2, Set.union o1 o2, m1 || m2, e1 && e2));
        disj =
          (fun ((n1, o1, m1, e1) as r1) ((n2, o2, m2, e2) as r2) ->
            let exact = e1 && e2 in
            if not (nonempty r1 && nonempty r2) then
              (false, Set.Poly.empty, false, exact)
            else
              let one =
                Set.union
                  (Set.union
                     (if n1 then o2 else Set.Poly.empty)
                     (if n2 then o1 else Set.Poly.empty))
                  (Set.inter o1 o2)
              in
              let distinct_pair =
                (not (Set.is_empty o1))
                && (not (Set.is_empty o2))
                && Set.length (Set.union o1 o2) >= 2
              in
              (n1 && n2, one, m1 || m2 || distinct_pair, exact));
        let_ = (fun _ _ _ _ (n, o, m, _) -> (n, o, m, false));
        let_levels =
          (fun levels ((n, o, m, _) as res) ->
            if List.is_empty levels then res else (n, o, m, false));
      }
    in
    let _, _, many, exact =
      aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id
    in
    if exact then Some many else None

  (* The instance of the walker that collects the free variables of the
     clauses' pure parts, where a clause's pure part is the [or_of] of its
     recorded pure disjuncts, as [cnf_with] makes it.  A clause set is
     abstracted by [(af, at)]: [af] is [None] when it has no atom-free clause
     and otherwise [Some (z, fvs)], [z] whether one of its atom-free clauses
     has the pure part [false] (no disjunct but [false]) and [fvs] the union
     of [Term.fvs_of] over their pure parts; [at] is [None] when it has no
     clause with an atom and otherwise [Some] the same union over those.
     Exact on a walk with no [let] level, by induction.  No recorded disjunct
     is ever [true] ([True] is read as [top] before [pure]) and the only
     [false] ones are merged pure parts, so [Term.fvs_of] of a clause's pure
     part is the union of its disjuncts' free variables, a [false] disjunct
     having none.  [top] is the empty set; [bot] one atom-free clause with no
     disjunct, whose pure part is [false]; [pure t] one atom-free clause with
     the disjunct [t]; [pos]/[neg] one clause with an atom and no disjunct.
     A conjunction is a union in which [cnf_of] merges all the atom-free
     clauses into one whose disjunct is the [and_of] of their pure parts:
     [false], with no free variables, when one of them is [false] (and_of
     stops at a [false] operand), the conjunction of them otherwise.  A
     disjunction pairs every clause of one side with every clause of the
     other and unions their disjuncts: a pair is atom-free iff both are, its
     pure part is [false] iff both are, and its free variables are the union
     of the two; so the union over the pairs with an atom is, per side with
     an atom, that side's union over clauses with an atom joined with the
     other side's union over all its clauses (when the other side has one).
     The [false] case matters: a [false] conjunct swallows the free
     variables of the pure parts merged with it, and reading them anyway
     would put an unknown in a pure part where the clausal form has none.
     A [let] level rewrites the pure parts it wraps, so the answer is then
     [None].  Why: the question [PCSP.Problem.complement_to_horn] asks of a
     clausal form (which unknowns occur in a pure part) is answered without
     the clausal form, which can be exponential in the formula. *)
  let cnf_pure_fvs_of exi_senv uni_senv t =
    let saw_let = ref false in
    let union_opt o1 o2 =
      match (o1, o2) with
      | None, o | o, None -> o
      | Some s1, Some s2 -> Some (Set.union s1 s2)
    in
    let all_fvs (af, at) =
      union_opt (Option.map af ~f:snd) at
      |> Option.value ~default:Set.Poly.empty
    in
    let nonempty (af, at) = Option.is_some af || Option.is_some at in
    let ops =
      {
        top = (None, None);
        bot = (Some (true, Set.Poly.empty), None);
        pure = (fun t -> (Some (false, Term.fvs_of t), None));
        pos = (fun _ -> (None, Some Set.Poly.empty));
        neg = (fun _ -> (None, Some Set.Poly.empty));
        conj =
          (fun (af1, at1) (af2, at2) ->
            let af =
              match (af1, af2) with
              | None, af | af, None -> af
              | Some (z1, s1), Some (z2, s2) -> Some (z1 || z2, Set.union s1 s2)
            in
            (* the merged atom-free clause *)
            let af =
              Option.map af ~f:(fun (z, s) ->
                  if z then (true, Set.Poly.empty) else (false, s))
            in
            (af, union_opt at1 at2));
        disj =
          (fun ((af1, at1) as r1) ((af2, at2) as r2) ->
            let af =
              match (af1, af2) with
              | Some (z1, s1), Some (z2, s2) ->
                  Some (z1 && z2, Set.union s1 s2)
              | _ -> None
            in
            (* the pairs of a clause with an atom on one side with any
               clause of the other *)
            let side at other =
              match at with
              | Some s when nonempty other -> Some (Set.union s (all_fvs other))
              | _ -> None
            in
            (af, union_opt (side at1 r2) (side at2 r1)));
        let_ =
          (fun _ _ _ _ res ->
            saw_let := true;
            res);
        let_levels =
          (fun levels res ->
            if not (List.is_empty levels) then saw_let := true;
            res);
      }
    in
    let res = aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id in
    if !saw_let then None else Some (all_fvs res)

  (* The instance of the walker that records, per clause, the ids of the
     unknowns its negative atoms apply (a strictly increasing list) and its
     positive atoms abstracted to [`Zero], [`One a] (the single atom [a]) or
     [`Many] (two or more distinct atoms).  Exact on a walk with no [let]
     level, by induction, as for [cnf_pvar_name_ids_of]: a disjunction's
     clause is the union of one clause of each side, its negative names the
     union of theirs, and its positive atoms are none when both sides have
     none, the one atom [a] when one side has [a] and the other none or [a]
     (atoms compared by the structural equality the concrete sets use), and
     two or more otherwise; the atom-free clauses [cnf_of] merges have
     [([], `Zero)] each.  Why: the clause shape a premise-dropping pass
     tests (a single head atom, the body's unknowns) is read without the
     clausal form. *)
  let cnf_body_names_heads_of id_of exi_senv uni_senv t =
    let rec merge l1 l2 =
      match (l1, l2) with
      | [], l | l, [] -> l
      | x1 :: r1, x2 :: r2 ->
          if x1 < x2 then x1 :: merge r1 l2
          else if x2 < x1 then x2 :: merge l1 r2
          else x1 :: merge r1 r2
    in
    let join h1 h2 =
      match (h1, h2) with
      | `Zero, h | h, `Zero -> h
      | `One a1, `One a2 when Stdlib.compare a1 a2 = 0 -> `One a1
      | _ -> `Many
    in
    let saw_let = ref false in
    let ops =
      {
        top = Set.Poly.empty;
        bot = Set.Poly.singleton ([], `Zero);
        pure = (fun _ -> Set.Poly.singleton ([], `Zero));
        pos = (fun t -> Set.Poly.singleton ([], `One t));
        neg = (fun t -> Set.Poly.singleton ([ id_of (pvar_head_of t) ], `Zero));
        conj = Set.union;
        disj =
          (fun res1 res2 ->
            Set.cartesian_map res1 res2 ~f:(fun (ns1, h1) (ns2, h2) ->
                (merge ns1 ns2, join h1 h2)));
        let_ =
          (fun _ _ _ _ res ->
            saw_let := true;
            res);
        let_levels =
          (fun levels res ->
            if not (List.is_empty levels) then saw_let := true;
            res);
      }
    in
    let res = aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id in
    if !saw_let then None else Some res

  (* [cnf_member_pairs_of ~classify exi_senv uni_senv t]: the set of pairs
     [(l1, l2)], ordered by [Stdlib.compare] ([l1 <= l2]), such that some
     clause of [cnf_of exi_senv uni_senv t] has two distinct atom members
     (a positive atom and a negative atom are distinct members even when
     they are the same term) [x] and [y] with [classify] giving [Some l1] and
     [Some l2]; a member [classify] gives [None] is left out.  [classify
     ~pos a] is called with [pos] true for a positive atom [a] and false for a
     negative one.  [None] when the walk meets a [let] level (which rewrites
     atoms).  Computed without building any clause.

     Exact on a walk with no [let] level, by induction on the walk.  A
     clause set is abstracted by [(ne, occ, pairs)]: [ne], it has a clause;
     [occ], for each label [l], [`One m] when the classified members of label
     [l] occurring in its clauses are the single member [m] and [`Many] when
     there are two or more distinct ones; [pairs], the answer above.  [top]
     has no clause; [bot] and [pure] one clause with no member; [pos] and
     [neg] one clause with one member.  A conjunction is a union of clause
     sets (merging atom-free clauses changes no member), so each component
     is the union.  A disjunction is the set of unions [c1 U c2] of a clause
     of each side: empty when either side has none; otherwise every member
     of either side occurs, a pair inside [c1] (or [c2]) stays a pair of
     [c1 U c2], and a member [x] of [c1] with a member [y] of [c2] is a pair
     exactly when [x <> y] as members (the concrete union merges equal
     ones), which for one label holds for some choice of clauses unless both
     sides' members of that label are one and the same member; members are
     compared by the structural equality the concrete atom sets use.
     Why: [PCSP.Problem.complement_to_horn] reads only these pairs of a
     clausal form (which literals share a clause) to set up its 2-CNF, and
     the clausal form can be exponential in the formula (a disjunction of [k]
     conjunctions with an unknown in each has [2^k] clauses) while the pairs
     are at most quadratic in the labels. *)
  let cnf_member_pairs_of ~classify exi_senv uni_senv t =
    let saw_let = ref false in
    let empty = (false, Map.Poly.empty, Set.Poly.empty) in
    let one ~pos t =
      match classify ~pos t with
      | None -> (true, Map.Poly.empty, Set.Poly.empty)
      | Some l ->
          (true, Map.Poly.singleton l (`One (pos, t)), Set.Poly.empty)
    in
    let distinct o1 o2 =
      match (o1, o2) with
      | `Many, _ | _, `Many -> true
      | `One m1, `One m2 -> Stdlib.compare m1 m2 <> 0
    in
    let merge_occ occ1 occ2 =
      Map.Poly.merge occ1 occ2 ~f:(fun ~key:_ -> function
        | `Left o | `Right o -> Some o
        | `Both (o1, o2) -> Some (if distinct o1 o2 then `Many else o1))
    in
    let ordered l1 l2 = if Stdlib.compare l1 l2 <= 0 then (l1, l2) else (l2, l1) in
    let ops =
      {
        top = empty;
        bot = (true, Map.Poly.empty, Set.Poly.empty);
        pure = (fun _ -> (true, Map.Poly.empty, Set.Poly.empty));
        pos = one ~pos:true;
        neg = one ~pos:false;
        conj =
          (fun (n1, occ1, pairs1) (n2, occ2, pairs2) ->
            (n1 || n2, merge_occ occ1 occ2, Set.union pairs1 pairs2));
        disj =
          (fun (n1, occ1, pairs1) (n2, occ2, pairs2) ->
            if not (n1 && n2) then empty
            else
              let cross =
                Map.Poly.fold occ1 ~init:Set.Poly.empty
                  ~f:(fun ~key:l1 ~data:o1 acc ->
                    Map.Poly.fold occ2 ~init:acc ~f:(fun ~key:l2 ~data:o2 acc ->
                        if Stdlib.compare l1 l2 <> 0 || distinct o1 o2 then
                          Set.add acc (ordered l1 l2)
                        else acc))
              in
              ( true,
                merge_occ occ1 occ2,
                Set.union (Set.union pairs1 pairs2) cross ));
        let_ =
          (fun _ _ _ _ res ->
            saw_let := true;
            res);
        let_levels =
          (fun levels res ->
            if not (List.is_empty levels) then saw_let := true;
            res);
      }
    in
    let _, _, pairs = aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id in
    if !saw_let then None else Some pairs

  let cnf_pvar_names_of exi_senv uni_senv t =
    let ids = Hashtbl.Poly.create () in
    let names = ref [||] and n = ref 0 in
    let id_of x =
      match Hashtbl.Poly.find ids x with
      | Some i -> i
      | None ->
          let i = !n in
          incr n;
          if i = Array.length !names then (
            let a = Array.create ~len:(Int.max 16 (2 * i)) x in
            Array.blit ~src:!names ~src_pos:0 ~dst:a ~dst_pos:0 ~len:i;
            names := a);
          !names.(i) <- x;
          Hashtbl.Poly.set ids ~key:x ~data:i;
          i
    in
    let to_names l =
      Set.canon (Set.Poly.of_list (List.map l ~f:(fun i -> !names.(i))))
    in
    Set.Poly.map (cnf_pvar_name_ids_of id_of exi_senv uni_senv t)
      ~f:(fun (ps, ns) -> (to_names ps, to_names ns))

  (* The facts algebra ([cnf_name_facts], defined with its fields at the
     type).  Contract of each operation: it returns the facts of the set of
     clauses it names (see the signature), given its operands' facts.  The
     two compound ones, for nonempty [S1] and [S2] (an empty operand gives
     the operand's facts for a union and the empty facts for a product,
     since the product is then empty):
     - union: every existential field is the union of the operands'; a
       clause of the union is a clause of one side, so [always_pos] is the
       intersection, and [co_pos p] the intersection of the sides' [co_pos p]
       where [p] is in both [pos], else the one side's.
     - product, clause [c = c1 + c2] ([P(c) = P(c1) + P(c2)], likewise [N]),
       where [c1] and [c2] range independently over [S1] and [S2], so an
       existential over [c] splits into one over [c1] and one over [c2]:
       [pos], [neg] and [always_pos] are unions; [co_pos p] is
       [(co_pos1 p + always_pos2) inter (always_pos1 + co_pos2 p)], a side
       left out where [p] is not in its [pos], by the distributive law
       [inter_(i,j) (A_i + B_j) = inter_i A_i + inter_j B_j];
       [r] is not in [P(c)] iff it is in neither [P(c1)] nor [P(c2)], and
       some [c2] has [r] outside [P(c2)] iff [r] is not in [always_pos2]
       ([np2 r]); so [neg_only] is [{r in neg_only1 | np2 r}] and the
       symmetric; [g] in [N(c)] is accompanied iff [c1] or [c2] has an atom
       besides [g]'s negative one, so [accompanied] is the sides' plus the
       [g] in [neg1] with [S2] holding a clause with an atom other than
       [not g] ([pos2] nonempty or [neg2] holding a name other than [g]), and
       the symmetric; [pos_with a] is the sides' plus [all2 - {a}] for [a] in
       [pos1] ([all] is [pos + neg]) and the symmetric; [neg_only_with_pos r]
       holds [p] iff [r]'s negative occurrence and [p]'s positive one come
       from the same side or from different sides: from side 1 both,
       [neg_only_with_pos1 r] with [np2 r]; [r] from side 1 and [p] from
       side 2, [r] in [neg_only1] and some [c2] with [p] in [P(c2)] and [r]
       not, that is [p] in [pos2] and [r] not in [co_pos2 p]; and the
       symmetric two. *)
  let cnf_name_facts_empty : cnf_name_facts =
    {
      nonempty = false;
      pos = Int.Set.empty;
      neg = Int.Set.empty;
      always_pos = Int.Set.empty;
      co_pos = Int.Map.empty;
      neg_only = Int.Set.empty;
      accompanied = Int.Set.empty;
      pos_with = Int.Map.empty;
      neg_only_with_pos = Int.Map.empty;
    }

  let cnf_name_facts_unit : cnf_name_facts =
    { cnf_name_facts_empty with nonempty = true }

  let cnf_name_facts_pos a : cnf_name_facts =
    {
      cnf_name_facts_unit with
      pos = Int.Set.singleton a;
      always_pos = Int.Set.singleton a;
      co_pos = Int.Map.singleton a (Int.Set.singleton a);
    }

  let cnf_name_facts_neg g : cnf_name_facts =
    {
      cnf_name_facts_unit with
      neg = Int.Set.singleton g;
      neg_only = Int.Set.singleton g;
    }

  (* the union of two maps to sets, keyed by the union of their keys *)
  let union_rel m1 m2 =
    Map.merge m1 m2 ~f:(fun ~key:_ -> function
      | `Both (s1, s2) -> Some (Set.union s1 s2)
      | `Left s | `Right s -> Some s)

  (* a map's binding for [k], dropped when the set is empty *)
  let add_rel m k s =
    if Set.is_empty s then m
    else Map.update m k ~f:(function None -> s | Some s0 -> Set.union s0 s)

  let cnf_name_facts_union (f1 : cnf_name_facts) (f2 : cnf_name_facts) =
    if not f1.nonempty then f2
    else if not f2.nonempty then f1
    else
      {
        nonempty = true;
        pos = Set.union f1.pos f2.pos;
        neg = Set.union f1.neg f2.neg;
        always_pos = Set.inter f1.always_pos f2.always_pos;
        co_pos =
          Map.merge f1.co_pos f2.co_pos ~f:(fun ~key:_ -> function
            | `Both (s1, s2) -> Some (Set.inter s1 s2)
            | `Left s | `Right s -> Some s);
        neg_only = Set.union f1.neg_only f2.neg_only;
        accompanied = Set.union f1.accompanied f2.accompanied;
        pos_with = union_rel f1.pos_with f2.pos_with;
        neg_only_with_pos = union_rel f1.neg_only_with_pos f2.neg_only_with_pos;
      }

  let cnf_name_facts_product (f1 : cnf_name_facts) (f2 : cnf_name_facts) =
    if not (f1.nonempty && f2.nonempty) then cnf_name_facts_empty
    else
      let np (f : cnf_name_facts) r = not (Set.mem f.always_pos r) in
      let all (f : cnf_name_facts) = Set.union f.pos f.neg in
      let has_other (f : cnf_name_facts) g =
        (not (Set.is_empty f.pos))
        || Set.exists f.neg ~f:(fun x -> not (Int.equal x g))
      in
      (* [p] in [pos] of [f] with some clause holding [p] positively and [r]
         not positively *)
      let pos_without (f : cnf_name_facts) r =
        Map.fold f.co_pos ~init:Int.Set.empty ~f:(fun ~key:p ~data:cp acc ->
            if Set.mem cp r then acc else Set.add acc p)
      in
      let co_pos =
        Set.fold (Set.union f1.pos f2.pos) ~init:Int.Map.empty ~f:(fun acc p ->
            let side1 =
              Option.map (Map.find f1.co_pos p) ~f:(fun cp ->
                  Set.union cp f2.always_pos)
            and side2 =
              Option.map (Map.find f2.co_pos p) ~f:(fun cp ->
                  Set.union f1.always_pos cp)
            in
            match (side1, side2) with
            | Some s1, Some s2 -> Map.set acc ~key:p ~data:(Set.inter s1 s2)
            | Some s, None | None, Some s -> Map.set acc ~key:p ~data:s
            | None, None -> acc)
      in
      let neg_only =
        Set.union
          (Set.filter f1.neg_only ~f:(np f2))
          (Set.filter f2.neg_only ~f:(np f1))
      in
      let accompanied =
        Set.union_list
          (module Int)
          [
            f1.accompanied;
            f2.accompanied;
            Set.filter f1.neg ~f:(has_other f2);
            Set.filter f2.neg ~f:(has_other f1);
          ]
      in
      let pos_with =
        let all1 = all f1 and all2 = all f2 in
        let cross =
          Set.fold f1.pos ~init:Int.Map.empty ~f:(fun acc a ->
              add_rel acc a (Set.remove all2 a))
        in
        let cross =
          Set.fold f2.pos ~init:cross ~f:(fun acc a ->
              add_rel acc a (Set.remove all1 a))
        in
        union_rel (union_rel f1.pos_with f2.pos_with) cross
      in
      let neg_only_with_pos =
        let find m r = Option.value (Map.find m r) ~default:Int.Set.empty in
        Set.fold
          (Set.union f1.neg_only f2.neg_only)
          ~init:Int.Map.empty
          ~f:(fun acc r ->
            let same1 =
              if np f2 r then find f1.neg_only_with_pos r else Int.Set.empty
            and same2 =
              if np f1 r then find f2.neg_only_with_pos r else Int.Set.empty
            and cross12 =
              if Set.mem f1.neg_only r then pos_without f2 r
              else Int.Set.empty
            and cross21 =
              if Set.mem f2.neg_only r then pos_without f1 r
              else Int.Set.empty
            in
            add_rel acc r
              (Set.union_list (module Int) [ same1; same2; cross12; cross21 ]))
      in
      {
        nonempty = true;
        pos = Set.union f1.pos f2.pos;
        neg = Set.union f1.neg f2.neg;
        always_pos = Set.union f1.always_pos f2.always_pos;
        co_pos;
        neg_only;
        accompanied;
        pos_with;
        neg_only_with_pos;
      }

  let cnf_name_facts_of_pairs pairs : cnf_name_facts =
    match pairs with
    | [] -> cnf_name_facts_empty
    | _ ->
        let pairs =
          List.map pairs ~f:(fun (ps, ns) ->
              (Int.Set.of_list ps, Int.Set.of_list ns))
        in
        let union_all f = Set.union_list (module Int) (List.map pairs ~f) in
        let inter_all = function
          | [] -> Int.Set.empty
          | s :: ss -> List.fold ss ~init:s ~f:Set.inter
        in
        let names = union_all (fun (ps, ns) -> Set.union ps ns) in
        let rel f =
          Set.fold names ~init:Int.Map.empty ~f:(fun acc k ->
              add_rel acc k
                (union_all (fun (ps, ns) -> f k ps ns)))
        in
        {
          nonempty = true;
          pos = union_all fst;
          neg = union_all snd;
          always_pos = inter_all (List.map pairs ~f:fst);
          co_pos =
            Set.fold (union_all fst) ~init:Int.Map.empty ~f:(fun acc p ->
                Map.set acc ~key:p
                  ~data:
                    (inter_all
                       (List.filter_map pairs ~f:(fun (ps, _) ->
                            if Set.mem ps p then Some ps else None))));
          neg_only = union_all (fun (ps, ns) -> Set.diff ns ps);
          accompanied =
            union_all (fun (ps, ns) ->
                if Set.is_empty ps && Set.length ns = 1 then Int.Set.empty
                else ns);
          pos_with =
            rel (fun a ps ns ->
                if Set.mem ps a then Set.remove (Set.union ps ns) a
                else Int.Set.empty);
          neg_only_with_pos =
            rel (fun r ps ns ->
                if Set.mem ns r && not (Set.mem ps r) then ps
                else Int.Set.empty);
        }

  (* The walk of [cnf_pvar_name_ids_of] over the facts algebra: the same
     walker ([aux]), so the same decisions on the same terms, and each
     operation the facts of the operation [cnf_pvar_name_ids_of]'s algebra
     performs ([top] the empty set, [bot] and [pure] the one clause without
     atoms, [conj] a union, [disj] a product, [let_] and [let_levels] the identity), so the
     result is the facts of that set by induction on the walk. *)
  let cnf_pvar_name_facts_of id_of exi_senv uni_senv t =
    let ops =
      {
        top = cnf_name_facts_empty;
        bot = cnf_name_facts_unit;
        pure = (fun _ -> cnf_name_facts_unit);
        pos = (fun t -> cnf_name_facts_pos (id_of (pvar_head_of t)));
        neg = (fun t -> cnf_name_facts_neg (id_of (pvar_head_of t)));
        conj = cnf_name_facts_union;
        disj = cnf_name_facts_product;
        let_ = (fun _ _ _ _ res -> res);
        let_levels = (fun _ res -> res);
      }
    in
    aux ops exi_senv (Map.key_set exi_senv) uni_senv t Fn.id

  (* assume that [term] is in NNF *)
  let cnf_of exi_senv uni_senv t = cnf_with ~guarded:false exi_senv uni_senv t

  (* [cnf_of] with every clause that comes from a conjunct mentioning an
     unknown guarded by the negation of the conjunction's predicate-free part.
     Assumes [t] is in NNF.

     Contract: the result is a clause set equivalent to [t] (as is
     [cnf_of]'s).  At a conjunction [P /\ Y] with [P] predicate-free,
     [P /\ Y] is equivalent to [P /\ (not P \/ Y)]: where [P] holds the
     second conjunct is [Y], and where it fails both sides are false.  So a
     clause [C] of [Y] may be replaced by [not P \/ C]; under a disjunction
     [U \/ (P /\ Y)] the clauses become [U \/ P] and [U \/ not P \/ C].

     Why: a Horn engine's derivation uses one clause per step.  From the
     unguarded form [U(s) \/ (G(s) /\ not U(s'))], whose clauses are
     [U(s) \/ G(s)] and [U(s) \/ not U(s')], a derivation may step from [s]
     to [s'] where [G(s)] is false, i.e. continue a play past its end.  A
     reader that takes every derivation step as a move of the game (and asks
     a ranking to decrease along it) then asks for steps the game does not
     contain.  With the guard on the step clause, every step a derivation
     takes is one the formula allows at that state. *)
  let cnf_of_guarded exi_senv uni_senv t =
    cnf_with ~guarded:true exi_senv uni_senv t

  (* Each subterm [t] is summarised by what the clauses [aux] gives it hold:
     whether a clause with an unknown (a non-pure clause) exists, the [union]
     of [f] over the non-pure clauses' pure parts, and the pure-only clause
     (empty unknown parts), of which there is at most one: a leaf gives at
     most one, a conjunction merges its operands' into one, and a
     disjunction's are the products of its operands' (at most one times at
     most one).  That one clause is kept as the very set of pure parts [aux]
     builds, so the merged pure part at a conjunction is the same term.

     A clause of a disjunction is the union of one clause of each operand, and
     a non-pure clause of a conjunction is a clause of one operand unchanged.
     So a clause holding a negated atom [a] is [a]'s leaf clause joined, at
     each disjunction on the path from the root to [a], with any clause of the
     other operand; it exists iff each of those operands has a clause, and the
     [union] of [f] over such clauses' pure parts is the [union] over those
     operands of [f] over all their clauses' pure parts ([f] being
     disjunctive, and the pure part of a clause the disjunction of its
     parts).  No part [aux] builds is the literal [true] ([true] gives no
     clause; [and_of] of parts none of which is [true] is not [true]), so
     [or_of] drops no part and [f] of a clause's pure part is the [union] of
     [f] over its parts. *)
  let neg_atom_pure_contexts exi_senv uni_senv t ~empty ~union ~f =
    let unknowns = Map.key_set exi_senv in
    let f_parts phis =
      Set.fold phis ~init:empty ~f:(fun acc phi -> union acc (f phi))
    in
    (* the summary of all clauses: whether one exists, and the [union] *)
    let all (ne_np, y_np, po) =
      match po with
      | None -> (ne_np, y_np)
      | Some phis -> (true, union y_np (f_parts phis))
    in
    let exception Has_let in
    (* [aux]'s merge of the pure-only clauses at a conjunction, on the
       operands' pure-only clauses *)
    let merge po1 po2 =
      let pures =
        Set.Poly.of_list
        @@ List.filter_map [ po1; po2 ]
             ~f:(Option.map ~f:(fun phis ->
                 (Set.Poly.empty, Set.Poly.empty, phis)))
      in
      if Set.is_empty pures then None
      else
        let phis = Set.Poly.map pures ~f:(trd3 >> Set.to_list >> or_of) in
        Some (Set.Poly.singleton (and_of @@ Set.to_list phis))
    in
    (* the summary of [t] and its negated atoms, each with whether its
       clauses exist within [t] and the [union] over the clauses of the
       disjunctions' other operands within [t]; the cases are [aux]'s, in
       its order *)
    let rec go t =
      match t with
      | Con (True, _) | App (Con (Not, _), Con (False, _), _) ->
          ((false, empty, None), [])
      | Con (False, _) | App (Con (Not, _), Con (True, _), _) ->
          ((false, empty, Some Set.Poly.empty), [])
      | t when mentions_none_of_closed unknowns t ->
          ((false, empty, Some (Set.Poly.singleton t)), [])
      | App (Con (Not, _), t', _) ->
          if is_pvar_app exi_senv uni_senv t' then
            ((true, empty, None), [ (t', true, empty) ])
          else ((false, empty, Some (Set.Poly.singleton (neg_of t'))), [])
      | App (App (Con (And, _), t1, _), t2, _) ->
          let (n1, y1, p1), a1 = go t1 in
          let (n2, y2, p2), a2 = go t2 in
          ((n1 || n2, union y1 y2, merge p1 p2), a1 @ a2)
      | App (App (Con (Or, _), t1, _), t2, _) ->
          let ((n1, y1, p1) as s1), a1 = go t1 in
          let ((n2, y2, p2) as s2), a2 = go t2 in
          let ne1, all1 = all s1 in
          let ne2, all2 = all s2 in
          let ne_np = (n1 && ne2) || (Option.is_some p1 && n2) in
          let y_np =
            union
              (if n1 && ne2 then union y1 all2 else empty)
              (match p1 with
              | Some phis when n2 -> union (f_parts phis) y2
              | _ -> empty)
          in
          let po =
            match (p1, p2) with
            | Some phis1, Some phis2 -> Some (Set.union phis1 phis2)
            | _ -> None
          in
          let lift ne y =
            List.map ~f:(fun (a, ne', y') -> (a, ne' && ne, union y' y))
          in
          ((ne_np, y_np, po), lift ne2 all2 a1 @ lift ne1 all1 a2)
      | Let _ -> raise Has_let
      | t -> (
          if is_pvar_app exi_senv uni_senv t then ((true, empty, None), [])
          else if mentions_none_of_closed unknowns t then
            ((false, empty, Some (Set.Poly.singleton t)), [])
          else
            let fenv = LogicOld.get_fenv () in
            match let_apps t with
            | TyApp (Con (Eq, _), SBool, _), [ t1; t2 ]
              when (not (is_fvar_app fenv t1)) && not (is_fvar_app fenv t2) ->
                go
                  (mk_apps (mk_and ())
                     [
                       mk_apps (mk_or ()) [ nnf_of @@ neg_of t1; nnf_of t2 ];
                       mk_apps (mk_or ()) [ nnf_of t1; nnf_of @@ neg_of t2 ];
                     ])
            | TyApp (Con (Neq, _), SBool, _), [ t1; t2 ]
              when (not (is_fvar_app fenv t1)) && not (is_fvar_app fenv t2) ->
                go
                  (mk_apps (mk_and ())
                     [
                       mk_apps (mk_or ()) [ nnf_of t1; nnf_of t2 ];
                       mk_apps (mk_or ())
                         [ nnf_of @@ neg_of t1; nnf_of @@ neg_of t2 ];
                     ])
            | _ -> ((false, empty, Some (Set.Poly.singleton t)), []))
    in
    match go t with
    | exception Has_let -> None
    | _, atoms ->
        Some
          (List.filter_map atoms ~f:(fun (a, ne, y) ->
               if ne then Some (a, y) else None))

  let rec elim_imp = function
    | App (App (Con (Imply, _), t1, _), t2, _) ->
        (* t1 => t2 -> (not t1) or t2 *)
        mk_apps (mk_or ()) [ neg_of (elim_imp t1); elim_imp t2 ]
    | App (t1, t2, _) -> mk_app (elim_imp t1) (elim_imp t2)
    | Bin (b, x, s, t, _) -> mk_bind b x s (elim_imp t)
    | Let (x, s, t1, t2, _) -> mk_let x s (elim_imp t1) (elim_imp t2)
    | TyApp (t, s, _) -> mk_tyapp (elim_imp t) s
    | TyLam (x, t, _) -> mk_tylam x (elim_imp t)
    | term -> term
end

module type IntTermType = sig
  include TermType

  type sym +=
    | Int of Z.t
    | Neg
    | Abs
    | Add
    | Sub
    | Mul
    | Div of Value.modulo
    | Rem of Value.modulo
    | Power
    | Case of int

  type Sort.t += SInt
  type termlit += IntLit of Z.t

  (** Construction *)

  val zero : unit -> term
  val one : unit -> term
  val mk_int : Z.t -> term
  val mk_from_int : int -> term
  val int_consts_of : term -> Z.t Set.Poly.t
  val mk_neg : unit -> term
  val mk_abs : unit -> term
  val mk_add : unit -> term
  val mk_sub : unit -> term
  val mk_mul : unit -> term
  val mk_div : Value.modulo -> term
  val mk_rem : Value.modulo -> term
  val mk_power : unit -> term
  val mk_case : int -> Sort.t -> term
  val sum : term list -> term
  val prod : term list -> term

  (** Observation *)

  val is_int_sort : Sort.t -> bool

  (** Evalaution *)

  val neg_sym : sym -> sym
end

module IntTerm : IntTermType = struct
  include Term

  type sym +=
    | Int of Z.t
    | Neg
    | Abs
    | Add
    | Sub
    | Mul
    | Div of Value.modulo
    | Rem of Value.modulo
    | Power
    | Case of int

  type Sort.t += SInt
  type termlit += IntLit of Z.t

  (** Sorts *)

  let ii = Sort.mk_arrow SInt SInt
  let iii = Sort.mk_arrow SInt ii

  let sym_sort_map =
    Map.Poly.of_alist_exn
      [
        (Neg, ii);
        (Abs, ii);
        (Add, iii);
        (Sub, iii);
        (Mul, iii);
        (Div Euclidean, iii);
        (Div Truncated, iii);
        (Rem Euclidean, iii);
        (Rem Truncated, iii);
        (Power, iii);
      ]

  let sort_of_sym = function
    | Int _ -> SInt
    | Case n ->
        let var = Ident.mk_fresh_svar () in
        Sort.SForAll
          ( var,
            Sort.mk_fun (SInt :: List.init (n + 1) ~f:(fun _ -> Sort.SVar var))
          )
    | sym -> Map.Poly.find_exn sym_sort_map sym

  let arity_of_sym = Term.open_arity_of_sym sort_of_sym

  (** Printing *)

  let str_of_sym = function
    | Int n -> sprintf "Int %s" @@ Z.to_string n
    | Neg -> "Neg"
    | Abs -> "Abs"
    | Add -> "Add"
    | Sub -> "Sub"
    | Mul -> "Mul"
    | Div _ -> "Div"
    | Rem _ -> "Rem"
    | Power -> "Power"
    | Case _n -> "Case"
    | _ -> failwith "IntTerm.str_of_sym"

  let str_of_termlit = function IntLit n -> Z.to_string n | _ -> assert false

  let str_of_sort_theory = function
    | SInt -> "int"
    | _ -> failwith "unknown sort in IntTerm.str_of_sort_theory"

  let str_of_sort = open_str_of_sort str_of_sort_theory
  let str_of = open_str_of str_of_sort str_of_sym

  (** Construction *)

  let zero () = mk_con (Int Z.zero)
  let one () = mk_con (Int Z.one)
  let mk_int n = mk_con (Int n)
  let mk_from_int n = mk_con (Int (Z.of_int n))

  (* The integer literals a term mentions, by walking it.  A caller wanting
     the indices a lambda body could be sampled at wants exactly this; reading
     them out of the term's PRINTED form instead also collects any digit
     inside a sort or a generated name. *)
  let int_consts_of t =
    let rec inner acc (t : term) =
      match t with
      | Con (Int z, _) -> Set.add acc z
      | Con _ | Var _ -> acc
      | App (t1, t2, _) -> inner (inner acc t1) t2
      | Bin (_, _, _, t1, _) -> inner acc t1
      | Let (_, _, t1, t2, _) -> inner (inner acc t1) t2
      | TyApp (t1, _, _) -> inner acc t1
      | TyLam (_, t1, _) -> inner acc t1
    in
    inner Set.Poly.empty t
  let mk_neg () = mk_con Neg
  let mk_abs () = mk_con Abs
  let mk_add () = mk_con Add
  let mk_sub () = mk_con Sub
  let mk_mul () = mk_con Mul
  let mk_div m = mk_con (Div m)
  let mk_rem m = mk_con (Rem m)
  let mk_power () = mk_con Power
  let mk_case n = mk_tyapp (mk_con (Case n))

  let sum = function
    | [] -> zero ()
    | t :: ts ->
        List.fold ~init:t ts ~f:(fun t1 t2 -> mk_apps (mk_add ()) [ t1; t2 ])

  let prod = function
    | [] -> one ()
    | t :: ts ->
        List.fold ~init:t ts ~f:(fun t1 t2 -> mk_apps (mk_mul ()) [ t1; t2 ])

  (** Observation *)

  let is_int_sort = function SInt -> true | _ -> false

  (** Evaluation *)

  let neg_sym = function
    | Add -> Sub
    | Sub -> Add
    | fsym -> failwith @@ sprintf "[IntTerm.neg_sym] %s" (str_of_sym fsym)

  let is_termlit = function IntLit _ -> true | _ -> false
  let of_termlit = function IntLit n -> mk_int n | _ -> assert false

  let assert_sort_check_of_theory sort lit =
    match (sort, lit) with SInt, IntLit _ -> () | _ -> assert false

  let assert_sort_check = open_assert_sort_check assert_sort_check_of_theory

  let eval_sym = function
    | Int n -> IntLit n
    | Neg ->
        FunLit (function IntLit x -> IntLit (Z.neg x) | _ -> assert false)
    | Abs ->
        FunLit (function IntLit x -> IntLit (Z.abs x) | _ -> assert false)
    | Add ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function IntLit y -> IntLit Z.(x + y) | _ -> assert false)
          | _ -> assert false)
    | Sub ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function IntLit y -> IntLit Z.(x - y) | _ -> assert false)
          | _ -> assert false)
    | Mul ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function IntLit y -> IntLit Z.(x * y) | _ -> assert false)
          | _ -> assert false)
    | Div m ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> IntLit (Value.div_of m x y)
                | _ -> assert false)
          | _ -> assert false)
    | Rem m ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> IntLit (Value.rem_of m x y)
                | _ -> assert false)
          | _ -> assert false)
    | Power -> failwith "not implemented"
    | Case _ -> failwith "not implemented"
    | _ -> assert false

  let eval = open_eval eval_sym of_termlit
end

module type RealTermType = sig
  include TermType

  type sym +=
    | Real of Q.t
    | Alge of LogicOld.Term.t * int
        (** the real algebraic number [LogicOld.T_real.Alge]: the [n]-th real
            root of a univariate polynomial in [x], a constant whose polynomial
            is data of the symbol *)
    | RNeg
    | RAbs
    | RAdd
    | RSub
    | RMul
    | RDiv
    | RPower
  type Sort.t += SReal
  type termlit += RealLit of Q.t

  (** Construction *)

  val rzero : unit -> term
  val rone : unit -> term
  val mk_real : Q.t -> term
  val mk_from_float : float -> term
  val mk_rneg : unit -> term
  val mk_rabs : unit -> term
  val mk_radd : unit -> term
  val mk_rsub : unit -> term
  val mk_rmul : unit -> term
  val mk_rdiv : unit -> term
  val mk_rpower : unit -> term
  val sum : term list -> term
  val prod : term list -> term

  (** Observation *)

  val is_real_sort : Sort.t -> bool
  (** Evaluation *)

  val neg_sym : sym -> sym
end

module RealTerm : RealTermType = struct
  include Term

  type sym +=
    | Real of Q.t
    | Alge of LogicOld.Term.t * int
        (** the real algebraic number [LogicOld.T_real.Alge]: the [n]-th real
            root of a univariate polynomial in [x], a constant whose polynomial
            is data of the symbol *)
    | RNeg
    | RAbs
    | RAdd
    | RSub
    | RMul
    | RDiv
    | RPower
  type Sort.t += SReal
  type termlit += RealLit of Q.t

  (** Sorts *)

  let rr = Sort.mk_arrow SReal SReal
  let rrr = Sort.mk_arrow SReal rr

  let sym_sort_map =
    Map.Poly.of_alist_exn
      [
        (RNeg, rr);
        (RAbs, rr);
        (RAdd, rrr);
        (RSub, rrr);
        (RMul, rrr);
        (RDiv, rrr);
        (RPower, rrr);
      ]

  let sort_of_sym = function
    | Real _ | Alge _ -> SReal
    | sym -> Map.Poly.find_exn sym_sort_map sym

  let arity_of_sym = Term.open_arity_of_sym sort_of_sym

  (** Printing *)

  let str_of_sym = function
    | Real r -> sprintf "Real %s" @@ Q.to_string r
    | Alge (t, n) -> sprintf "Alge(%s, %d)" (LogicOld.Term.str_of t) n
    | RNeg -> "Neg"
    | RAbs -> "Abs"
    | RAdd -> "Add"
    | RSub -> "Sub"
    | RMul -> "Mul"
    | RDiv -> "Div"
    | RPower -> "Power"
    | _ -> failwith "RealTerm.str_of_sym"

  let str_of_termlit = function RealLit r -> Q.to_string r | _ -> assert false

  let str_of_sort_theory = function
    | SReal -> "real"
    | _ -> failwith "unknown sort in RealTerm.str_of_sort_theory"

  let str_of_sort = open_str_of_sort str_of_sort_theory
  let str_of = open_str_of str_of_sort str_of_sym

  (** Construction *)

  let rzero () = mk_con (Real Q.zero)
  let rone () = mk_con (Real Q.one)
  let mk_real r = mk_con (Real r)
  let mk_from_float r = mk_con (Real (Q.of_float r))
  let mk_rneg () = mk_con RNeg
  let mk_rabs () = mk_con RAbs
  let mk_radd () = mk_con RAdd
  let mk_rsub () = mk_con RSub
  let mk_rmul () = mk_con RMul
  let mk_rdiv () = mk_con RDiv
  let mk_rpower () = mk_con RPower

  let sum = function
    | [] -> rzero ()
    | t :: ts ->
        List.fold ~init:t ts ~f:(fun t1 t2 -> mk_apps (mk_radd ()) [ t1; t2 ])

  let prod = function
    | [] -> rone ()
    | t :: ts ->
        List.fold ~init:t ts ~f:(fun t1 t2 -> mk_apps (mk_rmul ()) [ t1; t2 ])

  (** Observation *)

  let is_real_sort = function SReal -> true | _ -> false

  (** Evaluation *)

  let is_termlit = function RealLit _ -> true | _ -> false
  let of_termlit = function RealLit r -> mk_real r | _ -> assert false

  let assert_sort_check_of_theory sort lit =
    match (sort, lit) with SReal, RealLit _ -> () | _ -> assert false

  let assert_sort_check = open_assert_sort_check assert_sort_check_of_theory

  let eval_sym = function
    | Real r -> RealLit r
    | RNeg ->
        FunLit (function RealLit x -> RealLit (Q.neg x) | _ -> assert false)
    | RAbs ->
        FunLit (function RealLit x -> RealLit (Q.abs x) | _ -> assert false)
    | RAdd ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> RealLit Q.(x + y) | _ -> assert false)
          | _ -> assert false)
    | RSub ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> RealLit Q.(x - y) | _ -> assert false)
          | _ -> assert false)
    | RMul ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> RealLit Q.(x * y) | _ -> assert false)
          | _ -> assert false)
    | RDiv ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> RealLit Q.(x / y) | _ -> assert false)
          | _ -> assert false)
    | RPower -> failwith "not implemented"
    | _ -> assert false

  let eval = open_eval eval_sym of_termlit

  let neg_sym = function
    | RAdd -> RSub
    | RSub -> RAdd
    | fsym -> failwith @@ sprintf "[RealTerm.neg_sym] %s" (str_of_sym fsym)
end

module type BVTermType = sig
  include TermType

  type size = int (* bits *) option
  type signed = bool (* signed/unsigned *) option

  type sym +=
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

  type Sort.t += SBV of size

  (** Printing *)

  val str_of_size : size -> string
  val str_of_signed : signed -> string

  (** Construction *)

  val mk_bvnum : size:size -> Z.t -> term
  val mk_bvnot : size:size -> term
  val mk_bvand : size:size -> term
  val mk_bvor : size:size -> term
  val mk_bvxor : size:size -> term
  val mk_bvnand : size:size -> term
  val mk_bvnor : size:size -> term
  val mk_bvxnor : size:size -> term
  val mk_bvneg : size:size -> term
  val mk_bvadd : size:size -> term
  val mk_bvsub : size:size -> term
  val mk_bvmul : size:size -> term
  val mk_bvdiv : size:size -> signed:signed -> term
  val mk_bvrem : size:size -> signed:signed -> term
  val mk_bvsmod : size:size -> term
  val mk_bvshl : size:size -> term
  val mk_bvlshr : size:size -> term
  val mk_bvashr : size:size -> term
  val mk_bvextract : size:size -> int -> int -> term
  val mk_bvsext : size:size -> int -> term
  val mk_bvzext : size:size -> int -> term
  val mk_bvconcat : size1:size -> size2:size -> term

  (** Observation *)

  val bits_of : size -> int
  val is_signed : signed -> bool
  val is_bv_sort : Sort.t -> bool
end

module BVTerm : BVTermType = struct
  include Term

  type size = int (* bits *) option
  type signed = bool (* signed/unsigned *) option

  type sym +=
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

  type Sort.t += SBV of size

  (** Sorts *)

  let sort_of_sym = function
    | BVNum (size, _) -> SBV size
    | BVNot size | BVNeg size -> Sort.mk_arrow (SBV size) (SBV size)
    | BVEXTRACT (size, h, l) ->
        Sort.mk_arrow (SBV size) (SBV (Some (h - l + 1)))
    | BVSEXT (size, ext) | BVZEXT (size, ext) ->
        Sort.mk_arrow (SBV size)
          (SBV (match size with Some size -> Some (size + ext) | None -> None))
    | BVCONCAT (size1, size2) ->
        Sort.mk_arrow (SBV size1)
          (Sort.mk_arrow (SBV size2)
             (SBV
                (match (size1, size2) with
                | Some size1, Some size2 -> Some (size1 + size2)
                | _ -> None)))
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
    | BVASHR size ->
        Sort.mk_arrow (SBV size) (Sort.mk_arrow (SBV size) (SBV size))
    | _ -> failwith "BVTerm.sort_of_sym"

  let arity_of_sym = Term.open_arity_of_sym sort_of_sym

  (** Printing *)

  let str_of_size = function None -> "?" | Some bits -> sprintf "%d" bits

  let str_of_signed = function
    | None -> "?"
    | Some signed -> if signed then "s" else "u"

  let str_of_sym = function
    | BVNum (_size, n) -> sprintf "Bv %s" @@ Z.to_string n
    | BVNot _size -> "BVNot"
    | BVAnd _size -> "BVAnd"
    | BVOr _size -> "BVOr"
    | BVXor _size -> "BVXor"
    | BVNand _size -> "BVNand"
    | BVNor _size -> "BVNor"
    | BVXnor _size -> "BVXnor"
    | BVNeg _size -> "BVNeg"
    | BVAdd _size -> "BVAdd"
    | BVSub _size -> "BVSub"
    | BVMul _size -> "BVMul"
    | BVDiv (_size, signed) -> sprintf "BV%sDiv" (str_of_signed signed)
    | BVRem (_size, signed) -> sprintf "BV%sRem" (str_of_signed signed)
    | BVSMod _size -> "BVSMod"
    | BVSHL _size -> "BVSHL"
    | BVLSHR _size -> "BVLSHR"
    | BVASHR _size -> "BVASHR"
    | BVEXTRACT _ -> "BVEXTRACT"
    | BVSEXT _ -> "BVSEXT"
    | BVZEXT _ -> "BVZEXT"
    | BVCONCAT _ -> "BVCONCAT"
    | _ -> failwith "BVTerm.str_of_sym"

  let str_of_sort_theory = function
    | SBV size -> sprintf "bv%s" (str_of_size size)
    | _ -> failwith "unknown sort in BVTerm.str_of_sort_theory"

  let str_of_sort = open_str_of_sort str_of_sort_theory
  let str_of = open_str_of str_of_sort str_of_sym

  (** Observation *)

  let bits_of = function None -> 32 (*ToDo*) | Some bits -> bits
  let is_signed = function None -> true (*ToDo*) | Some signed -> signed

  (** Construction *)

  let mk_bvnum ~size n = mk_con (BVNum (size, int2bv (bits_of size) n))
  let mk_bvnot ~size = mk_con (BVNot size)
  let mk_bvand ~size = mk_con (BVAnd size)
  let mk_bvor ~size = mk_con (BVOr size)
  let mk_bvxor ~size = mk_con (BVXor size)
  let mk_bvnand ~size = mk_con (BVNand size)
  let mk_bvnor ~size = mk_con (BVNor size)
  let mk_bvxnor ~size = mk_con (BVXnor size)
  let mk_bvneg ~size = mk_con (BVNeg size)
  let mk_bvadd ~size = mk_con (BVAdd size)
  let mk_bvsub ~size = mk_con (BVSub size)
  let mk_bvmul ~size = mk_con (BVMul size)
  let mk_bvdiv ~size ~signed = mk_con (BVDiv (size, signed))
  let mk_bvrem ~size ~signed = mk_con (BVRem (size, signed))
  let mk_bvsmod ~size = mk_con (BVSMod size)
  let mk_bvshl ~size = mk_con (BVSHL size)
  let mk_bvlshr ~size = mk_con (BVLSHR size)
  let mk_bvashr ~size = mk_con (BVASHR size)
  let mk_bvextract ~size h l = mk_con (BVEXTRACT (size, h, l))
  let mk_bvsext ~size ext = mk_con (BVSEXT (size, ext))
  let mk_bvzext ~size ext = mk_con (BVZEXT (size, ext))
  let mk_bvconcat ~size1 ~size2 = mk_con (BVCONCAT (size1, size2))

  (** Observation *)

  let is_bv_sort = function SBV _ -> true | _ -> false
end

module type IRBTermType = sig
  include IntTermType
  include RealTermType
  include BVTermType

  type sym += IntToReal | RealToInt | IntToBV of size | BVToInt of size * signed

  (** Construction *)

  val mk_int_to_real : unit -> term
  val mk_real_to_int : unit -> term
  val mk_int_to_bv : size:size -> term
  val mk_bv_to_int : size:size -> signed:signed -> term
end

module IRBTerm : IRBTermType = struct
  include IntTerm
  include RealTerm
  include BVTerm

  type sym += IntToReal | RealToInt | IntToBV of size | BVToInt of size * signed

  (** Sorts *)

  let ri = Sort.mk_arrow SReal SInt
  let ir = Sort.mk_arrow SInt SReal

  let sym_sort_map =
    Map.force_merge_list
      [
        Map.Poly.of_alist_exn [ (IntToReal, ir); (RealToInt, ri) ];
        IntTerm.sym_sort_map;
        RealTerm.sym_sort_map;
        BVTerm.sym_sort_map;
      ]

  let sort_of_sym = function
    | IntToBV size -> Sort.mk_arrow SInt (SBV size)
    | BVToInt (size, _) -> Sort.mk_arrow (SBV size) SInt
    | sym -> (
        try Map.Poly.find_exn sym_sort_map sym
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try IntTerm.sort_of_sym sym
          with exn_ when not (Common.Timer.is_async exn_) -> (
            try RealTerm.sort_of_sym sym
            with exn_ when not (Common.Timer.is_async exn_) -> (
              try BVTerm.sort_of_sym sym
              with exn_ when not (Common.Timer.is_async exn_) ->
                failwith "IRBTerm.sort_of_sym"))))

  (** Printing *)

  let str_of_sym = function
    | IntToReal -> "IntToReal"
    | RealToInt -> "RealToInt"
    | IntToBV _ -> "IntToBV"
    | BVToInt _ -> "BVToInt"
    | sym -> (
        try IntTerm.str_of_sym sym
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try RealTerm.str_of_sym sym
          with exn_ when not (Common.Timer.is_async exn_) -> (
            try BVTerm.str_of_sym sym
            with exn_ when not (Common.Timer.is_async exn_) ->
              failwith "IRBTerm.str_of_sym")))

  let str_of_termlit = function
    | IntLit n -> Z.to_string n
    | RealLit r -> Q.to_string r
    | _ -> assert false

  let str_of_sort_theory = function
    | SInt -> "int"
    | SReal -> "real"
    | SBV size -> sprintf "bv%s" (BVTerm.str_of_size size)
    | _ -> failwith "unknown sort IRBTerm.str_of_sort_theory"

  let str_of_sort = open_str_of_sort str_of_sort_theory
  let str_of = open_str_of str_of_sort str_of_sym

  (** Construction *)

  let mk_int_to_real () = mk_con IntToReal
  let mk_real_to_int () = mk_con RealToInt
  let mk_int_to_bv ~size = mk_con (IntToBV size)
  let mk_bv_to_int ~size ~signed = mk_con (BVToInt (size, signed))

  (** Evalaution *)

  let is_termlit lit = IntTerm.is_termlit lit || RealTerm.is_termlit lit

  let of_termlit lit =
    if IntTerm.is_termlit lit then IntTerm.of_termlit lit
    else if RealTerm.is_termlit lit then RealTerm.of_termlit lit
    else assert false

  let assert_sort_check_of_theory sort lit =
    match (sort, lit) with
    | SInt, IntLit _ -> ()
    | SReal, RealLit _ -> ()
    | _ -> assert false

  let assert_sort_check = open_assert_sort_check assert_sort_check_of_theory

  let eval_sym = function
    | RealToInt ->
        FunLit
          (function
          | RealLit x -> IntLit (Z.fdiv (Q.num x) (Q.den x)) (* floor *)
          | _ -> assert false)
    | IntToReal ->
        FunLit
          (function IntLit x -> RealLit (Q.of_bigint x) | _ -> assert false)
    | sym ->
        if Map.Poly.mem RealTerm.sym_sort_map sym then RealTerm.eval_sym sym
        else if Map.Poly.mem IntTerm.sym_sort_map sym then IntTerm.eval_sym sym
        else assert false

  let eval = open_eval eval_sym of_termlit
end

module type TupleTermType = sig
  include TermType

  type Sort.t += STuple of Sort.t list
  type sym += TupleCons of Sort.t list | TupleSel of Sort.t list * int

  (** Sorts *)

  val mk_stuple : Sort.t list -> Sort.t
  val let_stuple : Sort.t -> Sort.t list

  (** Construction *)

  val mk_tuple_cons : Sort.t list -> term
  val mk_tuple_sel : Sort.t list -> int -> term
  val tuple_of : Sort.t list -> term list -> term
  val tuple_sel_of : Sort.t list -> term -> int -> term

  (** Destruction *)

  val let_tuple : term -> term list

  (** Observation *)

  val is_tuple_cons : term -> bool
  val is_tuple_sel : term -> bool
end

module TupleTerm : TupleTermType = struct
  include Term

  type Sort.t += STuple of Sort.t list
  type sym += TupleCons of Sort.t list | TupleSel of Sort.t list * int

  (** Sorts *)

  let sort_of_sym = function
    | TupleCons sorts -> Sort.mk_fun (sorts @ [ STuple sorts ])
    | TupleSel (sorts, i) -> Sort.mk_fun (sorts @ [ List.nth_exn sorts i ])
    | _ -> failwith "TupleTerm.sort_of_sym"

  let mk_stuple sorts = STuple sorts
  let let_stuple = function STuple sorts -> sorts | _ -> assert false

  (** Printing *)

  let str_of_sym = function
    | TupleCons _ -> sprintf "tuple"
    | TupleSel (_, i) -> sprintf "tuple.%d" i
    | _ -> failwith "TupleTerm.str_of_sym"

  (** Construction *)

  let mk_tuple_cons sorts = Term.mk_con (TupleCons sorts)
  let mk_tuple_sel sorts i = Term.mk_con (TupleSel (sorts, i))
  let tuple_of sorts ts = Term.mk_apps (mk_tuple_cons sorts) ts
  let tuple_sel_of sorts term i = Term.mk_apps (mk_tuple_sel sorts i) [ term ]

  (** Destruction *)

  let let_tuple t = Term.let_apps t |> snd

  (** Observation *)

  let is_tuple_cons = function
    | App (Con (TupleCons _, _), _, _) -> true
    | _ -> false

  let is_tuple_sel = function
    | App (Con (TupleSel _, _), _, _) -> true
    | _ -> false
end

module type RefTermType = sig
  include TermType

  type Sort.t += SRef of Sort.t
  type sym += Ref of Sort.t | Deref of Sort.t | Update of Sort.t

  (** Construction *)

  val mk_ref : Sort.t -> term
  val mk_deref : Sort.t -> term
  val mk_update : Sort.t -> term
end

module RefTerm : RefTermType = struct
  include Term

  type Sort.t += SRef of Sort.t
  type sym += Ref of Sort.t | Deref of Sort.t | Update of Sort.t

  (** Construction *)

  let mk_ref sort = Term.mk_con (Ref sort)
  let mk_deref sort = Term.mk_con (Deref sort)
  let mk_update sort = Term.mk_con (Update sort)
end

module type DatatypeType = sig
  type sel = Sel of string * Sort.t | InSel of string * string * Sort.t list
  type cons = { name : string; sels : sel list }
  type func = FCons of cons | FSel of sel
  type flag = FDt | FCodt | Undef | Alias of Sort.t
  type dt = { name : string; params : Sort.t list; conses : cons list }
  type t = { name : string; dts : dt list; flag : flag }

  (** Construction *)

  val mk_dt : string -> Sort.t list -> dt
  val make : string -> dt list -> flag -> t
  val mk_uninterpreted_datatype : ?numeral:int -> string -> t
  (* val mk_cons : ?sels:sel list -> string -> cons
     val mk_sel : string -> Sort.t -> sel
     val mk_insel : string -> string -> sel *)

  (** Observation *)

  val name_of_sel : sel -> string
  val sels_of_cons : cons -> sel list
  val name_of_cons : cons -> string
  val name_of_dt : dt -> string
  val params_of_dt : dt -> Sort.t list
  val conses_of_dt : dt -> cons list
  val full_name_of_dt : (Sort.t -> string) -> dt -> string
  val dts_of : t -> dt list
  val name_of : t -> string
  val flag_of : t -> flag
  val look_up_dt : t -> string -> dt option
  val dt_of : t -> dt
  val conses_of : t -> cons list
  val params_of : t -> Sort.t list
  val full_name_of : (Sort.t -> string) -> t -> string
  val look_up_cons : t -> string -> cons option
  val look_up_sel_of_cons : cons -> string -> sel option
  val look_up_sel : t -> string -> sel option
  val look_up_func : t -> string -> func option
  val sort_of : t -> Sort.t
  val is_dt : t -> bool
  val is_codt : t -> bool
  val is_undef : t -> bool
  val is_alias : t -> bool
  val is_cons : func -> bool
  val is_sel : func -> bool

  (** Printing *)

  val str_of_sel : sel -> string
  val str_of_cons : cons -> string
  val str_of_flag : flag -> string
  val str_of : t -> string

  (** Transformation *)

  val update_name : t -> string -> t
  val update_dts : dt list -> dt -> dt list
  val update_dt : t -> dt -> t
  val update_params : t -> Sort.t list -> t
  val update_conses : t -> cons list -> t
  val add_cons : t -> cons -> t
  val add_sel : cons -> sel -> cons

  val subst_sorts :
    (Ident.svar * Sort.t -> Sort.t -> Sort.t) -> Ident.svar * Sort.t -> dt -> dt

  (** Observation *)

  val sort_of_sel : t -> sel -> Sort.t
  val sorts_of_cons_args : t -> cons -> Sort.t list
  val is_finite : t -> bool
  val is_singleton : Sort.t -> bool
  val fsym_of_cons : t -> cons -> sym
  val fsym_of_sel : t -> sel -> sym
  val fsym_of_func : t -> func -> sym
  val look_up_base_cons : t -> cons option

  (** Conversion *)

  val of_old_flag :
    (LogicOld.Sort.t -> Sort.t) -> LogicOld.Datatype.flag -> flag
  val of_old_sel : (LogicOld.Sort.t -> Sort.t) -> LogicOld.Datatype.sel -> sel

  val of_old_cons :
    (LogicOld.Sort.t -> Sort.t) -> LogicOld.Datatype.cons -> cons

  val of_old_dt : (LogicOld.Sort.t -> Sort.t) -> LogicOld.Datatype.dt -> dt
  val of_old : (LogicOld.Sort.t -> Sort.t) -> LogicOld.Datatype.t -> t
  val to_old_flag :
    (Sort.t -> LogicOld.Sort.t) -> flag -> LogicOld.Datatype.flag

  (* val to_old_sort : Sort.t -> LogicOld.Sort.t *)
  val to_old_sel : (Sort.t -> LogicOld.Sort.t) -> sel -> LogicOld.Datatype.sel

  val to_old_cons :
    (Sort.t -> LogicOld.Sort.t) -> cons -> LogicOld.Datatype.cons

  val to_old_dt : (Sort.t -> LogicOld.Sort.t) -> dt -> LogicOld.Datatype.dt
  val to_old : (Sort.t -> LogicOld.Sort.t) -> t -> LogicOld.Datatype.t
end

module type DatatypeTermType = sig
  include TermType

  type dt
  type dtcons
  type dtsel
  type flag

  type sym +=
    | DTSel of string * dt * Sort.t
    | DTCons of string * Sort.t list * dt

  type Sort.t += SDT of dt | SUS of string * Sort.t list

  (** Sorts *)

  val is_dt : Sort.t -> bool
  val is_finite_dt : ?his:Sort.t list -> Sort.t -> bool
  val is_codt : Sort.t -> bool
  val is_undef : Sort.t -> bool

  (** Construction *)

  val mk_sel : dt -> string -> term
  val mk_cons : dt -> string -> term

  val mk_dummy :
    (Sort.t -> term) -> (Sort.t -> LogicOld.Sort.t) -> Sort.t -> term

  (** Observation *)

  val is_cons : term -> bool
  val is_sel : term -> bool
  val sels_of_cons : sym -> dtsel list
end

module rec Datatype : DatatypeType = struct
  type sel = Sel of string * Sort.t | InSel of string * string * Sort.t list
  type cons = { name : string; sels : sel list }
  type func = FCons of cons | FSel of sel
  type flag = FDt | FCodt | Undef | Alias of Sort.t
  type dt = { name : string; params : Sort.t list; conses : cons list }
  type t = { name : string; dts : dt list; flag : flag }

  (** Construction *)

  let mk_dt name params = { name; params; conses = [] }
  let make name dts flag = { name; dts; flag }

  let mk_uninterpreted_datatype ?(numeral = 0) name =
    make name
      [ mk_dt name @@ List.init numeral ~f:(fun _ -> Sort.mk_fresh_svar ()) ]
      Undef

  (** Observation *)

  let name_of_sel = function Sel (name, _) | InSel (name, _, _) -> name
  let sels_of_cons (cons : cons) = cons.sels
  let name_of_cons (cons : cons) = cons.name
  let name_of_dt (dt : dt) = dt.name
  let params_of_dt (dt : dt) = dt.params
  let conses_of_dt (dt : dt) = dt.conses

  let full_name_of_dt str_of_sort dt =
    String.concat_map_list_append ~sep:", " (params_of_dt dt) ~f:str_of_sort
      (name_of_dt dt)

  let dts_of t = t.dts
  let name_of t = t.name
  let flag_of t = t.flag

  let look_up_dt t name =
    List.find ~f:(name_of_dt >> Stdlib.( = ) name) @@ dts_of t

  let dt_of t =
    match look_up_dt t @@ name_of t with Some dt -> dt | _ -> assert false

  let conses_of t = conses_of_dt @@ dt_of t
  let params_of t = params_of_dt @@ dt_of t

  let full_name_of str_of_sort t =
    String.concat_map_list_append ~sep:", " (params_of t) ~f:str_of_sort
      (name_of t)

  let look_up_cons t name =
    List.find (conses_of t) ~f:(name_of_cons >> Stdlib.( = ) name)

  let look_up_sel_of_cons cons name =
    List.find (sels_of_cons cons) ~f:(name_of_sel >> Stdlib.( = ) name)

  let look_up_sel t name =
    List.find_map (conses_of t) ~f:(Fn.flip look_up_sel_of_cons name)

  let look_up_func t name =
    match look_up_cons t name with
    | Some cons -> Some (FCons cons)
    | None -> (
        match look_up_sel t name with
        | Some sel -> Some (FSel sel)
        | None -> None)

  let sort_of t =
    match flag_of t with
    | Undef -> DatatypeTerm.SUS (name_of t, params_of t)
    | _ -> DatatypeTerm.SDT t

  let is_dt t = match flag_of t with FDt -> true | _ -> false
  let is_codt t = match flag_of t with FCodt -> true | _ -> false
  let is_undef t = match flag_of t with Undef -> true | _ -> false
  let is_alias t = match flag_of t with Alias _ -> true | _ -> false
  let is_cons = function FCons _ -> true | _ -> false
  let is_sel = function FSel _ -> true | _ -> false

  (** Printing *)

  let str_of_sel = function
    | Sel (name, ret_sort) -> sprintf "%s : %s" name (Term.str_of_sort ret_sort)
    | InSel (name, ret_name, params) ->
        sprintf "%s : %s" name
        @@ full_name_of_dt Term.str_of_sort
        @@ mk_dt ret_name params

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
        sprintf "%s %s where [%s]" (str_of_flag flag)
          (full_name_of Term.str_of_sort t)
        @@ String.concat_map_list ~sep:" and " (dts_of t) ~f:(fun dt ->
            sprintf "%s %s = %s" (str_of_flag flag)
              (full_name_of_dt Term.str_of_sort dt)
            (*String.concat_map_list ~sep:" " ~f:Term.str_of_sort @@ params_of_dt dt)*)
            @@ String.concat_map_list ~sep:" | " ~f:str_of_cons
            @@ conses_of_dt dt)

  (** Transformation *)

  let update_name t name = { t with name }

  let rec update_dts dts dt =
    match dts with
    | [] -> []
    | dt1 :: tl ->
        if String.(name_of_dt dt1 = name_of_dt dt) then dt :: tl
        else dt1 :: update_dts tl dt

  let update_dt t dt = { t with dts = update_dts (dts_of t) dt }

  let rec update_dt_params t dt params his =
    let conses' =
      List.fold2_exn (params_of_dt dt) params ~init:(conses_of_dt dt)
        ~f:(fun conses arg1 arg ->
          List.map conses ~f:(fun cons ->
              let sels' =
                List.map (sels_of_cons cons) ~f:(function
                  | Sel (name, (Sort.SVar _ as svar)) when Stdlib.(svar = arg1)
                    -> (
                      match arg with
                      | DatatypeTerm.SDT t1 -> (
                          match look_up_dt t (name_of t1) with
                          | Some _ -> InSel (name, name_of t1, params_of t1)
                          | _ -> Sel (name, arg))
                      | _ -> Sel (name, arg))
                  | InSel (name, ret_name, params) ->
                      InSel
                        ( name,
                          ret_name,
                          List.map params ~f:(fun svar ->
                              if Stdlib.(svar = arg1) then arg else svar) )
                  | sel -> sel)
              in
              { cons with sels = sels' }))
    in
    ( List.fold_left conses' ~init:t ~f:(fun t cons ->
          List.fold_left (sels_of_cons cons) ~init:t ~f:(fun t -> function
            | Sel _ -> t
            | InSel (_, ret_sort, params) ->
                if not @@ List.exists his ~f:(Stdlib.( = ) ret_sort) then
                  let t', dt' =
                    update_dt_params (update_name t ret_sort)
                      (dt_of @@ update_name t ret_sort)
                      params (ret_sort :: his)
                  in
                  update_name (update_dt t' dt') (name_of t)
                else t)),
      { dt with params; conses = conses' } )

  and update_params t params =
    Tuple2.uncurry update_dt
    @@ update_dt_params t (dt_of t) params [ name_of t ]

  let update_conses t conses = update_dt t { (dt_of t) with conses }

  let add_cons t cons =
    let dt = dt_of t in
    update_dt t { dt with conses = cons :: conses_of_dt dt }

  let add_sel cons sel = { cons with sels = sel :: sels_of_cons cons }

  let subst_sorts subst_sort map dt =
    {
      dt with
      conses =
        List.map (conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      InSel (name, ret_name, List.map params ~f:(subst_sort map))
                  | Sel (name, ret_sort) -> Sel (name, subst_sort map ret_sort));
            });
      params = List.map (params_of_dt dt) ~f:(subst_sort map);
    }

  (** Observation *)

  (* A nested field holds a member of its own group by the reference variable
     of [LogicOld.Datatype.member_ref_sort], as a datatype parameter; its sort
     is read with each reference replaced by that member's instance in [t]. *)
  let rec unfold_member_refs t sort =
    match sort with
    | Sort.SVar (Ident.Svar n) -> (
        match
          String.chop_prefix n ~prefix:"#member:"
        with
        | Some m when Option.is_some (look_up_dt t m) ->
            sort_of (update_name t m)
        | _ -> sort)
    | DatatypeTerm.SDT u ->
        let ps = params_of u in
        let ps' = List.map ps ~f:(unfold_member_refs t) in
        if List.for_all2_exn ps ps' ~f:phys_equal then sort
        else DatatypeTerm.SDT (update_params u ps')
    | _ -> sort

  let sort_of_sel t = function
    | Sel (_, sort) -> unfold_member_refs t sort
    | InSel (_, ret_name, params) -> (
        match look_up_dt t ret_name with
        | Some _ -> sort_of @@ update_params (update_name t ret_name) params
        | None -> failwith @@ sprintf "unknown sort:%s" ret_name)

  let sorts_of_cons_args t cons =
    List.map (sels_of_cons cons) ~f:(sort_of_sel t)

  let is_finite t =
    not
    @@ List.exists (conses_of t) ~f:(fun cons ->
        List.for_all (sorts_of_cons_args t cons) ~f:(fun arg ->
            Stdlib.(arg = DatatypeTerm.SDT t) && DatatypeTerm.is_finite_dt arg))

  let rec is_singleton = function
    | DatatypeTerm.SDT t as sort -> (
        match conses_of t with
        | [ cons ] ->
            List.for_all (sorts_of_cons_args t cons) ~f:(fun arg ->
                Stdlib.(arg = sort) || is_singleton arg)
        | _ -> false)
    | _ -> false

  let fsym_of_cons t cons =
    (*let t = fresh_of t in*)
    match look_up_cons t @@ name_of_cons cons with
    | Some cons ->
        DatatypeTerm.DTCons (name_of_cons cons, sorts_of_cons_args t cons, t)
    | None -> assert false

  let fsym_of_sel t sel =
    (*let t = fresh_of t in*)
    match look_up_sel t @@ name_of_sel sel with
    | None -> assert false
    | Some (Sel (name, ret_sort)) -> DatatypeTerm.DTSel (name, t, ret_sort)
    | Some (InSel (name, ret_name, params)) -> (
        match look_up_dt t ret_name with
        | Some _ ->
            DatatypeTerm.DTSel
              (name, t, sort_of @@ update_params (update_name t ret_name) params)
        | None -> failwith @@ sprintf "unknown dt sort: %s" ret_name)

  let fsym_of_func t = function
    | FCons cons -> fsym_of_cons t cons
    | FSel sel -> fsym_of_sel t sel

  let look_up_base_cons t =
    let has_direct_base t =
      List.exists (conses_of t) ~f:(fun cons ->
          List.for_all (sels_of_cons cons) ~f:(function
            | Sel _ -> true
            | InSel _ -> false))
    in
    let rec look_up_other_base t his =
      if List.exists his ~f:(name_of >> Stdlib.( = ) (name_of t)) then None
      else
        List.find (conses_of t) ~f:(fun cons ->
            List.for_all (sels_of_cons cons) ~f:(function
              | Sel _ -> true
              | InSel (_, ret_name, _) ->
                  let ret_dt = update_name t ret_name in
                  if has_direct_base ret_dt then true
                  else Option.is_some @@ look_up_other_base ret_dt (t :: his)))
    in
    List.find (conses_of t) ~f:(fun cons ->
        List.for_all (sels_of_cons cons) ~f:(function
          | Sel _ -> true
          | InSel (_, ret_name, _) ->
              Option.is_some
              @@ look_up_other_base (update_name t ret_name) [ t ]))

  (*let fresh_of t =
    let dts' =
      List.map (dts_of t) ~f:(fun dt ->
          let params' = List.map (params_of_dt dt) ~f:(function Sort.SVar _ -> Sort.mk_fresh_svar () | arg -> arg) in
          snd @@ update_dt_params t dt params' [])
    in
    { t with dts = dts' }*)

  (** Conversion *)

  let rec of_old_flag of_old_sort = function
    | LogicOld.Datatype.FDt -> FDt
    | LogicOld.Datatype.FCodt -> FCodt
    | LogicOld.Datatype.Undef -> Undef
    | LogicOld.Datatype.Alias s -> Alias (of_old_sort s)

  and of_old_sel of_old_sort = function
    | LogicOld.Datatype.Sel (name, ret_sort) -> Sel (name, of_old_sort ret_sort)
    | LogicOld.Datatype.InSel (name, ret_name, params) ->
        InSel (name, ret_name, List.map params ~f:of_old_sort)

  and of_old_cons of_old_sort old_cons =
    let name = LogicOld.Datatype.name_of_cons old_cons in
    let sels = LogicOld.Datatype.sels_of_cons old_cons in
    { name; sels = List.map sels ~f:(of_old_sel of_old_sort) }

  and of_old_dt of_old_sort old_dt =
    let name = LogicOld.Datatype.name_of_dt old_dt in
    let conses = LogicOld.Datatype.conses_of_dt old_dt in
    let params = LogicOld.Datatype.params_of_dt old_dt in
    {
      name;
      conses = List.map conses ~f:(of_old_cons of_old_sort);
      params = List.map params ~f:of_old_sort;
    }

  and of_old of_old_sort old_t =
    let dts = LogicOld.Datatype.dts_of old_t in
    let name = LogicOld.Datatype.name_of old_t in
    let flag = LogicOld.Datatype.flag_of old_t in
    {
      name;
      flag = of_old_flag of_old_sort flag;
      dts = List.map dts ~f:(of_old_dt of_old_sort);
    }

  let rec to_old_flag to_old_sort = function
    | FDt -> LogicOld.Datatype.FDt
    | FCodt -> LogicOld.Datatype.FCodt
    | Undef -> LogicOld.Datatype.Undef
    | Alias s -> LogicOld.Datatype.Alias (to_old_sort s)

  and to_old_sel to_old_sort = function
    | Sel (name, ret_sort) -> LogicOld.Datatype.Sel (name, to_old_sort ret_sort)
    | InSel (name, ret_name, params) ->
        LogicOld.Datatype.InSel (name, ret_name, List.map params ~f:to_old_sort)

  and to_old_cons to_old_sort cons =
    let name = name_of_cons cons in
    let sels = sels_of_cons cons |> List.map ~f:(to_old_sel to_old_sort) in
    LogicOld.Datatype.mk_cons name ~sels

  and to_old_dt to_old_sort dt =
    let name = name_of_dt dt in
    let conses = conses_of_dt dt |> List.map ~f:(to_old_cons to_old_sort) in
    let params = params_of_dt dt |> List.map ~f:to_old_sort in
    { (LogicOld.Datatype.mk_dt name params) with conses }

  and to_old to_old_sort t =
    let dts = dts_of t in
    let name = name_of t in
    let flag = flag_of t in
    LogicOld.Datatype.make name
      (List.map dts ~f:(to_old_dt to_old_sort))
      (to_old_flag to_old_sort flag)
end

and DatatypeTerm :
  (DatatypeTermType
    with type dt := Datatype.t
     and type dtcons := Datatype.cons
     and type dtsel := Datatype.sel
     and type flag := Datatype.flag) = struct
  include Term

  type sym +=
    | DTSel of string * Datatype.t * Sort.t
    | DTCons of string * Sort.t list * Datatype.t

  type Sort.t += SDT of Datatype.t | SUS of string * Sort.t list

  (** Sorts *)

  let sort_of_sym = function
    | DTSel (_, dt, sort) -> Sort.mk_arrow (SDT dt) sort
    | DTCons (_, sorts, dt) -> Sort.mk_fun @@ sorts @ [ SDT dt ]
    | _ -> failwith "DatatypeTerm.sort_of_sym"

  (** Printing *)

  let str_of_sym = function
    | DTSel (name, _, _) -> name
    | DTCons (name, _, _) -> name
    | _ -> failwith "DatatypeTerm.str_of_sym"

  (** Construction *)

  let mk_cons dt name =
    match Datatype.look_up_cons dt name with
    | Some cons -> Term.mk_con @@ Datatype.fsym_of_cons dt cons
    | _ -> failwith @@ "unknown cons :" ^ name

  let mk_sel dt name =
    match Datatype.look_up_sel dt name with
    | Some sel -> Term.mk_con @@ Datatype.fsym_of_sel dt sel
    | _ -> failwith @@ "unknown sel :" ^ name

  let mk_dummy f to_old_sort = function
    | SDT dt when Datatype.is_dt dt -> (
        match Datatype.look_up_base_cons dt with
        | Some cons ->
            mk_apps (mk_cons dt @@ Datatype.name_of_cons cons)
            @@ List.map ~f
            @@ Datatype.sorts_of_cons_args dt cons
        | None -> assert false)
    | SUS _ as sort ->
        let (tvar, _), _ =
          LogicOld.Term.let_var (LogicOld.Term.mk_dummy (to_old_sort sort))
        in
        mk_var tvar
    | sort -> f sort

  (** Observation *)

  let is_dt = function SDT dt -> Datatype.is_dt dt | _ -> false
  let is_codt = function SDT dt -> Datatype.is_codt dt | _ -> false
  let is_undef = function SUS (_, _) -> true | _ -> false

  let rec is_finite_dt ?(his = []) sort =
    if List.exists his ~f:(Stdlib.( = ) sort) then false
    else
      match sort with
      | SDT dt ->
          List.for_all (Datatype.conses_of dt) ~f:(fun cons ->
              Datatype.sorts_of_cons_args dt cons
              |> List.for_all ~f:(is_finite_dt ~his:(sort :: his)))
      | _ -> false

  let is_cons = function App (Con (DTCons _, _), _, _) -> true | _ -> false
  let is_sel = function App (Con (DTSel _, _), _, _) -> true | _ -> false

  let sels_of_cons = function
    | DTCons (name, _, dt) -> (
        match Datatype.look_up_cons dt name with
        | Some cons -> Datatype.sels_of_cons cons
        | _ -> assert false)
    | _ -> assert false
end

module type SeqTermType = sig
  include TermType

  (* SMT-LIB's parametric sequences, the counterpart of
     [LogicOld.T_seq]; not [LogicOld.T_trace], which is a word algebra
     over abstract symbols with no element sort. *)
  type sym +=
    | SqEmpty of Sort.t
    | SqUnit of Sort.t
    | SqConcat of Sort.t
    | SqLen of Sort.t
    | SqNth of Sort.t
    | SqExtract of Sort.t
    | SqStore of Sort.t

  type Sort.t += SSeq of Sort.t

  val elem_sort_of : Sort.t -> Sort.t
  val is_seq_sort : Sort.t -> bool
  val mk_seq_sort : Sort.t -> Sort.t
  val mk_empty : Sort.t -> term
  val mk_unit : Sort.t -> term
  val mk_concat : Sort.t -> term
  val mk_len : Sort.t -> term
  val mk_nth : Sort.t -> term
  val mk_extract : Sort.t -> term
  val mk_sq_store : Sort.t -> term
end

module SeqTerm : SeqTermType = struct
  include Term

  type sym +=
    | SqEmpty of Sort.t
    | SqUnit of Sort.t
    | SqConcat of Sort.t
    | SqLen of Sort.t
    | SqNth of Sort.t
    | SqExtract of Sort.t
    | SqStore of Sort.t

  type Sort.t += SSeq of Sort.t

  (** Sorts *)

  let sort_of_sym = function
    | SqEmpty se -> SSeq se
    | SqUnit se -> Sort.mk_fun [ se; SSeq se ]
    | SqConcat se -> Sort.mk_fun [ SSeq se; SSeq se; SSeq se ]
    | SqLen se -> Sort.mk_fun [ SSeq se; IntTerm.SInt ]
    | SqNth se -> Sort.mk_fun [ SSeq se; IntTerm.SInt; se ]
    | SqExtract se ->
        Sort.mk_fun [ SSeq se; IntTerm.SInt; IntTerm.SInt; SSeq se ]
    | SqStore se -> Sort.mk_fun [ SSeq se; IntTerm.SInt; se; SSeq se ]
    | _ -> failwith "SeqTerm.sort_of_sym"

  let elem_sort_of = function SSeq se -> se | _ -> failwith "not a seq sort"
  let is_seq_sort = function SSeq _ -> true | _ -> false

  (** Printing *)

  let str_of_sym = function
    | SqEmpty _ -> "seq.empty"
    | SqUnit _ -> "seq.unit"
    | SqConcat _ -> "seq.++"
    | SqLen _ -> "seq.len"
    | SqNth _ -> "seq.nth"
    | SqExtract _ -> "seq.extract"
    | SqStore _ -> "seq.store"
    | _ -> failwith "SeqTerm.str_of_sym"

  (** Construction *)

  let mk_seq_sort se = SSeq se
  let mk_empty se = Term.mk_con (SqEmpty se)
  let mk_unit se = Term.mk_con (SqUnit se)
  let mk_concat se = Term.mk_con (SqConcat se)
  let mk_len se = Term.mk_con (SqLen se)
  let mk_nth se = Term.mk_con (SqNth se)
  let mk_extract se = Term.mk_con (SqExtract se)
  let mk_sq_store se = Term.mk_con (SqStore se)
end

module type ArrayTermType = sig
  include TermType

  type sym +=
    | AConst of Sort.t * Sort.t
    | AStore of Sort.t * Sort.t
    | ASelect of Sort.t * Sort.t
    | ALambda of Sort.t * Sort.t

  type Sort.t += SArray of Sort.t * Sort.t

  (** Sorts *)

  val index_sort_of : Sort.t -> Sort.t
  val elem_sort_of : Sort.t -> Sort.t
  val is_array_sort : Sort.t -> bool
  val count_array_args : Sort.t -> int
  val count_array_params : term -> int
  val occurs_array_literal : term -> bool

  (** Construction *)

  val mk_array_sort : Sort.t -> Sort.t -> Sort.t
  val mk_select : Sort.t -> Sort.t -> term
  val mk_store : Sort.t -> Sort.t -> term
  val mk_const_array : Sort.t -> Sort.t -> term
  val mk_array_lambda : Sort.t -> Sort.t -> term
end

module ArrayTerm : ArrayTermType = struct
  include Term

  (* [ALambda (si, se)] turns a function into the array it denotes: applied to
     a [Bin (Lambda, x, si, body)] it is [LogicOld.T_array.ALambda]. *)
  type sym +=
    | AConst of Sort.t * Sort.t
    | AStore of Sort.t * Sort.t
    | ASelect of Sort.t * Sort.t
    | ALambda of Sort.t * Sort.t

  type Sort.t += SArray of Sort.t * Sort.t

  (** Sorts *)

  let sort_of_sym = function
    | AConst (s1, s2) -> Sort.mk_fun [ s2; SArray (s1, s2) ]
    | AStore (s1, s2) ->
        Sort.mk_fun [ SArray (s1, s2); s1; s2; SArray (s1, s2) ]
    | ASelect (s1, s2) -> Sort.mk_fun [ SArray (s1, s2); s1; s2 ]
    | ALambda (s1, s2) ->
        Sort.mk_fun [ Sort.mk_fun [ s1; s2 ]; SArray (s1, s2) ]
    | _ -> failwith "ArrayTerm.sort_of_sym"

  let index_sort_of = function
    | SArray (si, _) -> si
    | _ -> failwith "not array sort"

  let elem_sort_of = function
    | SArray (_, se) -> se
    | _ -> failwith "not array sort"

  let is_array_sort = function SArray _ -> true | _ -> false

  (* How many of a function sort's argument positions are arrays. *)
  let count_array_args s =
    let rec inner = function
      | Sort.SArrow (SArray _, c) -> 1 + inner c.val_type
      | Sort.SArrow (_, c) -> inner c.val_type
      | _ -> 0
    in
    inner s

  (* The same question of a lambda term, which is what a caller holding a
     template has rather than its sort. *)
  let count_array_params t =
    List.count (fst @@ Term.let_lam t) ~f:(snd >> is_array_sort)

  (* Does a constant array occur anywhere in this term?  An array built as a
     literal rather than read is the shape that takes a goal out of the
     fragment a first-order solver decides, so a caller may need to know
     before asking one. *)
  let occurs_array_literal t =
    let rec inner (t : term) =
      match t with
      | Con (AConst _, _) -> true
      | Con _ -> false
      | App (f, a, _) -> inner f || inner a
      | _ -> false
    in
    inner t

  (** Printing *)

  let str_of_sym = function
    | AConst _ -> "array_const"
    | AStore _ -> "store"
    | ASelect _ -> "select"
    | ALambda _ -> "array_lambda"
    | _ -> failwith "ArrayTerm.str_of_sym"

  (** Construction *)

  let mk_array_sort s1 s2 = SArray (s1, s2)
  let mk_const_array s1 s2 = Term.mk_con (AConst (s1, s2))
  let mk_store s1 s2 = Term.mk_con (AStore (s1, s2))
  let mk_select s1 s2 = Term.mk_con (ASelect (s1, s2))
  let mk_array_lambda s1 s2 = Term.mk_con (ALambda (s1, s2))
end

module type StringTermType = sig
  include TermType

  type Sort.t += SString
  type sym += StrConst of string

  (** Construction *)

  val make : string -> term

  (** Destruction *)

  val let_string_const : term -> string * info
end

module StringTerm : StringTermType = struct
  include Term

  type Sort.t += SString
  type sym += StrConst of string

  (** Sorts *)

  let sort_of_sym = function
    | StrConst _ -> SString
    | _ -> failwith "StringTerm.sort_of_sym"

  (** Printing *)

  let str_of_sym = function
    | StrConst str -> sprintf "\"%s\"" str
    | _ -> failwith "StringTerm.str_of_sym"

  (** Construction *)

  let make str = Term.mk_sym_app (StrConst str) []

  (** Destruction *)

  let let_string_const = function
    | Con (StrConst str, info) -> (str, info)
    | _ -> assert false
end

module type TraceTermType = sig
  include TermType

  type Sort.t += STrace of bool

  type sym +=
    | TrEpsilon
    | TrSymbol of string
    | TrConcat of bool
    | TrLeftQuotient of bool
    | TrRightQuotient of bool
end

module TraceTerm : TraceTermType = struct
  include Term

  type Sort.t += STrace of bool (* true: finite, false: infinite *)

  type sym +=
    | TrEpsilon
    | TrSymbol of string
    | TrConcat of bool (* the first argument must be finite *)
    | TrLeftQuotient of bool (* the first argument must be finite *)
    | TrRightQuotient of bool (* the first argument must be finite *)

  (** Sorts *)

  let sort_of_sym = function
    | TrEpsilon -> STrace true
    | TrSymbol _ev -> STrace true
    | TrConcat fin -> STrace fin
    | TrLeftQuotient fin -> STrace fin
    | TrRightQuotient fin -> STrace fin
    | _ -> failwith "TraceTerm.sort_of_sym"

  (** Printing *)

  let str_of_sym = function
    | TrEpsilon -> "eps"
    | TrSymbol ev -> ev
    | TrConcat fin -> "concat" ^ if fin then "_fin" else "_inf"
    | TrLeftQuotient _ -> "left_quot"
    | TrRightQuotient _ -> "right_quot"
    | _ -> failwith "TraceTerm.str_of_sym"
end

module type RegexTermType = sig
  include TermType

  type Sort.t += SRegEx

  type sym +=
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

  (** Observation *)

  val is_regex_sort : Sort.t -> bool
end

module RegexTerm : RegexTermType = struct
  include Term

  type Sort.t += SRegEx

  type sym +=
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

  (** Printing *)

  let str_of_sym = function
    | RegEmpty -> "empty"
    | RegFull -> "full"
    | RegAllChar -> "allchar"
    | RegEpsilon -> "eps"
    | RegStr -> "str"
    | RegComplement -> "complement"
    | RegStar -> "star"
    | RegPlus -> "plus"
    | RegOpt -> "opt"
    | RegConcat -> "concat"
    | RegUnion -> "union"
    | RegInter -> "inter"
    | _ -> failwith "RegexTermType.str_of_sym"

  (** Observation *)

  let is_regex_sort = function SRegEx -> true | _ -> false
end

(** IEEE 754 floating point as the SMT-LIB FloatingPoint theory has it: the
    counterpart of [LogicOld.T_fp], symbol for symbol (the conversions below
    are the identity on the data).  The comparisons and classifications are
    symbols of sort [... -> SBool] here, as every predicate symbol of this term
    language is. *)
module type FPTermType = sig
  include TermType

  type Sort.t += SFP of IeeeFloat.fmt

  type sym +=
    | FPNum of IeeeFloat.fmt * Z.t
          (** a literal by its bit pattern, kept normalised
              ([IeeeFloat.normalize]) *)
    | FPOp of IeeeFloat.op * IeeeFloat.fmt
    | FPConv of IeeeFloat.conv
    | FPCmp of IeeeFloat.cmp * IeeeFloat.fmt
    | FPClass of IeeeFloat.cls * IeeeFloat.fmt

  val mk_fpnum : IeeeFloat.fmt -> Z.t -> term
  val is_fp_sort : Sort.t -> bool
end

module FPTerm : FPTermType = struct
  include Term

  type Sort.t += SFP of IeeeFloat.fmt

  type sym +=
    | FPNum of IeeeFloat.fmt * Z.t
    | FPOp of IeeeFloat.op * IeeeFloat.fmt
    | FPConv of IeeeFloat.conv
    | FPCmp of IeeeFloat.cmp * IeeeFloat.fmt
    | FPClass of IeeeFloat.cls * IeeeFloat.fmt

  (** Sorts *)

  let sort_of_sym = function
    | FPNum (f, _) -> SFP f
    | FPOp (op, f) ->
        Sort.mk_fun
          (List.init (IeeeFloat.arity_of_op op + 1) ~f:(fun _ -> SFP f))
    | FPConv c ->
        let sort = function
          | `FP f -> SFP f
          | `Real -> RealTerm.SReal
          | `BV w -> BVTerm.SBV (Some w)
        in
        let a, r = IeeeFloat.conv_sides c in
        Sort.mk_arrow (sort a) (sort r)
    | FPCmp (_, f) -> Sort.mk_fun [ SFP f; SFP f; BoolTerm.SBool ]
    | FPClass (_, f) -> Sort.mk_arrow (SFP f) BoolTerm.SBool
    | _ -> failwith "FPTerm.sort_of_sym"

  (** Printing *)

  let str_of_sym = function
    | FPNum (f, bits) -> IeeeFloat.str_of_literal f bits
    | FPOp (op, f) -> IeeeFloat.str_of_op_sym op f
    | FPConv c -> IeeeFloat.str_of_conv_sym c
    | FPCmp (c, f) -> IeeeFloat.str_of_cmp_sym c f
    | FPClass (c, f) -> IeeeFloat.str_of_cls_sym c f
    | _ -> failwith "FPTerm.str_of_sym"

  (** Construction *)

  let mk_fpnum f bits = mk_con (FPNum (f, IeeeFloat.normalize f bits))

  (** Observation *)

  let is_fp_sort = function SFP _ -> true | _ -> false
end

module type ExtTermType = sig
  include BoolTermType
  include IRBTermType
  include TupleTermType
  include RefTermType
  include DatatypeTermType
  include ArrayTermType
  include SeqTermType
  include StringTermType
  include TraceTermType
  include RegexTermType
  include FPTermType

  type sym +=
    | Leq
    | Geq
    | Lt
    | Gt
    | PDiv
    | NotPDiv
    | RLeq
    | RGeq
    | RLt
    | RGt
    | IsInt
    | IsTuple of Sort.t list
    | NotIsTuple of Sort.t list
    | IsCons of string * Datatype.t
    | NotIsCons of string * Datatype.t
    | IsPrefix of bool
    | NotIsPrefix of bool
    | TrInRegExp of bool * string Grammar.RegWordExp.t
    | NotTrInRegExp of bool * string Grammar.RegWordExp.t
    | StrInRegExp
    | NotStrInRegExp

  val mk_dummy : Sort.t -> term

  (** Construction *)

  val mk_leq : unit -> term
  val mk_geq : unit -> term
  val mk_lt : unit -> term
  val mk_gt : unit -> term
  val mk_rleq : unit -> term
  val mk_rlt : unit -> term
  val mk_pdiv : unit -> term
  val mk_isint : unit -> term
  val mk_int_ite : unit -> term
  val mk_real_ite : unit -> term
  val mk_int_eq : unit -> term
  val mk_real_eq : unit -> term
  val mk_int_neq : unit -> term
  val mk_real_neq : unit -> term
  val mk_is_cons : string -> Datatype.t -> term
  val leq_of : term -> term -> term
  val geq_of : term -> term -> term
  val lt_of : term -> term -> term
  val gt_of : term -> term -> term
  val random_term_of : int -> Sort.t -> term

  (** Models *)

  val remove_dontcare_elem : model_elem -> term_bind
  val remove_dontcare : model -> term_bind list
  val svs_of_sym : sym -> Ident.svar_set

  val sort_reaches_svar : (Ident.svar -> bool) -> Sort.t -> bool

  val sym_may_reach_svar : sort_reaches:(Sort.t -> bool) -> sym -> bool

  val term_may_reach_svar :
    sort_reaches:(Sort.t -> bool) ->
    sym_reaches:(sym -> bool) ->
    free_var_reaches:(Ident.tvar -> bool) ->
    term ->
    bool

  (** Observation*)

  val svs_of_sort : Sort.t -> Ident.svar_set
  val sort_of : sort_env_map -> term -> Sort.t

  val head_sort_of : sort_env_map -> term -> Sort.t
  (** [head_sort_of] is [sort_of] read off the spine
      ([Term.open_head_sort_of]): the same sort wherever [sort_of] gives one. *)
  val of_old_sort : LogicOld.Sort.t -> Sort.t
  val of_old_sort_list : LogicOld.Sort.t list -> Sort.t list

  (** Conversion *)

  val of_old_sort_bind : Ident.tvar * LogicOld.Sort.t -> sort_bind
  val of_old_sort_env : LogicOld.sort_env_list -> sort_env_list
  val to_old_sort : Sort.t -> LogicOld.Sort.t

  val with_shared_datatype_conversion : (unit -> 'a) -> 'a

  val share_term_conversion : bool Atomic.t
  (** when set, [with_shared_term_conversion] opens a scope; otherwise it only
      runs its argument *)

  val share_term_conversion_terms : bool Atomic.t
  (** when set too, a scope also remembers term images, in both directions,
      and [to_old] remembers an image only when computing it drew no fresh
      name: the conversions then give, inside a scope, the values and the
      fresh-name draws they give outside one *)

  val with_term_conversion_policy :
    formulas:bool -> terms:bool -> (unit -> 'a) -> 'a

  val term_conversion_formulas_enabled : unit -> bool
  val term_conversion_terms_enabled : unit -> bool

  val with_exact_term_conversion : (unit -> 'a) -> 'a
  (** [with_exact_term_conversion f] runs [f] in a scope of
      [with_shared_term_conversion] that behaves as under
      [share_term_conversion_terms] whatever the two switches say (inside an
      open scope it only runs [f]): every conversion gives the value and the
      fresh-name draws it gives outside a scope, more shared *)

  val with_shared_term_conversion : (unit -> 'a) -> 'a
  (** [with_shared_term_conversion f] runs [f] with tables, local to this
      domain and dropped when [f] returns or raises, in which [of_old_formula]
      remembers the image of every formula node it converts and [to_old_fml]
      the image of every formula-position subterm, both by physical identity;
      a node met again (physically the same value) gets the image computed the
      first time, so a set of formulas that share subformulas converts to a
      set that shares their images, at the cost of the shared part once.  The
      image is the one a conversion outside the scope gives (equal values,
      possibly more shared).  Opens a datatype scope as well. *)
  (** [with_shared_datatype_conversion f] runs [f] with the datatype tables of
      [of_old_sort] and [to_old_sort] shared across every conversion [f]
      makes in this domain, so a datatype value met again is not converted
      again; the tables are dropped when [f] returns or raises. *)

  val without_shared_term_conversion : (unit -> 'a) -> 'a
  (** [without_shared_term_conversion f] runs [f] with this domain's scope of
      [with_shared_term_conversion] closed (the datatype scope stays open) and
      reopens it afterwards, its tables as they were.  The conversions give
      inside [f] the values and draws they give in the scope (its tables
      change only sharing), and nothing converted during [f] is kept alive by
      the tables. *)

  val to_old_sort_bind : sort_bind -> Ident.tvar * LogicOld.Sort.t
  val of_old_term : LogicOld.Term.t -> term
  val of_old_atom : LogicOld.Atom.t -> term
  val of_old_formula : LogicOld.Formula.t -> term
  val of_old : LogicOld.sort_env_map * LogicOld.Formula.t -> sort_env_map * term

  val sort_opt_equal : Sort.t option -> Sort.t option -> bool
  (** Whether a cached [to_old] conversion may be reused for a variable of
      these sorts: [true] only for two absent sorts or two structurally equal
      ones, [false] whenever the comparison cannot decide (a sort extension
      holding a closure or an abstract value), so a [true] never merges two
      different sorts. Never raises [Invalid_argument]. *)

  val to_old_term :
    sort_env_map -> sort_env_map -> term -> term list -> LogicOld.Term.t

  val to_old_trm : sort_env_map -> sort_env_map -> term -> LogicOld.Term.t

  val to_old_atom :
    sort_env_map -> sort_env_map -> term -> term list -> LogicOld.Atom.t

  val to_old_atm : sort_env_map -> sort_env_map -> term -> LogicOld.Atom.t

  val to_old_formula :
    sort_env_map -> sort_env_map -> term -> term list -> LogicOld.Formula.t

  val to_old_fml : sort_env_map -> sort_env_map -> term -> LogicOld.Formula.t

  val sort_senv_of : sort_env_map -> sort_env_map -> sort_env_map
  (** the environment the conversion reads a subterm's sort in: the unknowns'
      and the ordinary variables' environments merged, which fails with
      [Failure "force_merge"] on a name bound at two sorts, and the defined
      functions' sorts that neither shadows; equal to [sort_senv_of_rebuilt]
      binding for binding, from caches kept per domain *)

  val sort_senv_of_rebuilt : sort_env_map -> sort_env_map -> sort_env_map

  val to_old_subst :
    sort_env_map -> sort_env_map -> term_subst_map -> LogicOld.TermSubst.t

  val str_of_formula : sort_env_map -> sort_env_map -> term -> string

  (** Printing *)

  val str_of_term : sort_env_map -> sort_env_map -> term -> string
  val simplify_formula : sort_env_map -> sort_env_map -> term -> term

  (** Transformation *)

  val simplify_term : sort_env_map -> sort_env_map -> term -> term
end

module ExtTerm :
  ExtTermType
    with type dt := Datatype.t
     and type dtcons := Datatype.cons
     and type dtsel := Datatype.sel
     and type flag := Datatype.flag = struct
  include BoolTerm
  include IRBTerm
  include TupleTerm
  include RefTerm
  include DatatypeTerm
  include ArrayTerm
  include SeqTerm
  include StringTerm
  include TraceTerm
  include RegexTerm
  include FPTerm

  type sym +=
    | Leq
    | Geq
    | Lt
    | Gt
    | PDiv
    | NotPDiv
    | RLeq
    | RGeq
    | RLt
    | RGt
    | BVLeq of size * signed
    | BVGeq of size * signed
    | BVLt of size * signed
    | BVGt of size * signed
    | IsInt
    | IsTuple of Sort.t list
    | NotIsTuple of Sort.t list
    | IsCons of string * Datatype.t
    | NotIsCons of string * Datatype.t
    | IsPrefix of bool
    | NotIsPrefix of bool
    | TrInRegExp of bool * string Grammar.RegWordExp.t
    | NotTrInRegExp of bool * string Grammar.RegWordExp.t
    | StrInRegExp
    | NotStrInRegExp

  (** Sorts *)

  let iib = Sort.mk_arrow SInt @@ Sort.mk_arrow SInt SBool
  let rrb = Sort.mk_arrow SReal @@ Sort.mk_arrow SReal SBool
  let rb = Sort.mk_arrow SReal SBool

  let sym_sort_map =
    Map.force_merge (Map.force_merge IRBTerm.sym_sort_map BoolTerm.sym_sort_map)
    @@ Map.Poly.of_alist_exn
         [
           (Leq, iib);
           (Geq, iib);
           (Lt, iib);
           (Gt, iib);
           (PDiv, iib);
           (NotPDiv, iib);
           (RLeq, rrb);
           (RGeq, rrb);
           (RLt, rrb);
           (RGt, rrb);
           (IsInt, rb);
         ]

  let sort_of_sym = function
    | (FPNum _ | FPOp _ | FPConv _ | FPCmp _ | FPClass _) as sym ->
        FPTerm.sort_of_sym sym
    | BVLeq (size, _signed)
    | BVGeq (size, _signed)
    | BVLt (size, _signed)
    | BVGt (size, _signed) ->
        Sort.mk_arrow (SBV size) @@ Sort.mk_arrow (SBV size) SBool
    | IsTuple sorts | NotIsTuple sorts ->
        Sort.mk_arrow (TupleTerm.STuple sorts) BoolTerm.SBool
    | IsCons (_, dt) | NotIsCons (_, dt) ->
        Sort.mk_arrow (DatatypeTerm.SDT dt) BoolTerm.SBool
    | IsPrefix fin | NotIsPrefix fin ->
        Sort.mk_fun
          [ TraceTerm.STrace true; TraceTerm.STrace fin; BoolTerm.SBool ]
    | TrInRegExp (fin, _regexp) | NotTrInRegExp (fin, _regexp) ->
        Sort.mk_arrow (TraceTerm.STrace fin) BoolTerm.SBool
    | sym -> (
        try Map.Poly.find_exn sym_sort_map sym
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try BoolTerm.sort_of_sym sym
          with exn_ when not (Common.Timer.is_async exn_) -> (
            try IRBTerm.sort_of_sym sym
            with exn_ when not (Common.Timer.is_async exn_) -> (
              try TupleTerm.sort_of_sym sym
              with exn_ when not (Common.Timer.is_async exn_) -> (
                try DatatypeTerm.sort_of_sym sym
                with exn_ when not (Common.Timer.is_async exn_) -> (
                  try ArrayTerm.sort_of_sym sym
                  with exn_ when not (Common.Timer.is_async exn_) -> (
                    try SeqTerm.sort_of_sym sym
                    with exn_ when not (Common.Timer.is_async exn_) -> (
                      try StringTerm.sort_of_sym sym
                      with exn_ when not (Common.Timer.is_async exn_) -> (
                        try TraceTerm.sort_of_sym sym
                        with exn_ when not (Common.Timer.is_async exn_) -> (
                          try RegexTerm.sort_of_sym sym
                          with exn_ when not (Common.Timer.is_async exn_) ->
                            failwith "ExtTerm.sort_of_sym"))))))))))

  let rec svs_of_sort = function
    | Sort.SVar svar -> Set.Poly.singleton svar
    | Sort.SArrow (s, c) -> Set.union (svs_of_sort s) (svs_of_triple c)
    | Sort.SForAll (svar, s1) -> Set.remove (svs_of_sort s1) svar
    | SBool | SInt | SReal | SBV _ | SFP _ | SString | STrace _ | SRegEx ->
        Set.Poly.empty
    | SArray (s1, s2) ->
        Set.Poly.union_list @@ List.map [ s1; s2 ] ~f:svs_of_sort
    | SSeq se -> svs_of_sort se
    | STuple sorts -> Set.Poly.union_list @@ List.map sorts ~f:svs_of_sort
    | SDT dt ->
        Set.Poly.union_list @@ List.map (Datatype.params_of dt) ~f:svs_of_sort
    | SUS (_, sorts) -> Set.Poly.union_list @@ List.map sorts ~f:svs_of_sort
    | SRef sort -> svs_of_sort sort
    | _ -> failwith "[ExtTerm.svs_of_sort] unknown sort"

  and svs_of_cont = function
    | Sort.(EVar _ | Pure) -> Set.Poly.empty
    | Sort.Eff (c1, c2) -> Set.union (svs_of_triple c1) (svs_of_triple c2)
    | _ -> failwith "[svs_of_cont]"

  and svs_of_opsig = function
    | Sort.OpSig (opmap, _) ->
        Set.Poly.union_list @@ List.map ~f:snd @@ ALMap.map opmap ~f:svs_of_sort
    | _ -> failwith "[svs_of_opsig]"

  and svs_of_triple c =
    Set.Poly.union_list
      [ svs_of_opsig c.op_sig; svs_of_sort c.val_type; svs_of_cont c.cont_eff ]

  let rec subst_sorts_cont (svar, sort) = function
    | Sort.(EVar _ | Pure) as e -> e
    | Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff
          (subst_sorts_triple (svar, sort) c1)
          (subst_sorts_triple (svar, sort) c2)
    | _ -> failwith "[subst_sorts_cont]"

  and subst_sorts_sort (svar, sort) = function
    | Sort.SVar v when Stdlib.(v = svar) -> sort
    | Sort.SArrow (s, c) ->
        Sort.SArrow
          (subst_sorts_sort (svar, sort) s, subst_sorts_triple (svar, sort) c)
    | Sort.SForAll (svar', s1) ->
        if Stdlib.(svar' = svar) then Sort.SForAll (svar', s1)
        else Sort.SForAll (svar', subst_sorts_sort (svar, sort) s1)
    | (SBool | SInt | SReal | SBV _ | SFP _ | SString | STrace _ | SRegEx) as sort ->
        sort
    | SArray (s1, s2) ->
        SArray
          (subst_sorts_sort (svar, sort) s1, subst_sorts_sort (svar, sort) s2)
    | STuple sorts -> STuple (List.map ~f:(subst_sorts_sort (svar, sort)) sorts)
    | SDT t ->
        SDT
          (Datatype.update_dt t
          @@ Datatype.subst_sorts subst_sorts_sort (svar, sort)
               (Datatype.dt_of t))
    | SUS (name, sorts) ->
        SUS (name, List.map ~f:(subst_sorts_sort (svar, sort)) sorts)
    | SRef s -> SRef (subst_sorts_sort (svar, sort) s)
    | _ -> sort (*failwith "[subst_sorts_sort]"*)

  and subst_sorts_opsig (svar, sort) = function
    | Sort.OpSig (opmap, r) ->
        Sort.OpSig (ALMap.map opmap ~f:(subst_sorts_sort (svar, sort)), r)
    | _ -> failwith "[subst_sorts_opsig]"

  and subst_sorts_triple (svar, sort) c =
    {
      op_sig = subst_sorts_opsig (svar, sort) c.op_sig;
      val_type = subst_sorts_sort (svar, sort) c.val_type;
      cont_eff = subst_sorts_cont (svar, sort) c.cont_eff;
    }

  let svs_of_sym sym = svs_of_sort @@ sort_of_sym sym
  let arity_of_sym = Term.open_arity_of_sym sort_of_sym
  let sort_of = Term.open_sort_of sort_of_sym subst_sorts_sort
  let head_sort_of = Term.open_head_sort_of sort_of_sym subst_sorts_sort

  (** Printing *)

  (* defined before [str_of_sym], which prints the sorts of [IsTuple] and
     [NotIsTuple]: a later definition would leave the stub of the generic term
     module, which raises, in scope there *)
  let rec str_of_sort_theory = function
    | Sort.SVar (Ident.Svar svar) -> sprintf "'%s" svar
    | Sort.SArrow (s, c) ->
        sprintf "%s -> %s%s%s"
          ((if Sort.is_arrow s || ArrayTerm.is_array_sort s then String.paren
            else Fn.id)
          @@ str_of_sort_theory s)
          (if Sort.is_empty_opsig c.op_sig then "" else "_ |> ")
          (str_of_sort_theory c.val_type)
          (if Sort.is_pure c.cont_eff then "" else " / _")
    | Sort.SForAll (Ident.Svar v, s) ->
        String.paren @@ sprintf "forall %s. %s" v (str_of_sort_theory s)
    | SBool -> "bool"
    | SInt -> "int"
    | SReal -> "real"
    | SBV size -> sprintf "bv%s" (BVTerm.str_of_size size)
    | SFP f -> IeeeFloat.str_of_fmt f
    | SString -> "string"
    | STrace true -> "fin_trace"
    | STrace false -> "inf_trace"
    | SRegEx -> "regex"
    | SSeq se -> sprintf "seq(%s)" (str_of_sort_theory se)
    | SArray (s1, s2) ->
        sprintf "%s ->> %s"
          ((if Sort.is_arrow s1 || ArrayTerm.is_array_sort s1 then String.paren
            else Fn.id)
          @@ str_of_sort_theory s1)
          (str_of_sort_theory s2)
    | STuple sorts ->
        String.paren
        @@ String.concat_map_list ~sep:" * " sorts ~f:str_of_sort_theory
    | SDT dt -> Datatype.full_name_of str_of_sort_theory dt
    | SUS (name, params) ->
        if List.is_empty params then name
        else
          sprintf "%s %s"
            (String.paren
            @@ String.concat_map_list ~sep:", " params ~f:str_of_sort_theory)
            name
    | SRef sort -> sprintf "%s ref" (String.paren @@ str_of_sort_theory sort)
    | _ -> failwith "[ExtTerm.str_of_sort_theory] unknown sort"

  let str_of_sort = (*open_str_of_sort*) str_of_sort_theory

  let str_of_sym = function
    | (FPNum _ | FPOp _ | FPConv _ | FPCmp _ | FPClass _) as sym ->
        FPTerm.str_of_sym sym
    | Leq -> "Leq"
    | Geq -> "Geq"
    | Lt -> "Lt"
    | Gt -> "Gt"
    | PDiv -> "PDiv"
    | NotPDiv -> "NotPDiv"
    | RLeq -> "RLeq"
    | RGeq -> "RGeq"
    | RLt -> "RLt"
    | RGt -> "RGt"
    | BVLeq _ -> "BVLeq"
    | BVGeq _ -> "BVGeq"
    | BVLt _ -> "BVLt"
    | BVGt _ -> "BVGt"
    | IsInt -> "IsInt"
    | IsTuple sorts ->
        sprintf "is_tuple(%s)"
          (String.concat_map_list ~sep:" * " sorts ~f:str_of_sort)
    | NotIsTuple sorts ->
        sprintf "is_not_tuple(%s)"
          (String.concat_map_list ~sep:" * " sorts ~f:str_of_sort)
    | IsCons (name, _) -> sprintf "is_%s" name
    | NotIsCons (name, _) -> sprintf "is_not_%s" name
    | IsPrefix _fin -> "is_prefix"
    | NotIsPrefix _fin -> "not is_prefix"
    | TrInRegExp (_fin, regexp) ->
        sprintf "in [%s]" @@ Grammar.RegWordExp.str_of Fn.id regexp
    | NotTrInRegExp (_fin, regexp) ->
        sprintf "not in [%s]" @@ Grammar.RegWordExp.str_of Fn.id regexp
    | StrInRegExp -> sprintf "str_in_regex"
    | NotStrInRegExp -> sprintf "not str_in_regex"
    | sym -> (
        try BoolTerm.str_of_sym sym
        with exn_ when not (Common.Timer.is_async exn_) -> (
          try IRBTerm.str_of_sym sym
          with exn_ when not (Common.Timer.is_async exn_) -> (
            try TupleTerm.str_of_sym sym
            with exn_ when not (Common.Timer.is_async exn_) -> (
              try DatatypeTerm.str_of_sym sym
              with exn_ when not (Common.Timer.is_async exn_) -> (
                try ArrayTerm.str_of_sym sym
                with exn_ when not (Common.Timer.is_async exn_) -> (
                  try SeqTerm.str_of_sym sym
                  with exn_ when not (Common.Timer.is_async exn_) -> (
                    try StringTerm.str_of_sym sym
                    with exn_ when not (Common.Timer.is_async exn_) -> (
                      try TraceTerm.str_of_sym sym
                      with exn_ when not (Common.Timer.is_async exn_) -> (
                        try RegexTerm.str_of_sym sym
                        with exn_ when not (Common.Timer.is_async exn_) ->
                          failwith "[ExtTerm.str_of_sym]")))))))))

  let str_of_termlit = function
    | BoolLit true -> "true"
    | BoolLit false -> "false"
    | IntLit n -> Z.to_string n
    | RealLit r -> Q.to_string r
    | _ -> assert false

  let str_of = open_str_of str_of_sort str_of_sym

  (** Evaluation *)

  let is_termlit = function
    | BoolTerm.BoolLit _ | IntTerm.IntLit _ | RealTerm.RealLit _ -> true
    | _ -> false

  let of_termlit lit =
    if BoolTerm.is_termlit lit then BoolTerm.of_termlit lit
    else if IntTerm.is_termlit lit then IntTerm.of_termlit lit
    else if RealTerm.is_termlit lit then RealTerm.of_termlit lit
    else assert false

  let assert_sort_check_of_theory sort lit =
    match (sort, lit) with
    | SBool, BoolLit _ -> ()
    | SInt, IntLit _ -> ()
    | SReal, RealLit _ -> ()
    | _ -> assert false

  let assert_sort_check = open_assert_sort_check assert_sort_check_of_theory

  let eval_sym = function
    | Leq ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(x <= y)
                | _ -> assert false)
          | _ -> assert false)
    | Geq ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(x >= y)
                | _ -> assert false)
          | _ -> assert false)
    | Lt ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(x < y)
                | _ -> assert false)
          | _ -> assert false)
    | Gt ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(x > y)
                | _ -> assert false)
          | _ -> assert false)
    | PDiv ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(Z.(erem x y) = Z.zero)
                | _ -> assert false)
          | _ -> assert false)
    | NotPDiv ->
        FunLit
          (function
          | IntLit x ->
              FunLit
                (function
                | IntLit y -> BoolLit Z.Compare.(Z.(erem x y) <> Z.zero)
                | _ -> assert false)
          | _ -> assert false)
    | RLeq ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> BoolLit Q.(x <= y) | _ -> assert false)
          | _ -> assert false)
    | RGeq ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> BoolLit Q.(x >= y) | _ -> assert false)
          | _ -> assert false)
    | RLt ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> BoolLit Q.(x < y) | _ -> assert false)
          | _ -> assert false)
    | RGt ->
        FunLit
          (function
          | RealLit x ->
              FunLit
                (function RealLit y -> BoolLit Q.(x > y) | _ -> assert false)
          | _ -> assert false)
    | IsInt ->
        FunLit
          (function
          | RealLit x -> BoolLit Z.Compare.(Z.(Q.num x mod Q.den x) = Z.zero)
          | _ -> assert false)
    | sym ->
        if Map.Poly.mem BoolTerm.sym_sort_map sym then BoolTerm.eval_sym sym
        else if Map.Poly.mem IRBTerm.sym_sort_map sym then IRBTerm.eval_sym sym
        else assert false

  let eval = open_eval eval_sym of_termlit

  (** Construction *)

  let mk_leq () = mk_con Leq
  let mk_geq () = mk_con Geq
  let mk_lt () = mk_con Lt
  let mk_gt () = mk_con Gt
  let mk_pdiv () = mk_con PDiv
  let mk_not_pdiv () = mk_con NotPDiv
  let mk_rleq () = mk_con RLeq
  let mk_rgeq () = mk_con RGeq
  let mk_rlt () = mk_con RLt
  let mk_rgt () = mk_con RGt
  let mk_bvleq ~size ~signed = mk_con (BVLeq (size, signed))
  let mk_bvgeq ~size ~signed = mk_con (BVGeq (size, signed))
  let mk_bvlt ~size ~signed = mk_con (BVLt (size, signed))
  let mk_bvgt ~size ~signed = mk_con (BVGt (size, signed))
  let mk_isint () = mk_con IsInt
  let mk_int_ite () = mk_ite SInt
  let mk_real_ite () = mk_ite SReal
  let mk_int_eq () = mk_eq SInt
  let mk_real_eq () = mk_eq SReal
  let mk_int_neq () = mk_neq SInt
  let mk_real_neq () = mk_neq SReal
  let mk_is_tuple sorts = mk_con (IsTuple sorts)
  let mk_is_not_tuple sorts = mk_con (NotIsTuple sorts)
  let mk_is_cons name dt = mk_con (IsCons (name, dt))
  let mk_is_not_cons name dt = mk_con (NotIsCons (name, dt))
  let leq_of t1 t2 = mk_apps (mk_leq ()) [ t1; t2 ]
  let geq_of t1 t2 = mk_apps (mk_geq ()) [ t1; t2 ]
  let lt_of t1 t2 = mk_apps (mk_lt ()) [ t1; t2 ]
  let gt_of t1 t2 = mk_apps (mk_gt ()) [ t1; t2 ]

  (** Conversion *)

  (* Old datatype values keyed by structure, not by physical identity: type
     inference instantiates a parametric datatype afresh at every occurrence,
     so an input's formulas hold many physically distinct but equal copies of
     one instance, and a table that tells them apart converts each copy again
     and keeps them all in one bucket of their common name, which a shared
     scope then walks at every lookup.  [Stdlib.compare] skips the physically
     shared parts of two copies, which is most of them; the hash reads a
     bounded prefix of the value, so equal values hash alike and a lookup
     costs no walk of the whole datatype. *)
  module OldDtPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = LogicOld.Datatype.t

    let equal dt1 dt2 = phys_equal dt1 dt2 || Stdlib.compare dt1 dt2 = 0
    let hash (t : LogicOld.Datatype.t) = Stdlib.Hashtbl.hash t
  end)

  (* The sort conversion carries a table from each datatype value already
     converted to its image, created at the first datatype met and local to
     one top-level call.  A datatype value holds every selector's sort, and
     such a sort holds the datatype it returns, so the datatypes of an input
     form a graph whose values are shared; converting each occurrence afresh
     unfolds that graph into a tree, exponential in its depth when datatypes
     refer to each other with fan-out (a front end's monomorphised wrappers
     nested a few levels deep), and on an input with a few hundred such
     datatypes the unfolded copies exhausted memory.  With the table each
     shared value is converted once per call and its image is shared the
     same way.  The result is the same value either way: the conversion is a
     function of its argument, so a remembered image equals a recomputed
     one. *)
  (* New datatype values keyed by structure, the reverse of the table
     [of_old_sort_in] keeps and for the same reasons: a sort computed from a
     selector or a constructor builds a fresh copy of its datatype, so one
     formula holds many physically distinct copies of one instance, and a
     physical table shared across a whole problem kept them all in the bucket
     of their common name. *)
  module NewDtPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = Datatype.t

    let equal dt1 dt2 = phys_equal dt1 dt2 || Stdlib.compare dt1 dt2 = 0
    let hash (t : Datatype.t) = Stdlib.Hashtbl.hash t
  end)

  (* [sort_reaches_svar keys s] is [true] when a sort variable satisfying
     [keys] occurs in [s], datatype declarations included: every member of a
     datatype's group, its parameters, every selector's sort, an alias's sort,
     and the datatypes those contain, each datatype value visited once
     (structurally equal copies count as one).  It over-approximates: a
     variable bound by [SForAll] counts, and a sort constructor this walk
     does not know answers [true].  So [false] licenses reading a
     substitution of those variables as the identity on [s]. *)
  let sort_reaches_svar keys root =
    let visited = NewDtPhysTbl.create 16 in
    let exception Found in
    let rec sort = function
      | Sort.SVar svar -> if keys svar then raise Found
      | Sort.SArrow (s, c) ->
          sort s;
          triple c
      | Sort.SForAll (_, s) -> sort s
      | SBool | SInt | SReal | SBV _ | SFP _ | SString | STrace _ | SRegEx -> ()
      | SArray (s1, s2) ->
          sort s1;
          sort s2
      | SSeq se -> sort se
      | STuple sorts -> List.iter sorts ~f:sort
      | SDT dt -> datatype dt
      | SUS (_, args) -> List.iter args ~f:sort
      | SRef s -> sort s
      | _ -> raise Found
    and triple (c : Sort.c) =
      (match c.op_sig with
      | Sort.OpSig (opmap, _) -> List.iter opmap ~f:(fun (_, s) -> sort s)
      | _ -> raise Found);
      sort c.val_type;
      match c.cont_eff with
      | Sort.Eff (c1, c2) ->
          triple c1;
          triple c2
      | Sort.(EVar _ | Pure) -> ()
      | _ -> raise Found
    and datatype (t : Datatype.t) =
      if not (NewDtPhysTbl.mem visited t) then (
        NewDtPhysTbl.add visited t ();
        (match t.flag with Datatype.Alias s -> sort s | _ -> ());
        List.iter t.dts ~f:(fun (d : Datatype.dt) ->
            List.iter d.params ~f:sort;
            List.iter d.conses ~f:(fun (cons : Datatype.cons) ->
                List.iter cons.sels ~f:(function
                  | Datatype.Sel (_, s) -> sort s
                  | Datatype.InSel (_, _, args) -> List.iter args ~f:sort))))
    in
    try
      sort root;
      false
    with Found -> true

  (* [sym_may_reach_svar ~sort_reaches sym]: [sort_reaches] of the symbol's
     sort as [sort_of_sym] gives it, and [true] for a symbol it cannot type *)
  let sym_may_reach_svar ~sort_reaches sym =
    match sort_of_sym sym with
    | s -> sort_reaches s
    | exception exn_ when not (Common.Timer.is_async exn_) -> true

  (* [term_may_reach_svar ~sort_reaches ~sym_reaches ~free_var_reaches t]
     over-approximates whether a sort that [sort_reaches] holds of occurs in
     [t]: in a binder's or a [let]'s sort, a type application's sort, a symbol
     ([sym_reaches], which is to be [sym_may_reach_svar] or a memo of it), or,
     for a variable not bound inside [t], whatever [free_var_reaches] says of
     it.  A type abstraction counts as reaching.  So [false] means no sort the
     term mentions, nor any free variable's, reaches one. *)
  let term_may_reach_svar ~sort_reaches ~sym_reaches ~free_var_reaches term =
    let rec aux bound = function
      | Var (x, _) -> (not (Set.mem bound x)) && free_var_reaches x
      | Con (sym, _) -> sym_reaches sym
      | App (t1, t2, _) -> aux bound t1 || aux bound t2
      | Bin (_, x, s, t, _) -> sort_reaches s || aux (Set.add bound x) t
      | Let (x, s, d, b, _) ->
          sort_reaches s || aux bound d || aux (Set.add bound x) b
      | TyApp (t, s, _) -> sort_reaches s || aux bound t
      | TyLam _ -> true
    in
    aux Set.Poly.empty term

  (* A scope in which the sort conversions in both directions share their
     datatype tables across calls: a formula mentions the same datatype sort
     at every variable and every constructor it holds, and without a shared
     table each occurrence converted the whole graph of datatypes it reaches
     again.  The tables live in domain-local storage for the dynamic extent of
     one [with_shared_datatype_conversion] and are dropped when it returns or
     raises, so nothing outlives the call that asked for it and two domains
     never share one; a nested scope reuses the enclosing tables.  Sharing
     changes no result, since each conversion is a function of its argument
     and datatype values are immutable. *)
  (* Each direction's datatype memo is two tables in front of one another: the
     image of a datatype value by its address, then by its structure.  The
     structural table alone answers a lookup with a hash of the value's prefix
     and a structural comparison against the entries of its bucket, and the
     instances of one parametric datatype share a prefix, so on inputs whose
     formulas mention a few large datatypes at every variable, constructor and
     selector those comparisons were the largest single cost of the
     conversions between the two term representations.  Most lookups ask about
     a value already asked about (the same physical datatype in the sort of
     every variable of one formula), which the address table answers with no
     comparison.  The address table only ever holds the image the structural
     table gave or computed for that key, so it returns the value the
     structural table would; a missed address (a young value moved by the
     collector, a fresh copy) falls through to the structural table.  It keeps
     the copies it was asked about alive for the scope, as the term tables
     do. *)
  module OldDtAddrTbl = Stdlib.Hashtbl.Make (struct
    type t = LogicOld.Datatype.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  module NewDtAddrTbl = Stdlib.Hashtbl.Make (struct
    type t = Datatype.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  type old_dt_memo = {
    old_by_value : Datatype.t OldDtPhysTbl.t;
    old_by_addr : Datatype.t OldDtAddrTbl.t;
  }

  type new_dt_memo = {
    new_by_value : LogicOld.Datatype.t NewDtPhysTbl.t;
    new_by_addr : LogicOld.Datatype.t NewDtAddrTbl.t;
  }

  let create_old_dt_memo n =
    { old_by_value = OldDtPhysTbl.create n; old_by_addr = OldDtAddrTbl.create n }

  let create_new_dt_memo n =
    { new_by_value = NewDtPhysTbl.create n; new_by_addr = NewDtAddrTbl.create n }

  (* [old_dt_memo_find memo dt ~compute] is the image of [dt] in [memo],
     computed by [compute] and remembered when neither table has it.
     Assumes [compute ()] is the conversion of [dt], a function of [dt]'s
     structure.  Guarantees a value equal to [compute ()]. *)
  let old_dt_memo_find memo dt ~compute =
    match OldDtAddrTbl.find_opt memo.old_by_addr dt with
    | Some img -> img
    | None ->
        let img =
          match OldDtPhysTbl.find_opt memo.old_by_value dt with
          | Some img -> img
          | None ->
              let img = compute () in
              OldDtPhysTbl.add memo.old_by_value dt img;
              img
        in
        OldDtAddrTbl.add memo.old_by_addr dt img;
        img

  (* the same for the conversion of new datatype values to old ones *)
  let new_dt_memo_find memo dt ~compute =
    match NewDtAddrTbl.find_opt memo.new_by_addr dt with
    | Some img -> img
    | None ->
        let img =
          match NewDtPhysTbl.find_opt memo.new_by_value dt with
          | Some img -> img
          | None ->
              let img = compute () in
              NewDtPhysTbl.add memo.new_by_value dt img;
              img
        in
        NewDtAddrTbl.add memo.new_by_addr dt img;
        img

  type dt_conversion_tables = {
    of_old_tbl : old_dt_memo;
    to_old_tbl : new_dt_memo;
  }

  let dt_conversion_scope : dt_conversion_tables option Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  let with_shared_datatype_conversion f =
    match Domain.DLS.get dt_conversion_scope with
    | Some _ -> f ()
    | None ->
        Domain.DLS.set dt_conversion_scope
          (Some
             {
               of_old_tbl = create_old_dt_memo 64;
               to_old_tbl = create_new_dt_memo 64;
             });
        Exn.protect ~f ~finally:(fun () ->
            Domain.DLS.set dt_conversion_scope None)

  (* Physical tables for the term conversions.  A clausal form that
     multiplies alternatives builds thousands of clauses whose pure parts are
     disjunctions of the same physical subformulas; converting each clause
     separately copied every shared subformula once per clause, so a set that
     took a few megabytes as built took gigabytes after one round trip
     between the two representations, and every later pass walked and copied
     the gigabytes.  Keys are compared by physical identity only: equal but
     distinct values are converted separately (structural comparison would
     walk them, and datatype values inside sorts make that walk costly).  The
     hash is the address ([Common.Ext.Hashtbl.phys_hash]): a structural hash
     spends its budget inside the sorts, so the nodes of a multiplied clausal
     form fell into a few buckets and the conversion spent minutes walking
     them. *)
  module OldFmlPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = LogicOld.Formula.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  module TermPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = term

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  (* [to_old] reads, besides the term, the two sort environments (and the
     process-global dummy and function environments, which no conversion
     changes): an image is reused under another environment only when the
     existential environment is the same value and every variable occurring
     in the term, bound or free, has the same sort, or none, in both universal
     environments.  Comparing the bound ones too is a superset of what the
     conversion reads, so it costs only reuse, never correctness. *)
  type to_old_entry = {
    entry_exi : sort_env_map;
    entry_uni : sort_env_map;
    entry_img : LogicOld.Formula.t;
  }

  (* With this set as well, a scope of [with_shared_term_conversion] also
     remembers the image of every term: [of_old_term] by the old term's
     physical identity, and [to_old_trm] (the conversion of a term in term
     position) by the term's physical identity under the same reuse test as
     the formula entries.  And every image of [to_old] -- formula or term --
     is remembered only when its conversion drew no fresh name (the
     conversion of a beta-redex substitutes, and the substitution renames
     binders), so that a hit skips no draw the conversion outside a scope
     would make.  With it, a conversion inside a scope gives the value one
     outside gives, with the same fresh-name draws; only the sharing differs.
     Why: a clausal product repeats large terms (an argument tuple, a
     datatype value) in many atoms, and the formula entries alone converted
     each repetition again -- 2.3 million old nodes became 50 million. *)
  let share_term_conversion_terms : bool Atomic.t = Atomic.make false

  module OldTermPhysTbl = Stdlib.Hashtbl.Make (struct
    type t = LogicOld.Term.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end)

  type to_old_term_entry = {
    tentry_exi : sort_env_map;
    tentry_uni : sort_env_map;
    tentry_img : LogicOld.Term.t;
  }

  type term_conversion_tables = {
    of_old_fml_tbl : term OldFmlPhysTbl.t;
    to_old_fml_tbl : to_old_entry list TermPhysTbl.t;
    vars_tbl : Ident.tvar Set.Poly.t TermPhysTbl.t;
    of_old_term_tbl : term OldTermPhysTbl.t;
    to_old_term_tbl : to_old_term_entry list TermPhysTbl.t;
    exact_terms : bool;
        (* this scope behaves as under [share_term_conversion_terms] whatever
           that flag says: it was opened by [with_exact_term_conversion] *)
  }

  let share_term_conversion : bool Atomic.t = Atomic.make false

  let term_conversion_policy_key : (bool * bool) option Domain.DLS.key =
    Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

  let with_term_conversion_policy ~formulas ~terms f =
    let previous = Domain.DLS.get term_conversion_policy_key in
    Domain.DLS.set term_conversion_policy_key (Some (formulas, terms));
    Exn.protect ~f ~finally:(fun () ->
        Domain.DLS.set term_conversion_policy_key previous)

  let term_conversion_formulas () =
    match Domain.DLS.get term_conversion_policy_key with
    | Some (enabled, _) -> enabled
    | None -> Atomic.get share_term_conversion

  let term_conversion_terms () =
    match Domain.DLS.get term_conversion_policy_key with
    | Some (_, enabled) -> enabled
    | None -> Atomic.get share_term_conversion_terms

  let term_conversion_formulas_enabled = term_conversion_formulas
  let term_conversion_terms_enabled = term_conversion_terms


  let term_conversion_scope : term_conversion_tables option Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  let with_shared_term_conversion f =
    if not (term_conversion_formulas ()) then f ()
    else
      match Domain.DLS.get term_conversion_scope with
      | Some _ -> f ()
      | None ->
          Domain.DLS.set term_conversion_scope
            (Some
               {
                 of_old_fml_tbl = OldFmlPhysTbl.create 16;
                 to_old_fml_tbl = TermPhysTbl.create 16;
                 vars_tbl = TermPhysTbl.create 16;
                 of_old_term_tbl = OldTermPhysTbl.create 16;
                 to_old_term_tbl = TermPhysTbl.create 16;
                 exact_terms = false;
               });
          Exn.protect
            ~f:(fun () -> with_shared_datatype_conversion f)
            ~finally:(fun () -> Domain.DLS.set term_conversion_scope None)

  let without_shared_term_conversion f =
    match Domain.DLS.get term_conversion_scope with
    | None -> f ()
    | Some _ as scope ->
        Domain.DLS.set term_conversion_scope None;
        Exn.protect ~f ~finally:(fun () ->
            Domain.DLS.set term_conversion_scope scope)

  (* whether a scope remembers term images and remembers an image only when
     computing it drew no fresh name (the exact discipline) *)
  let terms_shared tbls =
    tbls.exact_terms || term_conversion_terms ()

  (* [with_exact_term_conversion f] runs [f] in a term-conversion scope with
     the exact discipline of [share_term_conversion_terms], whatever the two
     process-global switches say, so that only this caller's conversions are
     shared.  Inside an already open scope it only runs [f], which converts
     as it did before this function existed.
     Contract: every conversion [f] makes gives the value, and draws the
     fresh names, that it gives outside a scope; only physical sharing
     differs (see [share_term_conversion_terms]). *)
  let with_exact_term_conversion f =
    match Domain.DLS.get term_conversion_scope with
    | Some _ -> f ()
    | None ->
        Domain.DLS.set term_conversion_scope
          (Some
             {
               of_old_fml_tbl = OldFmlPhysTbl.create 16;
               to_old_fml_tbl = TermPhysTbl.create 16;
               vars_tbl = TermPhysTbl.create 16;
               of_old_term_tbl = OldTermPhysTbl.create 16;
               to_old_term_tbl = TermPhysTbl.create 16;
               exact_terms = true;
             });
        Exn.protect
          ~f:(fun () -> with_shared_datatype_conversion f)
          ~finally:(fun () -> Domain.DLS.set term_conversion_scope None)

  (* every variable name occurring in [t], bound or free, remembered by
     physical identity at application nodes so that a shared subterm is read
     once *)
  let rec vars_occurring tbls t =
    match t with
    | Var (x, _) -> Set.Poly.singleton x
    | Con _ -> Set.Poly.empty
    | App (t1, t2, _) -> (
        match TermPhysTbl.find_opt tbls.vars_tbl t with
        | Some vs -> vs
        | None ->
            let vs =
              Set.union (vars_occurring tbls t1) (vars_occurring tbls t2)
            in
            TermPhysTbl.add tbls.vars_tbl t vs;
            vs)
    | Bin (_, x, _, t1, _) -> Set.add (vars_occurring tbls t1) x
    | Let (x, _, t1, t2, _) ->
        Set.add
          (Set.union (vars_occurring tbls t1) (vars_occurring tbls t2))
          x
    | TyApp (t1, _, _) | TyLam (_, t1, _) -> vars_occurring tbls t1

  (* Cache reuse requires evidence that the complete sorts agree. Shared sorts
     agree immediately; an extension carrying closures may be uncomparable,
     in which case declining reuse is safe. Catch only comparison's refusal,
     so asynchronous exceptions still propagate. *)
  let sort_opt_equal s1 s2 =
    match (s1, s2) with
    | None, None -> true
    | Some s1, Some s2 ->
        phys_equal s1 s2
        || (try Stdlib.compare s1 s2 = 0 with Invalid_argument _ -> false)
    | _ -> false

  let to_old_reusable_in tbls exi_senv uni_senv term entry_exi entry_uni =
    phys_equal entry_exi exi_senv
    && (phys_equal entry_uni uni_senv
       || Set.for_all (vars_occurring tbls term) ~f:(fun x ->
           sort_opt_equal
             (Map.Poly.find uni_senv x)
             (Map.Poly.find entry_uni x)))

  let to_old_reusable tbls exi_senv uni_senv term entry =
    to_old_reusable_in tbls exi_senv uni_senv term entry.entry_exi
      entry.entry_uni

  (* at most this many environments are kept per term: the entries of one
     key are tried in turn, so the list bounds the cost of a miss *)
  let to_old_entries_per_term = 4

  let rec of_old_cont_in tbl = function
    | LogicOld.Sort.EVar x -> Sort.EVar x
    | LogicOld.Sort.Pure -> Sort.Pure
    | LogicOld.Sort.Eff (c1, c2) ->
        Sort.mk_cont_eff (of_old_triple_in tbl c1) (of_old_triple_in tbl c2)
    | _ -> failwith "[of_old_cont]"

  and of_old_sort_in tbl = function
    | LogicOld.Sort.SVar svar -> Sort.SVar svar
    | LogicOld.Sort.SArrow (s, c) ->
        Sort.SArrow (of_old_sort_in tbl s, of_old_triple_in tbl c)
    | LogicOld.T_bool.SBool -> SBool
    | LogicOld.T_int.SInt -> SInt
    | LogicOld.T_real.SReal -> SReal
    | LogicOld.T_bv.SBV size -> SBV size
    | LogicOld.T_fp.SFP f -> SFP f
    | LogicOld.T_string.SString -> SString
    | LogicOld.T_trace.STrace fin -> STrace fin
    | LogicOld.T_regex.SRegEx -> SRegEx
    | LogicOld.T_array.SArray (s1, s2) ->
        SArray (of_old_sort_in tbl s1, of_old_sort_in tbl s2)
    | LogicOld.T_seq.SSeq se -> SSeq (of_old_sort_in tbl se)
    | LogicOld.T_tuple.STuple sorts ->
        STuple (List.map sorts ~f:(of_old_sort_in tbl))
    | LogicOld.T_dt.SDT dt -> (
        let tbl =
          match (tbl, Domain.DLS.get dt_conversion_scope) with
          | Some tbl, _ -> tbl
          | None, Some scope -> scope.of_old_tbl
          | None, None -> create_old_dt_memo 16
        in
        SDT
          (old_dt_memo_find tbl dt ~compute:(fun () ->
               Datatype.of_old (of_old_sort_in (Some tbl)) dt)))
    | LogicOld.T_dt.SUS (name, args) ->
        SUS (name, List.map args ~f:(of_old_sort_in tbl))
    | LogicOld.T_ref.SRef sort -> SRef (of_old_sort_in tbl sort)
    | sort ->
        failwith @@ "unsupported old sort: " ^ LogicOld.Term.str_of_sort sort

  and of_old_opsig_in tbl = function
    | LogicOld.Sort.OpSig (opmap, rv) ->
        Sort.OpSig (ALMap.map opmap ~f:(of_old_sort_in tbl), rv)
    | _ -> failwith "[of_old_opsig]"

  and of_old_triple_in tbl (c : LogicOld.Sort.c) : Sort.c =
    {
      op_sig = of_old_opsig_in tbl c.op_sig;
      val_type = of_old_sort_in tbl c.val_type;
      cont_eff = of_old_cont_in tbl c.cont_eff;
    }

  let of_old_sort = of_old_sort_in None

  (* the datatype a constructor, selector or tester symbol carries, converted
     through the datatype memo: converting it afresh at every occurrence
     rebuilt the datatype's record, every constructor and every selector sort
     each time.  Equal to [Datatype.of_old of_old_sort] of it, since the
     memo's image of a datatype is that conversion. *)
  let of_old_datatype dt =
    match of_old_sort (LogicOld.T_dt.SDT dt) with
    | SDT dt' -> dt'
    | _ -> assert false

  let of_old_sort_list = List.map ~f:of_old_sort
  let of_old_sort_bind (x, s) = (x, of_old_sort s)
  let of_old_sort_env = List.map ~f:of_old_sort_bind
  let of_unop = function LogicOld.Formula.Not -> mk_not ()

  let of_binop = function
    | LogicOld.Formula.And -> mk_and ()
    | LogicOld.Formula.Or -> mk_or ()
    | LogicOld.Formula.Imply -> mk_imply ()
    | LogicOld.Formula.Iff -> mk_iff ()
    | LogicOld.Formula.Xor -> mk_xor ()

  let rec of_old_fun_sym sym sargs =
    match (sym, sargs) with
    | LogicOld.FVar (x, _, _), _ -> mk_var x
    | LogicOld.T_bool.Formula phi, [] -> of_old_formula phi
    | LogicOld.T_bool.IfThenElse, [ _; sort; _ ] -> mk_ite sort
    | LogicOld.T_int.Int n, [] -> mk_int n
    | LogicOld.T_int.Neg, [ _ ] -> mk_neg ()
    | LogicOld.T_int.Abs, [ _ ] -> mk_abs ()
    | LogicOld.T_int.Add, [ _; _ ] -> mk_add ()
    | LogicOld.T_int.Sub, [ _; _ ] -> mk_sub ()
    | LogicOld.T_int.Mul, [ _; _ ] -> mk_mul ()
    | LogicOld.T_int.Div m, [ _; _ ] -> mk_div m
    | LogicOld.T_int.Rem m, [ _; _ ] -> mk_rem m
    | LogicOld.T_int.Power, [ _; _ ] -> mk_power ()
    | LogicOld.T_int.Case n, _ :: sort :: _ -> mk_case n sort
    | LogicOld.T_real.Real r, [] -> mk_real r
    | LogicOld.T_real.Alge (t, n), [] -> mk_con (Alge (t, n))
    | LogicOld.T_real.RNeg, [ _ ] -> mk_rneg ()
    | LogicOld.T_real.RAbs, [ _ ] -> mk_rabs ()
    | LogicOld.T_real.RAdd, [ _; _ ] -> mk_radd ()
    | LogicOld.T_real.RSub, [ _; _ ] -> mk_rsub ()
    | LogicOld.T_real.RMul, [ _; _ ] -> mk_rmul ()
    | LogicOld.T_real.RDiv, [ _; _ ] -> mk_rdiv ()
    | LogicOld.T_real.RPower, [ _; _ ] -> mk_rpower ()
    | LogicOld.T_bv.BVNum (size, n), [] -> mk_bvnum ~size n
    | LogicOld.T_fp.FPNum (f, bits), [] -> mk_fpnum f bits
    | LogicOld.T_fp.FPOp (op, f), _ -> mk_con (FPOp (op, f))
    | LogicOld.T_fp.FPConv c, [ _ ] -> mk_con (FPConv c)
    | LogicOld.T_bv.BVNot size, [ _ ] -> mk_bvnot ~size
    | LogicOld.T_bv.BVAnd size, [ _; _ ] -> mk_bvand ~size
    | LogicOld.T_bv.BVOr size, [ _; _ ] -> mk_bvor ~size
    | LogicOld.T_bv.BVXor size, [ _; _ ] -> mk_bvxor ~size
    | LogicOld.T_bv.BVNand size, [ _; _ ] -> mk_bvnand ~size
    | LogicOld.T_bv.BVNor size, [ _; _ ] -> mk_bvnor ~size
    | LogicOld.T_bv.BVXnor size, [ _; _ ] -> mk_bvxnor ~size
    | LogicOld.T_bv.BVNeg size, [ _ ] -> mk_bvneg ~size
    | LogicOld.T_bv.BVAdd size, [ _; _ ] -> mk_bvadd ~size
    | LogicOld.T_bv.BVSub size, [ _; _ ] -> mk_bvsub ~size
    | LogicOld.T_bv.BVMul size, [ _; _ ] -> mk_bvmul ~size
    | LogicOld.T_bv.BVDiv (size, signed), [ _; _ ] -> mk_bvdiv ~size ~signed
    | LogicOld.T_bv.BVRem (size, signed), [ _; _ ] -> mk_bvrem ~size ~signed
    | LogicOld.T_bv.BVSMod size, [ _; _ ] -> mk_bvsmod ~size
    | LogicOld.T_bv.BVSHL size, [ _; _ ] -> mk_bvshl ~size
    | LogicOld.T_bv.BVLSHR size, [ _; _ ] -> mk_bvlshr ~size
    | LogicOld.T_bv.BVASHR size, [ _; _ ] -> mk_bvashr ~size
    | LogicOld.T_bv.BVEXTRACT (size, h, l), [ _ ] -> mk_bvextract ~size h l
    | LogicOld.T_bv.BVSEXT (size, ext), [ _ ] -> mk_bvsext ~size ext
    | LogicOld.T_bv.BVZEXT (size, ext), [ _ ] -> mk_bvzext ~size ext
    | LogicOld.T_bv.BVCONCAT (size1, size2), [ _; _ ] ->
        mk_bvconcat ~size1 ~size2
    | LogicOld.T_irb.IntToReal, [ _ ] -> mk_int_to_real ()
    | LogicOld.T_irb.RealToInt, [ _ ] -> mk_real_to_int ()
    | LogicOld.T_irb.IntToBV size, [ _ ] -> mk_int_to_bv ~size
    | LogicOld.T_irb.BVToInt (size, signed), [ _ ] -> mk_bv_to_int ~size ~signed
    (*| LogicOld.T_num.NNeg svar, [_] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.Value (_, svar), [] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NAdd svar, [_; _] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NSub svar, [_; _] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NMul svar, [_; _] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NDiv svar, [_; _] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NRem svar, [_; _] -> failwith "of_old_fun_sym"
      | LogicOld.T_num.NPower svar, [_; _] -> failwith "of_old_fun_sym"
    *)
    | LogicOld.T_string.StrConst str, _ -> mk_con @@ StrConst str
    | LogicOld.T_trace.TrEpsilon, _ -> mk_con TrEpsilon
    | LogicOld.T_trace.TrSymbol ev, _ -> mk_con @@ TrSymbol ev
    | LogicOld.T_trace.TrConcat fin, _ -> mk_con @@ TrConcat fin
    | LogicOld.T_trace.TrLeftQuotient fin, _ -> mk_con @@ TrLeftQuotient fin
    | LogicOld.T_trace.TrRightQuotient fin, _ -> mk_con @@ TrRightQuotient fin
    | LogicOld.T_regex.RegEmpty, _ -> mk_con RegEmpty
    | LogicOld.T_regex.RegFull, _ -> mk_con RegFull
    | LogicOld.T_regex.RegAllChar, _ -> mk_con RegAllChar
    | LogicOld.T_regex.RegEpsilon, _ -> mk_con RegEpsilon
    | LogicOld.T_regex.RegStr, _ -> mk_con @@ RegStr
    | LogicOld.T_regex.RegComplement, _ -> mk_con RegComplement
    | LogicOld.T_regex.RegStar, _ -> mk_con RegStar
    | LogicOld.T_regex.RegPlus, _ -> mk_con RegPlus
    | LogicOld.T_regex.RegOpt, _ -> mk_con RegOpt
    | LogicOld.T_regex.RegConcat, _ -> mk_con RegConcat
    | LogicOld.T_regex.RegUnion, _ -> mk_con RegUnion
    | LogicOld.T_regex.RegInter, _ -> mk_con RegInter
    | LogicOld.T_array.AConst (s1, s2), _ ->
        mk_const_array (of_old_sort s1) (of_old_sort s2)
    | LogicOld.T_array.AStore (s1, s2), _ ->
        mk_store (of_old_sort s1) (of_old_sort s2)
    | LogicOld.T_array.ASelect (s1, s2), _ ->
        mk_select (of_old_sort s1) (of_old_sort s2)
    | LogicOld.T_seq.SqEmpty se, _ -> mk_empty (of_old_sort se)
    | LogicOld.T_seq.SqUnit se, _ -> mk_unit (of_old_sort se)
    | LogicOld.T_seq.SqConcat se, _ -> mk_concat (of_old_sort se)
    | LogicOld.T_seq.SqLen se, _ -> mk_len (of_old_sort se)
    | LogicOld.T_seq.SqNth se, _ -> mk_nth (of_old_sort se)
    | LogicOld.T_seq.SqExtract se, _ -> mk_extract (of_old_sort se)
    | LogicOld.T_seq.SqStore se, _ -> mk_sq_store (of_old_sort se)
    | LogicOld.T_tuple.TupleCons sorts, _ ->
        mk_tuple_cons (of_old_sort_list sorts)
    | LogicOld.T_tuple.TupleSel (sorts, i), _ ->
        mk_tuple_sel (of_old_sort_list sorts) i
    | LogicOld.T_dt.DTCons (name, _, dt), _ ->
        mk_cons (of_old_datatype dt) name
    | LogicOld.T_dt.DTSel (name, dt, _), _ ->
        mk_sel (of_old_datatype dt) name
    | LogicOld.T_ref.Ref sort, [ _ ] -> mk_ref (of_old_sort sort)
    | LogicOld.T_ref.Deref sort, [ _ ] -> mk_deref (of_old_sort sort)
    | LogicOld.T_ref.Update sort, [ _; _ ] -> mk_update (of_old_sort sort)
    | _ ->
        failwith
        @@ sprintf "[Logic.of_old_fun_sym] %s not supported"
             (LogicOld.Term.str_of_funsym sym)

  and of_old_pred_sym sym sargs =
    match (sym, sargs) with
    | LogicOld.T_bool.Eq, [ sort; _ ] -> mk_eq sort
    | LogicOld.T_bool.Neq, [ sort; _ ] -> mk_neq sort
    | LogicOld.T_int.Leq, [ _; _ ] -> mk_leq ()
    | LogicOld.T_int.Geq, [ _; _ ] -> mk_geq ()
    | LogicOld.T_int.Lt, [ _; _ ] -> mk_lt ()
    | LogicOld.T_int.Gt, [ _; _ ] -> mk_gt ()
    | LogicOld.T_int.PDiv, [ _; _ ] -> mk_pdiv ()
    | LogicOld.T_int.NotPDiv, [ _; _ ] -> mk_not_pdiv ()
    | LogicOld.T_real.RLeq, [ _; _ ] -> mk_rleq ()
    | LogicOld.T_real.RGeq, [ _; _ ] -> mk_rgeq ()
    | LogicOld.T_real.RLt, [ _; _ ] -> mk_rlt ()
    | LogicOld.T_real.RGt, [ _; _ ] -> mk_rgt ()
    | LogicOld.T_bv.BVLeq (size, signed), [ _; _ ] -> mk_bvleq ~size ~signed
    | LogicOld.T_fp.FPCmp (c, f), [ _; _ ] -> mk_con (FPCmp (c, f))
    | LogicOld.T_fp.FPClass (c, f), [ _ ] -> mk_con (FPClass (c, f))
    | LogicOld.T_bv.BVGeq (size, signed), [ _; _ ] -> mk_bvgeq ~size ~signed
    | LogicOld.T_bv.BVLt (size, signed), [ _; _ ] -> mk_bvlt ~size ~signed
    | LogicOld.T_bv.BVGt (size, signed), [ _; _ ] -> mk_bvgt ~size ~signed
    | LogicOld.T_irb.IsInt, [ _ ] -> mk_isint ()
    | LogicOld.T_num.NLeq svar, [ _; _ ] ->
        mk_tyapp (mk_con Leq) (Sort.SVar svar)
    | LogicOld.T_num.NGeq svar, [ _; _ ] ->
        mk_tyapp (mk_con Geq) (Sort.SVar svar)
    | LogicOld.T_num.NLt svar, [ _; _ ] -> mk_tyapp (mk_con Lt) (Sort.SVar svar)
    | LogicOld.T_num.NGt svar, [ _; _ ] -> mk_tyapp (mk_con Gt) (Sort.SVar svar)
    | LogicOld.T_trace.IsPrefix fin, [ _; _ ] -> Term.mk_con @@ IsPrefix fin
    | LogicOld.T_trace.NotIsPrefix fin, [ _; _ ] ->
        Term.mk_con @@ NotIsPrefix fin
    | LogicOld.T_trace.TrInRegExp (fin, regexp), [ _ ] ->
        Term.mk_con @@ TrInRegExp (fin, regexp)
    | LogicOld.T_trace.NotTrInRegExp (fin, regexp), [ _ ] ->
        Term.mk_con @@ NotTrInRegExp (fin, regexp)
    (* [str.in.re s R] is binary (the string and the regex term); with [[ _ ]]
       these arms never matched and every string-regex atom fell to the
       catch-all "not supported" *)
    | LogicOld.T_regex.StrInRegExp, [ _; _ ] -> Term.mk_con StrInRegExp
    | LogicOld.T_regex.NotStrInRegExp, [ _; _ ] -> Term.mk_con NotStrInRegExp
    | LogicOld.T_tuple.IsTuple sorts, _ -> mk_is_tuple (of_old_sort_list sorts)
    | LogicOld.T_tuple.NotIsTuple sorts, _ ->
        mk_is_not_tuple (of_old_sort_list sorts)
    | LogicOld.T_dt.IsCons (name, dt), _ ->
        mk_is_cons name (of_old_datatype dt)
    | LogicOld.T_dt.NotIsCons (name, dt), _ ->
        mk_is_not_cons name (of_old_datatype dt)
    | _ ->
        failwith
        @@ sprintf "[Logic.of_old_pred_sym] %s not supported"
        @@ LogicOld.Predicate.str_of_psym sym

  and of_old_term t =
    match Domain.DLS.get term_conversion_scope with
    | Some tbls when terms_shared tbls -> (
        match OldTermPhysTbl.find_opt tbls.of_old_term_tbl t with
        | Some t' ->
            Atomic.incr LogicOld.shared_memo_hits;
            t'
        | None ->
            let t' = of_old_term_node t in
            OldTermPhysTbl.add tbls.of_old_term_tbl t t';
            t')
    | _ -> of_old_term_node t

  and of_old_term_node = function
    | LogicOld.Term.Var (tvar, _sort, _) -> mk_var tvar
    | LogicOld.Term.FunApp (LogicOld.T_array.ALambda ((x, si), se), [ body ], _)
      ->
        let si = of_old_sort si in
        mk_app (mk_array_lambda si (of_old_sort se))
        @@ mk_bind Lambda x si (of_old_term body)
    | LogicOld.Term.FunApp (sym, args, _) ->
        let sargs = List.map args ~f:(LogicOld.Term.sort_of >> of_old_sort) in
        mk_apps (of_old_fun_sym sym sargs) (List.map ~f:of_old_term args)
    | LogicOld.Term.LetTerm (var, sort, def, body, _) ->
        mk_let var (of_old_sort sort) (of_old_term def) (of_old_term body)

  and of_old_atom = function
    | LogicOld.Atom.True _ -> mk_bool true
    | LogicOld.Atom.False _ -> mk_bool false
    | LogicOld.Atom.App (LogicOld.Predicate.Var (Ident.Pvar pvar, _), args, _)
      ->
        mk_apps (mk_var (Ident.Tvar pvar)) (List.map ~f:of_old_term args)
    | LogicOld.Atom.App (LogicOld.Predicate.Psym psym, args, _) ->
        let sargs = List.map args ~f:(LogicOld.Term.sort_of >> of_old_sort) in
        mk_apps (of_old_pred_sym psym sargs) (List.map ~f:of_old_term args)
    | LogicOld.Atom.App (LogicOld.Predicate.Fixpoint _, _, _) ->
        failwith "conversion of fixpoint is not implemented yet"

  and of_old_formula phi =
    match Domain.DLS.get term_conversion_scope with
    | None -> of_old_formula_node phi
    | Some tbls -> (
        match OldFmlPhysTbl.find_opt tbls.of_old_fml_tbl phi with
        | Some t ->
            Atomic.incr LogicOld.shared_memo_hits;
            t
        | None ->
            let t = of_old_formula_node phi in
            OldFmlPhysTbl.add tbls.of_old_fml_tbl phi t;
            t)

  and of_old_formula_node = function
    | LogicOld.Formula.Atom (atom, _) -> of_old_atom atom
    | LogicOld.Formula.UnaryOp (unop, phi, _) ->
        mk_app (of_unop unop) (of_old_formula phi)
    | LogicOld.Formula.BinaryOp (binop, p1, p2, _) ->
        mk_app (mk_app (of_binop binop) (of_old_formula p1)) (of_old_formula p2)
    | LogicOld.Formula.Bind (bind, args, phi, _) ->
        let bind =
          match bind with
          | LogicOld.Formula.Forall -> Forall
          | LogicOld.Formula.Exists -> Exists
          | LogicOld.Formula.Random _ -> failwith "unimplemented"
        in
        List.fold_right ~init:(of_old_formula phi) args ~f:(fun (tvar, sort) ->
            mk_bind bind tvar (of_old_sort sort))
    | LogicOld.Formula.LetRec _ ->
        failwith "conversion of letrec is not implemented yet"
    | LogicOld.Formula.LetFormula (var, sort, def, body, _) ->
        mk_let var (of_old_sort sort) (of_old_term def) (of_old_formula body)

  let of_old (uni_senv, phi) =
    with_shared_datatype_conversion (fun () ->
        (Map.Poly.map ~f:of_old_sort uni_senv, of_old_formula phi))

  (* The same per-call table as in [of_old_sort_in], in the other direction:
     each shared datatype value is converted once per top-level call. *)
  let rec to_old_cont_in tbl = function
    | Sort.EVar x -> LogicOld.Sort.EVar x
    | Sort.Pure -> LogicOld.Sort.Pure
    | Sort.Eff (c1, c2) ->
        LogicOld.Sort.mk_cont_eff (to_old_triple_in tbl c1)
          (to_old_triple_in tbl c2)
    | _ -> failwith "to_old_cont"

  and to_old_sort_in tbl = function
    | Sort.SVar svar -> LogicOld.Sort.SVar svar
    | Sort.SArrow (s, c) ->
        LogicOld.Sort.SArrow (to_old_sort_in tbl s, to_old_triple_in tbl c)
    | SBool -> LogicOld.T_bool.SBool
    | SInt -> LogicOld.T_int.SInt
    | SReal -> LogicOld.T_real.SReal
    | SBV size -> LogicOld.T_bv.SBV size
    | SFP f -> LogicOld.T_fp.SFP f
    | SString -> LogicOld.T_string.SString
    | STrace fin -> LogicOld.T_trace.STrace fin
    | SRegEx -> LogicOld.T_regex.SRegEx
    | SArray (s1, s2) ->
        LogicOld.T_array.SArray (to_old_sort_in tbl s1, to_old_sort_in tbl s2)
    | SSeq se -> LogicOld.T_seq.SSeq (to_old_sort_in tbl se)
    | STuple sorts ->
        LogicOld.T_tuple.STuple (List.map sorts ~f:(to_old_sort_in tbl))
    | SDT dt -> (
        let tbl =
          match (tbl, Domain.DLS.get dt_conversion_scope) with
          | Some tbl, _ -> tbl
          | None, Some scope -> scope.to_old_tbl
          | None, None -> create_new_dt_memo 16
        in
        LogicOld.T_dt.SDT
          (new_dt_memo_find tbl dt ~compute:(fun () ->
               Datatype.to_old (to_old_sort_in (Some tbl)) dt)))
    | SUS (name, args) ->
        LogicOld.T_dt.SUS (name, List.map args ~f:(to_old_sort_in tbl))
    | SRef sort -> LogicOld.T_ref.SRef (to_old_sort_in tbl sort)
    | _ -> failwith "unknown sort"

  and to_old_opsig_in tbl = function
    | Sort.OpSig (opmap, rv) ->
        LogicOld.Sort.OpSig (ALMap.map opmap ~f:(to_old_sort_in tbl), rv)
    | _ -> failwith "of_old_opsig"

  and to_old_triple_in tbl (c : Sort.c) : LogicOld.Sort.c =
    {
      op_sig = to_old_opsig_in tbl c.op_sig;
      val_type = to_old_sort_in tbl c.val_type;
      cont_eff = to_old_cont_in tbl c.cont_eff;
    }

  let to_old_sort = to_old_sort_in None

  (* the reverse of [of_old_datatype]: equal to [Datatype.to_old to_old_sort]
     of the datatype, answered by the datatype memo *)
  let to_old_datatype dt =
    match to_old_sort (SDT dt) with
    | LogicOld.T_dt.SDT dt' -> dt'
    | _ -> assert false

  let to_old_sort_bind (x, s) = (x, to_old_sort s)

  let to_old_unop = function
    | Not -> LogicOld.Formula.Not |> Option.some
    | _ -> None

  let to_old_binop = function
    | And -> LogicOld.Formula.And |> Option.some
    | Or -> LogicOld.Formula.Or |> Option.some
    | Imply -> LogicOld.Formula.Imply |> Option.some
    | Iff -> LogicOld.Formula.Iff |> Option.some
    | Xor -> LogicOld.Formula.Xor |> Option.some
    | _ -> None

  let to_old_fun_sym = function
    | IfThenElse -> LogicOld.T_bool.IfThenElse |> Option.some
    | Case n -> LogicOld.T_int.Case n |> Option.some
    | Int n -> LogicOld.T_int.Int n |> Option.some
    | Neg -> LogicOld.T_int.Neg |> Option.some
    | Abs -> LogicOld.T_int.Abs |> Option.some
    | Add -> LogicOld.T_int.Add |> Option.some
    | Sub -> LogicOld.T_int.Sub |> Option.some
    | Mul -> LogicOld.T_int.Mul |> Option.some
    | Div m -> LogicOld.T_int.Div m |> Option.some
    | Rem m -> LogicOld.T_int.Rem m |> Option.some
    | Power -> LogicOld.T_int.Power |> Option.some
    | Real r -> LogicOld.T_real.Real r |> Option.some
    | Alge (t, n) -> LogicOld.T_real.Alge (t, n) |> Option.some
    | RNeg -> LogicOld.T_real.RNeg |> Option.some
    | RAbs -> LogicOld.T_real.RAbs |> Option.some
    | RAdd -> LogicOld.T_real.RAdd |> Option.some
    | RSub -> LogicOld.T_real.RSub |> Option.some
    | RMul -> LogicOld.T_real.RMul |> Option.some
    | RDiv -> LogicOld.T_real.RDiv |> Option.some
    | RPower -> LogicOld.T_real.RPower |> Option.some
    | BVNum (size, n) -> LogicOld.T_bv.BVNum (size, n) |> Option.some
    | FPNum (f, bits) -> LogicOld.T_fp.FPNum (f, bits) |> Option.some
    | FPOp (op, f) -> LogicOld.T_fp.FPOp (op, f) |> Option.some
    | FPConv c -> LogicOld.T_fp.FPConv c |> Option.some
    | BVNot size -> LogicOld.T_bv.BVNot size |> Option.some
    | BVAnd size -> LogicOld.T_bv.BVAnd size |> Option.some
    | BVOr size -> LogicOld.T_bv.BVOr size |> Option.some
    | BVXor size -> LogicOld.T_bv.BVXor size |> Option.some
    | BVNand size -> LogicOld.T_bv.BVNand size |> Option.some
    | BVNor size -> LogicOld.T_bv.BVNor size |> Option.some
    | BVXnor size -> LogicOld.T_bv.BVXnor size |> Option.some
    | BVNeg size -> LogicOld.T_bv.BVNeg size |> Option.some
    | BVAdd size -> LogicOld.T_bv.BVAdd size |> Option.some
    | BVSub size -> LogicOld.T_bv.BVSub size |> Option.some
    | BVMul size -> LogicOld.T_bv.BVMul size |> Option.some
    | BVDiv (size, signed) -> LogicOld.T_bv.BVDiv (size, signed) |> Option.some
    | BVRem (size, signed) -> LogicOld.T_bv.BVRem (size, signed) |> Option.some
    | BVSMod size -> LogicOld.T_bv.BVSMod size |> Option.some
    | BVSHL size -> LogicOld.T_bv.BVSHL size |> Option.some
    | BVLSHR size -> LogicOld.T_bv.BVLSHR size |> Option.some
    | BVASHR size -> LogicOld.T_bv.BVASHR size |> Option.some
    | BVEXTRACT (size, h, l) ->
        LogicOld.T_bv.BVEXTRACT (size, h, l) |> Option.some
    | BVSEXT (size, ext) -> LogicOld.T_bv.BVSEXT (size, ext) |> Option.some
    | BVZEXT (size, ext) -> LogicOld.T_bv.BVZEXT (size, ext) |> Option.some
    | BVCONCAT (size1, size2) ->
        LogicOld.T_bv.BVCONCAT (size1, size2) |> Option.some
    | IntToReal -> LogicOld.T_irb.IntToReal |> Option.some
    | RealToInt -> LogicOld.T_irb.RealToInt |> Option.some
    | IntToBV size -> LogicOld.T_irb.IntToBV size |> Option.some
    | BVToInt (size, signed) ->
        LogicOld.T_irb.BVToInt (size, signed) |> Option.some
    | StrConst str -> LogicOld.T_string.StrConst str |> Option.some
    | TrEpsilon -> LogicOld.T_trace.TrEpsilon |> Option.some
    | TrSymbol ev -> LogicOld.T_trace.TrSymbol ev |> Option.some
    | TrConcat fin -> LogicOld.T_trace.TrConcat fin |> Option.some
    | TrLeftQuotient fin -> LogicOld.T_trace.TrLeftQuotient fin |> Option.some
    | TrRightQuotient fin -> LogicOld.T_trace.TrRightQuotient fin |> Option.some
    | RegEmpty -> LogicOld.T_regex.RegEmpty |> Option.some
    | RegFull -> LogicOld.T_regex.RegFull |> Option.some
    | RegAllChar -> LogicOld.T_regex.RegAllChar |> Option.some
    | RegEpsilon -> LogicOld.T_regex.RegEpsilon |> Option.some
    | RegStr -> LogicOld.T_regex.RegStr |> Option.some
    | RegComplement -> LogicOld.T_regex.RegComplement |> Option.some
    | RegStar -> LogicOld.T_regex.RegStar |> Option.some
    | RegPlus -> LogicOld.T_regex.RegPlus |> Option.some
    | RegOpt -> LogicOld.T_regex.RegOpt |> Option.some
    | RegConcat -> LogicOld.T_regex.RegConcat |> Option.some
    | RegUnion -> LogicOld.T_regex.RegUnion |> Option.some
    | RegInter -> LogicOld.T_regex.RegInter |> Option.some
    | AConst (s1, s2) ->
        LogicOld.T_array.AConst (to_old_sort s1, to_old_sort s2) |> Option.some
    | AStore (s1, s2) ->
        LogicOld.T_array.AStore (to_old_sort s1, to_old_sort s2) |> Option.some
    | ASelect (s1, s2) ->
        LogicOld.T_array.ASelect (to_old_sort s1, to_old_sort s2) |> Option.some
    | SqEmpty se -> LogicOld.T_seq.SqEmpty (to_old_sort se) |> Option.some
    | SqUnit se -> LogicOld.T_seq.SqUnit (to_old_sort se) |> Option.some
    | SqConcat se -> LogicOld.T_seq.SqConcat (to_old_sort se) |> Option.some
    | SqLen se -> LogicOld.T_seq.SqLen (to_old_sort se) |> Option.some
    | SqNth se -> LogicOld.T_seq.SqNth (to_old_sort se) |> Option.some
    | SqExtract se -> LogicOld.T_seq.SqExtract (to_old_sort se) |> Option.some
    | SqStore se -> LogicOld.T_seq.SqStore (to_old_sort se) |> Option.some
    | TupleCons sorts ->
        LogicOld.T_tuple.TupleCons (List.map sorts ~f:to_old_sort)
        |> Option.some
    | TupleSel (sorts, i) ->
        LogicOld.T_tuple.TupleSel (List.map sorts ~f:to_old_sort, i)
        |> Option.some
    | DTCons (name, sorts, dt) ->
        LogicOld.T_dt.DTCons
          (name, List.map sorts ~f:to_old_sort, to_old_datatype dt)
        |> Option.some
    | DTSel (name, dt, sort) ->
        LogicOld.T_dt.DTSel
          (name, to_old_datatype dt, to_old_sort sort)
        |> Option.some
    | Ref sort -> LogicOld.T_ref.Ref (to_old_sort sort) |> Option.some
    | Deref sort -> LogicOld.T_ref.Deref (to_old_sort sort) |> Option.some
    | Update sort -> LogicOld.T_ref.Update (to_old_sort sort) |> Option.some
    | _ -> None

  let to_old_pred_sym = function
    | Eq -> LogicOld.T_bool.Eq |> Option.some
    | Neq -> LogicOld.T_bool.Neq |> Option.some
    | Leq -> LogicOld.T_int.Leq |> Option.some
    | Geq -> LogicOld.T_int.Geq |> Option.some
    | Lt -> LogicOld.T_int.Lt |> Option.some
    | Gt -> LogicOld.T_int.Gt |> Option.some
    | PDiv -> LogicOld.T_int.PDiv |> Option.some
    | NotPDiv -> LogicOld.T_int.NotPDiv |> Option.some
    | RLeq -> LogicOld.T_real.RLeq |> Option.some
    | RGeq -> LogicOld.T_real.RGeq |> Option.some
    | RLt -> LogicOld.T_real.RLt |> Option.some
    | RGt -> LogicOld.T_real.RGt |> Option.some
    | BVLeq (size, signed) -> LogicOld.T_bv.BVLeq (size, signed) |> Option.some
    | FPCmp (c, f) -> LogicOld.T_fp.FPCmp (c, f) |> Option.some
    | FPClass (c, f) -> LogicOld.T_fp.FPClass (c, f) |> Option.some
    | BVGeq (size, signed) -> LogicOld.T_bv.BVGeq (size, signed) |> Option.some
    | BVLt (size, signed) -> LogicOld.T_bv.BVLt (size, signed) |> Option.some
    | BVGt (size, signed) -> LogicOld.T_bv.BVGt (size, signed) |> Option.some
    | IsInt -> LogicOld.T_irb.IsInt |> Option.some
    | IsPrefix fin -> LogicOld.T_trace.IsPrefix fin |> Option.some
    | NotIsPrefix fin -> LogicOld.T_trace.NotIsPrefix fin |> Option.some
    | TrInRegExp (fin, regexp) ->
        LogicOld.T_trace.TrInRegExp (fin, regexp) |> Option.some
    | NotTrInRegExp (fin, regexp) ->
        LogicOld.T_trace.NotTrInRegExp (fin, regexp) |> Option.some
    | StrInRegExp -> LogicOld.T_regex.StrInRegExp |> Option.some
    | NotStrInRegExp -> LogicOld.T_regex.NotStrInRegExp |> Option.some
    | IsTuple sorts ->
        LogicOld.T_tuple.IsTuple (List.map ~f:to_old_sort sorts) |> Option.some
    | NotIsTuple sorts ->
        LogicOld.T_tuple.NotIsTuple (List.map ~f:to_old_sort sorts)
        |> Option.some
    | IsCons (name, dt) ->
        LogicOld.T_dt.IsCons (name, to_old_datatype dt)
        |> Option.some
    | NotIsCons (name, dt) ->
        LogicOld.T_dt.NotIsCons (name, to_old_datatype dt)
        |> Option.some
    | _ -> None

  let fenv_sorts_of fenv =
    Map.Poly.map fenv ~f:(fun (params, sret, _, _, _) ->
        of_old_sort (LogicOld.Sort.mk_fun (List.map params ~f:snd @ [ sret ])))

  (* The sort environment the conversion asks [sort_of] in when it must
     know a subterm's sort to choose an encoding (an [ite] or an equality at
     [Bool]).  Besides the two environments the caller passes, it holds the
     functions defined by [define-fun-rec] (the process-global function
     environment), which a term applies as variables: without them [sort_of]
     fails with "<f> not found" on any [ite] whose branch applies such a
     function, although the variable lookup of [to_old_term] itself already
     falls back to that environment.  A name bound by the caller shadows a
     defined function.  This is the definition; [sort_senv_of] below gives
     the same map, binding for binding, and raises where this raises. *)
  let sort_senv_of_rebuilt exi_senv uni_senv =
    Map.Poly.fold (LogicOld.get_fenv ())
      ~init:(Map.force_merge exi_senv uni_senv)
      ~f:(fun ~key ~data:(params, sret, _, _, _) senv ->
        if Map.Poly.mem senv key then senv
        else
          Map.Poly.set senv ~key
            ~data:
              (of_old_sort
                 (LogicOld.Sort.mk_fun (List.map params ~f:snd @ [ sret ]))))

  (* [exi_senv] with the defined functions' sorts it does not shadow, for the
     unknowns' environment and the function environment last seen on this
     domain, both compared physically (immutable maps, replaced as a whole when
     they change).  [None] when some defined function's sort does not convert,
     in which case [sort_senv_of] falls back to the definition and raises
     where it raises. *)
  let base_senv_cache :
      (sort_env_map * LogicOld.FunEnv.t * sort_env_map option) option
      Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  (* the defined functions' sorts alone, for the function environment last
     seen on this domain: a caller that passes a new unknowns' environment
     each time still converts them once *)
  let fenv_sorts_cache :
      (LogicOld.FunEnv.t * sort_env_map option) option Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  let fenv_sorts fenv =
    match Domain.DLS.get fenv_sorts_cache with
    | Some (fenv', sorts) when phys_equal fenv fenv' -> sorts
    | _ ->
        let sorts =
          try Some (fenv_sorts_of fenv)
          with exn_ when not (Common.Timer.is_async exn_) -> None
        in
        Domain.DLS.set fenv_sorts_cache (Some (fenv, sorts));
        sorts

  let base_senv exi_senv fenv =
    match Domain.DLS.get base_senv_cache with
    | Some (exi', fenv', base)
      when phys_equal exi_senv exi' && phys_equal fenv fenv' ->
        base
    | _ ->
        let base =
          Option.map (fenv_sorts fenv) ~f:(fun sorts ->
              Map.Poly.merge_skewed exi_senv sorts
                ~combine:(fun ~key:_ bound _ -> bound))
        in
        Domain.DLS.set base_senv_cache (Some (exi_senv, fenv, base));
        base

  (* [sort_senv_of_rebuilt] without rebuilding: the environment is asked for at
     each [ite] and each [Bool] equality, and converting every defined
     function's sort and merging the unknowns' environment on each request was
     most of the conversion's time on an input with hundreds of definitions
     and unknowns.  The ordinary variables are laid over the cached base one by
     one: a variable bound by both environments with different sorts raises
     [Failure "force_merge"] as [Map.force_merge] does, one bound by the
     unknowns' environment with the same sort changes nothing, and any other
     shadows a defined function as in the definition. *)
  let sort_senv_of_uncached exi_senv uni_senv =
    let fenv = LogicOld.get_fenv () in
    match base_senv exi_senv fenv with
    | None -> sort_senv_of_rebuilt exi_senv uni_senv
    | Some base ->
        Map.Poly.fold uni_senv ~init:base ~f:(fun ~key ~data senv ->
            match Map.Poly.find exi_senv key with
            | Some data' when Stdlib.(data' = data) -> senv
            | Some _ -> failwith "force_merge"
            | None -> Map.Poly.set senv ~key ~data)

  (* The last answer of [sort_senv_of_uncached], kept per domain with the three
     maps it was computed from, physically.  The conversion asks the
     environment at every [ite] and every [Bool] equality of a clause, and
     passes the same ordinary variables' map down to every node outside a
     [let] or an array [lambda], so laying those variables over the base again
     at each node was most of the conversion's time on a clause with hundreds
     of variables; with the last answer kept it is laid once per clause and
     per binder.  The answer is a function of the three maps, so a physically
     equal triple has the same answer.  A call that raises leaves the record
     as it was. *)
  let sort_senv_last :
      (sort_env_map * sort_env_map * LogicOld.FunEnv.t * sort_env_map) option
      Domain.DLS.key =
    Domain.DLS.new_key (fun () -> None)

  let sort_senv_of exi_senv uni_senv =
    let fenv = LogicOld.get_fenv () in
    match Domain.DLS.get sort_senv_last with
    | Some (exi', uni', fenv', senv)
      when phys_equal exi_senv exi' && phys_equal uni_senv uni'
           && phys_equal fenv fenv' ->
        senv
    | _ ->
        let senv = sort_senv_of_uncached exi_senv uni_senv in
        Domain.DLS.set sort_senv_last (Some (exi_senv, uni_senv, fenv, senv));
        senv

  let rec to_old_term exi_senv uni_senv term args =
    match (term, args) with
    | Var (tvar, _), args ->
        let sort =
          match Map.Poly.find exi_senv tvar with
          | Some sort -> to_old_sort sort
          | None -> (
              match Map.Poly.find uni_senv tvar with
              | Some sort -> to_old_sort sort
              | None -> (
                  let dum_senv = LogicOld.get_dummy_term_senv () in
                  match List.Assoc.find dum_senv ~equal:Stdlib.( = ) tvar with
                  | Some sort -> sort
                  | None -> (
                      let fenv = LogicOld.get_fenv () in
                      match Map.Poly.find fenv tvar with
                      | Some (params, sret, _, _, _) ->
                          LogicOld.Sort.mk_fun
                            (List.map params ~f:snd @ [ sret ])
                      | None ->
                          (* the four environments this lookup searched, so that the
                             failure below can be diagnosed -- on STDERR, because
                             stdout carries the verdict and a caller reading it
                             for one used to get these four lines instead *)
                          if print_unbound_envs_here () then (
                          prerr_endline @@ sprintf "exi_senv: %s"
                          @@ str_of_sort_env_map str_of_sort exi_senv;
                          prerr_endline @@ sprintf "uni_senv: %s"
                          @@ str_of_sort_env_map str_of_sort uni_senv;
                          prerr_endline @@ sprintf "dum_senv: %s"
                          @@ LogicOld.str_of_sort_env_list
                               LogicOld.Term.str_of_sort dum_senv;
                          prerr_endline @@ sprintf "fenv: %s"
                          @@ LogicOld.FunEnv.str_of fenv);
                          failwith
                          @@ sprintf "[to_old_term] %s is not bound"
                          @@ Ident.name_of_tvar tvar)))
        in
        if List.is_empty args then LogicOld.Term.mk_var tvar sort
        else
          let args' = List.map args ~f:(to_old_trm exi_senv uni_senv) in
          let sargs, sret = LogicOld.Sort.args_ret_of sort in
          if Map.Poly.mem exi_senv tvar && LogicOld.Term.is_bool_sort sret then
            LogicOld.T_bool.of_atom
            @@ LogicOld.Atom.mk_pvar_app (Ident.tvar_to_pvar tvar) sargs args'
          else LogicOld.Term.mk_fvar_app tvar sargs sret args'
    | Con (ALambda (si, se), _), [ Bin (Lambda, x, _, body, _) ] ->
        LogicOld.T_array.mk_lambda
          (x, to_old_sort si)
          (to_old_sort se)
          (to_old_trm exi_senv (Map.Poly.set uni_senv ~key:x ~data:si) body)
    | Con (sym, _), args -> (
        match to_old_fun_sym sym with
        | Some old_sym ->
            LogicOld.Term.mk_fsym_app old_sym
            @@ List.map args ~f:(to_old_trm exi_senv uni_senv)
        | None ->
            LogicOld.T_bool.of_formula
              (to_old_formula exi_senv uni_senv term args))
    | App (t1, t2, _), args -> to_old_term exi_senv uni_senv t1 (t2 :: args)
    | Bin ((Forall | Exists), _, _, _, _), [] ->
        LogicOld.T_bool.of_formula (to_old_formula exi_senv uni_senv term args)
    | Bin (Lambda, _, _, _, _), [] ->
        failwith "[to_old_term] partial application not supported"
    | Bin (Lambda, tvar, _, t, _), arg :: args' ->
        to_old_term exi_senv uni_senv
          (subst (Map.Poly.singleton tvar arg) t)
          args'
    | Let (var, sort, def, body, _), args ->
        LogicOld.Term.mk_let_term var (to_old_sort sort)
          (to_old_trm exi_senv uni_senv def)
          (to_old_term exi_senv
             (Map.Poly.set uni_senv ~key:var ~data:sort)
             body args)
    | TyApp (Con (((Eq | Neq) as op), _), _, _), [ t1; t2 ] ->
        let t1' = to_old_trm exi_senv uni_senv t1 in
        let t2' = to_old_trm exi_senv uni_senv t2 in
        LogicOld.T_bool.(
          of_atom @@ (if Stdlib.(op = Eq) then mk_eq else mk_neq) t1' t2')
    | ( TyApp (Con (IfThenElse, _), (SBool | Sort.SVar _), _),
        t1 :: t2 :: t3 :: args )
      when BoolTerm.is_bool_sort
             (head_sort_of (sort_senv_of exi_senv uni_senv) t2) ->
        LogicOld.T_bool.(
          mk_if_then_else
            (of_formula (to_old_fml exi_senv uni_senv t1))
            (of_formula (to_old_formula exi_senv uni_senv t2 args))
            (of_formula (to_old_formula exi_senv uni_senv t3 args)))
    | TyApp (Con (IfThenElse, _), _, _), t1 :: t2 :: t3 :: args ->
        LogicOld.T_bool.(
          mk_if_then_else
            (of_formula (to_old_fml exi_senv uni_senv t1))
            (to_old_term exi_senv uni_senv t2 args)
            (to_old_term exi_senv uni_senv t3 args))
    | TyApp (Con (Leq, _), Sort.SVar svar, _), [ t1; t2 ] ->
        let t1' = to_old_trm exi_senv uni_senv t1 in
        let t2' = to_old_trm exi_senv uni_senv t2 in
        LogicOld.(
          T_bool.of_atom @@ Atom.mk_psym_app (T_num.NLeq svar) [ t1'; t2' ])
    | TyApp (Con (Geq, _), Sort.SVar svar, _), [ t1; t2 ] ->
        let t1' = to_old_trm exi_senv uni_senv t1 in
        let t2' = to_old_trm exi_senv uni_senv t2 in
        LogicOld.(
          T_bool.of_atom @@ Atom.mk_psym_app (T_num.NGeq svar) [ t1'; t2' ])
    | TyApp (Con (Lt, _), Sort.SVar svar, _), [ t1; t2 ] ->
        let t1' = to_old_trm exi_senv uni_senv t1 in
        let t2' = to_old_trm exi_senv uni_senv t2 in
        LogicOld.(
          T_bool.of_atom @@ Atom.mk_psym_app (T_num.NLt svar) [ t1'; t2' ])
    | TyApp (Con (Gt, _), Sort.SVar svar, _), [ t1; t2 ] ->
        let t1' = to_old_trm exi_senv uni_senv t1 in
        let t2' = to_old_trm exi_senv uni_senv t2 in
        LogicOld.(
          T_bool.of_atom @@ Atom.mk_psym_app (T_num.NGt svar) [ t1'; t2' ])
    | TyApp (Con (Case n, _), (SBool | Sort.SVar _), _), t1 :: args
      when List.length args >= 1
           && BoolTerm.is_bool_sort
                (head_sort_of (sort_senv_of exi_senv uni_senv) (List.hd_exn args))
      ->
        let args1, args2 = List.split_n args n in
        LogicOld.(
          T_int.mk_case n (to_old_trm exi_senv uni_senv t1)
          @@ List.map args1 ~f:(fun t ->
              T_bool.of_formula (to_old_formula exi_senv uni_senv t args2)))
    | TyApp (Con (Case n, _), _, _), t1 :: args ->
        let args1, args2 = List.split_n args n in
        LogicOld.(
          T_int.mk_case n (to_old_trm exi_senv uni_senv t1)
          @@ List.map args1 ~f:(fun t -> to_old_term exi_senv uni_senv t args2))
    (*| TyApp (t, _sort, _), args (* ToDo: use [sort] *) ->
      to_old_term exi_senv uni_senv t args*)
    | TyLam _, _ -> failwith "[to_old_term] tylam not implemented"
    | _ ->
        failwith
        @@ sprintf "[to_old_term] unknown term: %s(%s)" (str_of term)
             (String.concat_map_list ~sep:"," args ~f:str_of)

  and to_old_trm exi_senv uni_senv term =
    match (term, Domain.DLS.get term_conversion_scope) with
    | App _, Some tbls when terms_shared tbls -> (
        let entries =
          Option.value ~default:[]
            (TermPhysTbl.find_opt tbls.to_old_term_tbl term)
        in
        match
          List.find entries ~f:(fun e ->
              to_old_reusable_in tbls exi_senv uni_senv term e.tentry_exi
                e.tentry_uni)
        with
        | Some e ->
            Atomic.incr LogicOld.shared_memo_hits;
            e.tentry_img
        | None ->
            let stamp = Ident.fresh_stamp () in
            let img = to_old_term exi_senv uni_senv term [] in
            if Ident.fresh_stamp () = stamp then
              TermPhysTbl.replace tbls.to_old_term_tbl term
                ({ tentry_exi = exi_senv; tentry_uni = uni_senv; tentry_img = img }
                :: List.take entries (to_old_entries_per_term - 1));
            img)
    | _ -> to_old_term exi_senv uni_senv term []

  and to_old_atom exi_senv uni_senv term args =
    match (term, args) with
    | Var ((Ident.Tvar name as tvar), _), args -> (
        let args' = List.map args ~f:(to_old_trm exi_senv uni_senv) in
        match Map.Poly.find exi_senv tvar with
        | Some sort ->
            let sargs, sret = LogicOld.Sort.args_ret_of @@ to_old_sort sort in
            assert (LogicOld.Term.is_bool_sort sret);
            LogicOld.Atom.mk_pvar_app (Ident.Pvar name) sargs args'
        | None -> (
            match Map.Poly.find uni_senv tvar with
            | Some sort ->
                let sargs, sret =
                  LogicOld.Sort.args_ret_of @@ to_old_sort sort
                in
                assert (LogicOld.Term.is_bool_sort sret);
                LogicOld.Atom.of_bool_term
                @@
                if List.is_empty sargs then LogicOld.Term.mk_var tvar sret
                else if true then
                  LogicOld.Term.mk_fvar_app (*ToDo*) tvar sargs sret args'
                else
                  failwith
                  @@ sprintf "%s(%s)" (Ident.name_of_tvar tvar)
                       (String.concat_map_list ~sep:"," args ~f:str_of)
            | None -> (
                let dum_senv = LogicOld.get_dummy_term_senv () in
                match List.Assoc.find dum_senv ~equal:Stdlib.( = ) tvar with
                | Some sort ->
                    let sargs, sret = LogicOld.Sort.args_ret_of sort in
                    assert (LogicOld.Term.is_bool_sort sret);
                    LogicOld.(
                      Atom.of_bool_term
                      @@ Term.mk_fvar_app (Ident.Tvar name) sargs sret args')
                | None -> (
                    let fenv = LogicOld.get_fenv () in
                    match Map.Poly.find fenv tvar with
                    | Some (params, sret, _, _, _) ->
                        assert (LogicOld.Term.is_bool_sort sret);
                        let sargs = List.map params ~f:snd in
                        LogicOld.(
                          Atom.of_bool_term
                          @@ Term.mk_fvar_app tvar sargs sret args')
                    | None ->
                        (* on STDERR: stdout carries the verdict, and a caller
                           reading it for one used to get these four lines *)
                        if print_unbound_envs_here () then (
                        prerr_endline @@ sprintf "exi_senv: %s"
                        @@ str_of_sort_env_map str_of_sort exi_senv;
                        prerr_endline @@ sprintf "uni_senv: %s"
                        @@ str_of_sort_env_map str_of_sort uni_senv;
                        prerr_endline @@ sprintf "dum_senv: %s"
                        @@ LogicOld.str_of_sort_env_list
                             LogicOld.Term.str_of_sort dum_senv;
                        prerr_endline @@ sprintf "fenv: %s"
                        @@ LogicOld.FunEnv.str_of fenv);
                        failwith (sprintf "[to_old_atom] %s is not bound" name))
                )))
    | Con (True, _), [] -> LogicOld.Atom.mk_true ()
    | Con (False, _), [] -> LogicOld.Atom.mk_false ()
    | Con (ASelect _, _), args ->
        LogicOld.Atom.of_bool_term @@ to_old_term exi_senv uni_senv term args
    | Con ((SqNth _ | TupleSel _ | Deref _), _), args ->
        (* a read of a sequence, tuple or reference whose element is Bool, standing
           as an atom: a Bool-valued function application like [ASelect] above, not
           a predicate symbol *)
        LogicOld.Atom.of_bool_term @@ to_old_term exi_senv uni_senv term args
    | Con (ALambda _, _), args ->
        (* delegate to [to_old_term], which binds the lambda variable before
           descending; reaching the body any other way would visit the [Bin
           (Lambda, ...)] unapplied *)
        LogicOld.Atom.of_bool_term @@ to_old_term exi_senv uni_senv term args
    | Con (DTSel (name, dt, _), _), [ arg ] ->
        LogicOld.Atom.of_bool_term
        @@ LogicOld.T_dt.mk_sel (to_old_datatype dt) name
        @@ to_old_trm exi_senv uni_senv arg
    | (Con (sym, _) as term), args ->
        let pred =
          match to_old_pred_sym sym with
          | Some pred_sym -> LogicOld.Predicate.mk_psym pred_sym
          | None ->
              failwith
                (sprintf "[to_old_atom] unknown pred. symbol: %s" @@ str_of term)
        in
        LogicOld.Atom.mk_app pred
        @@ List.map args ~f:(to_old_trm exi_senv uni_senv)
    | App (t1, t2, _), args -> to_old_atom exi_senv uni_senv t1 (t2 :: args)
    | Bin (Lambda, _, _, _, _), [] ->
        failwith "[to_old_atom] partial application not supported"
    | Bin (Lambda, tvar, _, t, _), arg :: args' ->
        to_old_atom exi_senv uni_senv
          (subst (Map.Poly.singleton tvar arg) t)
          args'
    | Let (var, sort, def, body, _), args ->
        LogicOld.Atom.insert_let_pvar_app var (to_old_sort sort)
          (to_old_trm exi_senv uni_senv def)
          LogicOld.Dummy
        (* ToDo *)
        @@ to_old_atom exi_senv
             (Map.Poly.set uni_senv ~key:var ~data:sort)
             body args
    | TyApp (Con (((Eq | Neq) as op), _), _, _), [ t1; t2 ] ->
        LogicOld.(if Stdlib.(op = Eq) then T_bool.mk_eq else T_bool.mk_neq)
          (to_old_trm exi_senv uni_senv t1)
          (to_old_trm exi_senv uni_senv t2)
    | ( TyApp (Con (IfThenElse, _), (SBool | Sort.SVar _), _),
        t1 :: t2 :: t3 :: args )
      when BoolTerm.is_bool_sort
             (head_sort_of (sort_senv_of exi_senv uni_senv) t2) ->
        LogicOld.Atom.of_bool_term
        @@ LogicOld.T_bool.(
             mk_if_then_else
               (of_formula (to_old_fml exi_senv uni_senv t1))
               (of_formula (to_old_formula exi_senv uni_senv t2 args))
               (of_formula (to_old_formula exi_senv uni_senv t3 args)))
    (*LogicOld.Formula.mk_or
      (LogicOld.Formula.mk_and t1' t2')
      (LogicOld.Formula.mk_and (LogicOld.Formula.mk_neg t1') t3')*)
    | TyApp (Con (Case n, _), (SBool | Sort.SVar _), _), t1 :: args
      when List.length args >= 1
           && BoolTerm.is_bool_sort
                (head_sort_of (sort_senv_of exi_senv uni_senv) (List.hd_exn args))
      ->
        let args1, args2 = List.split_n args n in
        LogicOld.(
          Atom.of_bool_term
          @@ T_int.mk_case n (to_old_trm exi_senv uni_senv t1)
          @@ List.map args1 ~f:(fun t ->
              T_bool.of_formula (to_old_formula exi_senv uni_senv t args2)))
    (* a numeric comparison whose sort is still a variable (type inference
       did not pin it) goes back as the polymorphic [T_num] symbol, as the
       term direction ([to_old_term]) already does; the generic arm below
       drops the sort and [to_old_pred_sym] then makes it [T_int.Leq], a
       silent default to Int.  Both entry points, [to_old_atm] and
       [to_old_fml], reach this arm, so they agree.  No input reaches it
       today: the frontends declare every sort. *)
    | TyApp (Con (((Leq | Geq | Lt | Gt) as cmp), _), Sort.SVar svar, _), args
      when List.length args = 2 ->
        let psym =
          match cmp with
          | Leq -> LogicOld.T_num.NLeq svar
          | Geq -> LogicOld.T_num.NGeq svar
          | Lt -> LogicOld.T_num.NLt svar
          | _ -> LogicOld.T_num.NGt svar
        in
        LogicOld.Atom.mk_psym_app psym
          (List.map args ~f:(to_old_trm exi_senv uni_senv))
    | TyApp (t, _sort, _), args (* ToDo: use [sort] *) ->
        to_old_atom exi_senv uni_senv t args
    | _ ->
        failwith
        @@ sprintf "[to_old_atom] unknown term: %s(%s)" (str_of term)
             (String.concat_map_list ~sep:"," args ~f:str_of)

  and to_old_atm exi_senv uni_senv term = to_old_atom exi_senv uni_senv term []

  and to_old_formula exi_senv uni_senv term args =
    let rec aux uni_senv term args ~next =
      match (args, term, Domain.DLS.get term_conversion_scope) with
      | [], App _, Some tbls ->
          let entries =
            Option.value ~default:[]
              (TermPhysTbl.find_opt tbls.to_old_fml_tbl term)
          in
          let img =
            match
              List.find entries ~f:(to_old_reusable tbls exi_senv uni_senv term)
            with
            | Some e ->
                Atomic.incr LogicOld.shared_memo_hits;
                e.entry_img
            | None ->
                let stamp = Ident.fresh_stamp () in
                let img = aux_node uni_senv term [] ~next:Fn.id in
                if
                  (not (terms_shared tbls))
                  || Ident.fresh_stamp () = stamp
                then
                  TermPhysTbl.replace tbls.to_old_fml_tbl term
                    ({ entry_exi = exi_senv; entry_uni = uni_senv; entry_img = img }
                    :: List.take entries (to_old_entries_per_term - 1));
                img
          in
          next img
      | _ -> aux_node uni_senv term args ~next
    and aux_node uni_senv term args ~next =
      match term with
      | Var _ ->
          next @@ LogicOld.Formula.mk_atom
          @@ to_old_atom exi_senv uni_senv term args
      | Con (sym, _) -> (
          match to_old_unop sym with
          | Some unop_sym -> (
              match args with
              | [ t ] ->
                  aux uni_senv t []
                    ~next:(LogicOld.Formula.mk_unop unop_sym >> next)
              | _ -> assert false)
          | None -> (
              match to_old_binop sym with
              | Some binop_sym -> (
                  match args with
                  | [ t1; t2 ] ->
                      aux uni_senv t1 [] ~next:(fun t1' ->
                          aux uni_senv t2 [] ~next:(fun t2' ->
                              next
                              @@ LogicOld.Formula.mk_binop binop_sym t1' t2'))
                  | _ ->
                      failwith (String.concat_map_list ~sep:"\n" ~f:str_of args)
                  )
              | None ->
                  next @@ LogicOld.Formula.mk_atom
                  @@ to_old_atom exi_senv uni_senv term args))
      | App (t1, t2, _) -> aux uni_senv t1 (t2 :: args) ~next
      | Bin (Forall, tvar, s, t, _) -> (
          match args with
          | [] ->
              aux
                (Map.Poly.set uni_senv ~key:tvar ~data:s)
                t []
                ~next:
                  (LogicOld.Formula.mk_forall [ (tvar, to_old_sort s) ] >> next)
          | _ -> assert false)
      | Bin (Exists, tvar, s, t, _) -> (
          match args with
          | [] ->
              aux
                (Map.Poly.set uni_senv ~key:tvar ~data:s)
                t []
                ~next:
                  (LogicOld.Formula.mk_exists [ (tvar, to_old_sort s) ] >> next)
          | _ -> assert false)
      | Bin (Lambda, tvar, _, t, _) -> (
          match args with
          | [] -> assert false
          | arg :: args' ->
              aux uni_senv (subst (Map.Poly.singleton tvar arg) t) args' ~next)
      | TyApp
          (Con ((Eq | Neq | IfThenElse | Case _), _), (SBool | Sort.SVar _), _)
        ->
          next @@ LogicOld.Formula.mk_atom
          @@ to_old_atom exi_senv uni_senv term args
      | TyApp (Con (IfThenElse, _), sort, _) -> failwith @@ str_of_sort sort
      | TyApp (Con (Case _, _), sort, _) -> failwith @@ str_of_sort sort
      (* a numeric comparison over a sort variable is an atom; [to_old_atom]
         keeps its sort, which the generic arm below would drop *)
      | TyApp (Con ((Leq | Geq | Lt | Gt), _), Sort.SVar _, _)
        when List.length args = 2 ->
          next @@ LogicOld.Formula.mk_atom
          @@ to_old_atom exi_senv uni_senv term args
      | TyApp (term, _sort, _) (* ToDo: use [sort] *) ->
          aux uni_senv term args ~next
      | Let (var, sort, def, body, _) ->
          let def = to_old_trm exi_senv uni_senv def in
          aux
            (Map.Poly.set uni_senv ~key:var ~data:sort)
            body args
            ~next:
              (LogicOld.Formula.mk_let_formula var (to_old_sort sort) def
              >> next)
      | _ ->
          failwith
          @@ sprintf "[to_old_formula] unknown term: %s(%s)" (str_of term)
               (String.concat_map_list ~sep:"," args ~f:str_of)
    in
    aux uni_senv term args ~next:Fn.id

  and to_old_fml exi_senv uni_senv term =
    with_shared_datatype_conversion (fun () ->
        to_old_formula exi_senv uni_senv term [])

  let to_old_subst exi_senv uni_senv =
    Map.Poly.map ~f:(to_old_trm exi_senv uni_senv)

  (** Construction *)

  let rec mk_dummy = function
    | (Sort.SVar _ | Sort.SArrow _) as sort ->
        of_old_term (LogicOld.Term.mk_dummy (to_old_sort sort))
    | SBool -> BoolTerm.mk_bool false
    | SInt -> IntTerm.zero ()
    | SReal -> RealTerm.rzero ()
    | SBV size -> BVTerm.mk_bvnum ~size Z.zero
    | SFP f -> FPTerm.mk_fpnum f (IeeeFloat.zero f ~neg:false)
    | SString -> mk_con @@ StrConst ""
    | STrace true -> mk_con TrEpsilon
    | STrace false as sort ->
        (* the registered dummy constant of the first-order term language,
           since no constant denotes an infinite trace *)
        of_old_term (LogicOld.Term.mk_dummy (to_old_sort sort))
    | SRegEx -> mk_con RegEmpty
    | SArray (s1, s2) -> mk_app (mk_const_array s1 s2) (mk_dummy s2)
    | SSeq se -> mk_empty se
    | STuple sorts ->
        mk_apps (mk_tuple_cons sorts) @@ List.map sorts ~f:mk_dummy
    | (SDT _ | SUS _) as sort -> DatatypeTerm.mk_dummy mk_dummy to_old_sort sort
    | SRef sort -> mk_app (mk_ref sort) @@ mk_dummy sort
    | _ -> failwith @@ "unknown sort"

  let random_term_of bound = function
    | BoolTerm.SBool -> mk_bool @@ Random.bool ()
    | IntTerm.SInt -> mk_int @@ Z.of_int (Random.int ((2 * bound) + 1) - bound)
    | RealTerm.SReal ->
        let fb = float_of_int bound in
        mk_real @@ Q.of_float @@ Random.float_range (-.fb) fb
    | data (*ToDo*) -> mk_dummy data

  (** Models *)

  let remove_dontcare_elem ((x, s), v) =
    match v with None -> (x, mk_dummy s) | Some term -> (x, term)

  let remove_dontcare = List.map ~f:remove_dontcare_elem

  (** Printing *)

  let str_of_formula exi_senv uni_senv term =
    LogicOld.Formula.str_of @@ Evaluator.simplify
    @@ to_old_fml exi_senv uni_senv term

  let str_of_term exi_senv uni_senv term =
    LogicOld.Term.str_of @@ Evaluator.simplify_term
    @@ to_old_trm exi_senv uni_senv term

  (** Transformation *)

  let simplify_formula exi_senv uni_senv t =
    try
      let param_senv, phi = let_lam t in
      let uni_senv =
        Map.force_merge uni_senv (Map.Poly.of_alist_exn param_senv)
      in
      let ph = Common.PhaseTime.with_phase in
      ph "sf-to-old" (fun () -> to_old_fml exi_senv uni_senv phi)
      |> (fun x -> ph "sf-simplify" (fun () -> Evaluator.simplify x))
      |> (fun x -> ph "sf-of-old" (fun () -> of_old_formula x))
      |> mk_lambda param_senv
    with e when not (Common.Timer.is_async e) -> (
      (* [let_lam] peeling is a heuristic; if the plain conversion fails as
         well, report the first failure, not the retry's *)
      try to_old_fml exi_senv uni_senv t |> Evaluator.simplify |> of_old_formula
      with exn_ when not (Common.Timer.is_async exn_) -> raise e)

  let simplify_term exi_senv uni_senv t =
    try
      let param_senv, phi = let_lam t in
      let uni_senv =
        Map.force_merge uni_senv (Map.Poly.of_alist_exn param_senv)
      in
      to_old_trm exi_senv uni_senv phi
      |> Evaluator.simplify_term |> of_old_term |> mk_lambda param_senv
    with e when not (Common.Timer.is_async e) -> (
      try
        to_old_trm exi_senv uni_senv t |> Evaluator.simplify_term |> of_old_term
      with exn_ when not (Common.Timer.is_async exn_) -> raise e)
end

let of_old_sort_env_list = List.map ~f:ExtTerm.of_old_sort_bind
let of_old_sort_env_map = Map.Poly.map ~f:ExtTerm.of_old_sort
let of_old_sort_env_set = Set.Poly.map ~f:ExtTerm.of_old_sort_bind
let to_old_sort_env_list = List.map ~f:ExtTerm.to_old_sort_bind
let to_old_sort_env_map = Map.Poly.map ~f:ExtTerm.to_old_sort
let mk_old_dummy = ExtTerm.to_old_sort >> LogicOld.Term.mk_dummy
let to_old_dummies = Map.Poly.map ~f:mk_old_dummy

(* [select_constant_cases t] is [t] with every application
   [case_n k b_0 .. b_(n-1)] whose selector [k] is an integer literal with
   [0 <= k < n] replaced by its branch [b_k] (after the same replacement inside
   it).  This is the rule the simplifier applies to such a case
   ([Evaluator.simplify_case_parts]), so the result denotes the same value as
   [t] in every model.

   Contract: the result is equal to [t] in every model; no binder is renamed
   or crossed by a substitution (a branch is a subterm already in scope), so
   nothing can be captured; a case whose selector is not an in-range literal,
   or that is applied to more arguments than its branches, is kept (its
   branches still reduced); and every subterm in which no reducible case
   occurs is returned physically, so a term without one is returned as it
   is.

   Why: a function template whose result is chosen among the hypothesis
   space's terms by a selector parameter is [case_(m+1) sel default t_1 ..
   t_m], and a candidate instantiates [sel] with a literal but keeps all [m]
   branches; with thousands of terms every application of the candidate in a
   clause carries them all through substitution, conversion and
   simplification, which reduce them to one. *)
let select_constant_cases =
  let rec go t =
    match t with
    | Var _ | Con _ -> t
    | App _ -> (
        let h, args = Term.let_apps t in
        match (h, args) with
        | TyApp (Con (IntTerm.Case n, _), _, _), sel :: branches
          when List.length branches = n -> (
            let sel' = go sel in
            match sel' with
            | Con (IntTerm.Int k, _) when Z.(leq zero k && lt k (of_int n)) ->
                go (List.nth_exn branches (Z.to_int k))
            | _ -> rebuild t h (sel :: branches) (h :: sel' :: List.map branches ~f:go))
        | _ -> rebuild t h args (go h :: List.map args ~f:go))
    | Bin (b, x, s, body, info) ->
        let body' = go body in
        if phys_equal body body' then t else Bin (b, x, s, body', info)
    | Let (x, s, t1, t2, info) ->
        let t1' = go t1 and t2' = go t2 in
        if phys_equal t1 t1' && phys_equal t2 t2' then t
        else Let (x, s, t1', t2', info)
    | TyApp (t1, s, info) ->
        let t1' = go t1 in
        if phys_equal t1 t1' then t else TyApp (t1', s, info)
    | TyLam (sv, t1, info) ->
        let t1' = go t1 in
        if phys_equal t1 t1' then t else TyLam (sv, t1', info)
  (* [t] = [h args]; [h' :: args'] are the reduced parts *)
  and rebuild t h args = function
    | h' :: args' ->
        if phys_equal h h' && List.for_all2_exn args args' ~f:phys_equal then t
        else Term.mk_apps h' args'
    | [] -> assert false
  in
  go

(* READING A MODEL OF THE NEW TERM LANGUAGE: by name AND sort, as
   [LogicOld.model_find] (whose comment states why: a pooled solver context
   holds one name at several sorts, and an entry at another sort is not
   evidence about the variable asked for).  Sorts are compared as printed.

   [model_find model (x, s)]: [None] when no entry binds [x] at a sort printing
   as [s]; otherwise [Some v] for the first such entry ([v = None]: declared,
   unassigned). *)
let model_find (model : model) ((x, s) : sort_bind) : term option option =
  let want = lazy (ExtTerm.str_of_sort s) in
  List.find_map model ~f:(fun ((y, s'), v) ->
      if
        Stdlib.(x = y)
        && (phys_equal s s' || String.(ExtTerm.str_of_sort s' = Lazy.force want))
      then Some v
      else None)

(* [model_table model]: [model_find] precomputed for many lookups.  Keyed by
   the variable and its printed sort; [Hashtbl.add] never replaces a key, so a
   later duplicate is ignored as [model_find] ignores it, and
   [model_table_find (model_table model) b] equals [model_find model b] for
   every [b].  Built in one pass, so a lookup per variable costs a hash rather
   than a scan of the model. *)
let model_table (model : model) :
    (Ident.tvar * string, term option) Hashtbl.t =
  let tbl = Hashtbl.Poly.create ~size:(List.length model) () in
  List.iter model ~f:(fun ((x, s), v) ->
      ignore
        (Hashtbl.add tbl ~key:(x, ExtTerm.str_of_sort s) ~data:v
          : [ `Ok | `Duplicate ]));
  tbl

let model_table_find tbl ((x, s) : sort_bind) =
  Hashtbl.find tbl (x, ExtTerm.str_of_sort s)
