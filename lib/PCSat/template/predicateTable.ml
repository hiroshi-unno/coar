(* Template for an ordinary predicate some of whose integer arguments range
   over a finite set of literals (the [positions], as the finite-domain
   inference reads them off the clauses): a conjunction of lookup tables,
   each keyed by the arguments at one GROUP of those positions and filled
   lazily from the examples.

     candidate(ks, xs)  =  /\ over groups g.
                             \/ over tuples t in T_g.  ks_g = t  /\  phi_{g,t}(xs)

   [ks_g] are the arguments at the positions of [g], [T_g] the tuples that
   occur at those positions in the CURRENT example set's atoms of the
   predicate (positive, negative and undecided alike), and each row
   [phi_{g,t}] is an independent instance of the configured predicate
   template -- its own parameters, its own qualifier holes, its own shape --
   so examples constrain disjoint parameters per row.  A row's body is a
   formula over all the predicate's arguments, the keys included (an affine
   atom may mention a key as an integer); only qualifiers and terms that
   mention a key are left out of its hypothesis space, a key being constant
   within a row.  A group with no position ([]) has the one row [()] and no
   key: its row is a conjunct shared by every control tuple.

   Two layouts are used:
   - one group holding every position (the whole tuple): a case split on
     the whole control tuple, which for an interleaving of threads grows as
     the product of the threads' control positions;
   - one group per position (and optionally the keyless group): the
     candidate looks at one thread's control position at a time, the shape
     of an Owicki-Gries proof outline, and its size is the SUM over the
     positions of the values each takes.  A relation that needs two
     positions at once is written by a pair group, added when the
     per-position template keeps failing ([pairs]); a relation that counts
     positions holding a value (a shared counter equal to the number of
     threads past their increment) by the indicator terms
     ([indicator_classes]): [sum over p in P. ite(k_p = d, 1, 0)], offered
     to rows as ordinary integer terms of their affine atoms.

   A tuple of a group that no example holds yet ([unseen_true]): its group
   conjunct is false by default -- the candidate is false at every control
   tuple some position of which takes a value no example has reached, as an
   inductive invariant learnt from reachable states is, and no row has to be
   learnt for a control value that is never reached (an error location
   only ever appears in a negative example); [unseen_true] makes it true
   instead (the group says nothing there).  Either way a tuple the proof
   needs reaches the table through the validator's counterexample, whose
   atom holds it.

   Class rows ([classes], off when empty): positions in one class (threads
   running one function, recognised by equal literal sets) share their rows.
   The class's first position is its representative r; the table keeps one
   row per value d seen at ANY member, instantiated at every member p by the
   argument permutation sigma_p that swaps p with r and the arguments p owns
   with those r owns:

     group [p]'s conjunct  =  \/ over d seen in the class.
                                k_p = d  /\  phi_{r,d}(sigma_p(xs), role_p)

   with [role_p] the member's position index, given to the row as one more
   integer parameter when [class_role] is set (thread-specific constants such
   as "the lock holds my id + 1" are affine in it).  So the coefficients to
   learn and the rows to create do not grow with the class: an example of
   one thread at d constrains the same parameters as an example of another
   at d, and a value one thread has reached has a row at every thread.  An
   instance's qualifier holes are fresh holes over the permuted qualifiers
   bound to the SAME selector parameters, so the instances agree on which
   qualifiers the row keeps.  Main's positions (classes of one) keep their
   own rows.  The class rows see the key qualifiers of the positions outside
   the class only and none of the qualifiers that mention a member's control
   position or another member's owned arguments, since those are what the
   swap does not carry to the other members consistently.

   Soundness: this is a template and nothing more.  Every candidate it
   proposes is checked against the clauses by the validator like any other
   candidate, so no wrong verdict can come from it; what the table decides is
   only which candidates are proposed and how fast the search reaches one.
   A proof that has no candidate of this shape costs a timeout or unknown,
   never an answer.

   Growth on failure: an unsat core names an example constraint, and the
   constraint of an atom whose finite-domain arguments are literals is
   attributed to the row of each group at that atom's tuple
   ([At (g, t, label)], computed by the solution template through
   [Table.row_labels]), so only the rows the core blames grow; a label for
   every row ([All label], this module's own [Shape] and the timeout label)
   reaches every row.  A row blamed at a tuple the table has no row for yet
   is created, so that the next generation covers the tuple.  The rows'
   parameters are drawn fresh by each row's own generation, so they are
   pairwise disjoint. *)
open Core
open Common
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld
open Function

type parameter_update_type +=
  | At of int list * Z.t list * parameter_update_type
        (** a row's own label: the row of the group (its positions) at the tuple
            takes the label *)
  | All of parameter_update_type  (** every row takes the label *)

(** When to add a pair group: [Pairs_never]; or [Pairs_after_failures (n, m)]:
    after every [n] failures of the template (calls of [update_with_labels]),
    add at most [m] groups [[p; q]], [p < q], over the positions whose singleton
    rows the latest failure blamed (over all positions when it blamed fewer than
    two), in order, skipping pairs already present. *)
type pair_policy = Pairs_never | Pairs_after_failures of int * int

type position_class = {
  members : int list;
  swaps : (int * (int * int) list) list;
}
(** A class of finite-domain positions whose rows are shared ([classes]):
    [members] ascending, at least two, the first the representative; [swaps]
    gives for each member [p] the argument positions it swaps with the
    representative's: [(i, j)] pairs, [i] the representative's argument and [j]
    the member's, [(r, p)] among them for every [p <> r]. The permutation of a
    member is an involution and the representative's is the identity (no pairs).
*)

module type TableType = sig
  val positions : int list
  (** the finite-domain argument positions, ascending, 0-based *)

  val groups : int list list
  (** the initial groups, each an ascending sublist of [positions]; [[]] is the
      keyless shared conjunct *)

  val tuples : unit -> Z.t list list
  (** the tuples at [positions] in the current examples' atoms of the predicate,
      each as long as [positions] *)

  val member : unit -> (module Function.Type)
  (** a fresh instance of the row template *)

  val row_labels : (Z.t list -> parameter_update_type list) ref
  (** written by this module: the labels the core gives an example atom at a
      tuple (at [positions]), one per group *)

  val row_count : (Z.t list list -> int) ref
  (** written by this module: how many rows the given tuples (at [positions])
      need under the current groups *)

  val unseen_true : bool
  (** a group's conjunct at a tuple no row has: [true] if set, else [false] *)

  val pairs : pair_policy

  val indicator_classes : (int list * Z.t list) list
  (** the indicator terms: for a class [(ps, ds)] and each [d] in [ds], the
      integer term [sum over p in ps. ite(k_p = d, 1, 0)] *)

  val indicator_qualifiers : int
  (** [n > 0]: the rows offered the indicator terms are also offered the
      qualifiers [x = i_1 + ... + i_m], [1 <= m <= n], for each integer
      parameter [x] at no finite-domain position and each set of [m] distinct
      indicator terms [i_j]: a counter equal to the number of threads past one
      of at most [n] locations, chosen by a qualifier hole rather than built
      from affine coefficients; [0]: none *)

  val key_qualifiers : bool
  (** offer a row of group [g] the qualifiers [k = d] for each position [k] not
      in [g] and each [d] in [k]'s [position_literals]: the control relations
      between threads (a thread not yet created while main is before the create)
      that a per-position row needs; without them a row can mention another
      position only through an affine atom *)

  val position_literals : (int * Z.t list) list
  (** per finite-domain position, the literals the clauses give it *)

  val indicators_in_all_rows : bool
  (** [true]: every row is offered the indicator terms; [false]: the keyless row
      only (every row when there is no keyless group) *)

  val shared_shape : bool
  (** [true]: the rows keep one shape -- every label reaches every row and a new
      row is brought to the shape the others have; [false]: a row grows only on
      its own labels, and a new row starts at the configured shape *)

  val classes : position_class list
  (** the classes whose rows are shared, disjoint, each a subset of [positions]
      whose singleton groups are in [groups]; [[]]: every position has rows of
      its own *)

  val class_role : bool
  (** with [classes]: give a class row the member's position index as one more
      integer parameter *)

  val verbose : bool
end

module Make (Table : TableType) (Arg : PredicateDNF.ArgType) : Function.Type =
struct
  module Debug =
    Debug.Make ((val Debug.Config.(if Table.verbose then enable else disable)))

  let _ = Debug.set_id Arg.id
  let tuple_equal = List.equal Z.equal
  let group_equal = List.equal Int.equal
  let key_equal (g, t) (g', t') = group_equal g g' && tuple_equal t t'

  let str_of_tuple t =
    "(" ^ String.concat ~sep:"," (List.map t ~f:Z.to_string) ^ ")"

  let str_of_group g =
    "[" ^ String.concat ~sep:"," (List.map g ~f:string_of_int) ^ "]"

  let str_of_key (g, t) = str_of_group g ^ "=" ^ str_of_tuple t

  (* the groups, initial ones first, pair groups in order of addition *)
  let groups = (* global-ok: one per [Make] instance *) ref Table.groups

  (* the projection of a tuple at [Table.positions] onto the group [g] *)
  let project g t =
    let assoc = List.zip_exn Table.positions t in
    List.map g ~f:(fun p -> List.Assoc.find_exn assoc p ~equal:Int.equal)

  let keys_of_tuple t = List.map !groups ~f:(fun g -> (g, project g t))

  (* class rows ([Table.classes]); every use below is under [class_mode] *)
  let class_mode = not (List.is_empty Table.classes)

  let class_of_position p =
    List.find Table.classes ~f:(fun c -> List.mem c.members p ~equal:Int.equal)

  (* the class of a group that is a member's singleton *)
  let class_of_group = function [ p ] -> class_of_position p | _ -> None

  (* Contract (class mode): the key a row is stored under -- a member's
     singleton group goes to its class representative's, any other key is
     unchanged; idempotent. *)
  let canon ((g, t) as key) =
    match class_of_group g with
    | Some c -> ([ List.hd_exn c.members ], t)
    | None -> key

  (* the role parameter of the class rows, made only when it is used, so
     that the off path draws no fresh name *)
  let role_param =
    if class_mode && Table.class_role then
      Some (Ident.mk_fresh_tvar ~prefix:(Some "role") (), T_int.SInt)
    else None

  (* the rows, in order of creation; a row is never removed *)
  let rows = (* global-ok: one per [Make] instance *) ref []

  (* the prototype answers the questions that are about the row template's
     configuration rather than about a row: the hypothesis space it reads,
     the labels it accepts *)
  let proto : (module Function.Type) = Table.member ()
  let row_of key = List.Assoc.find !rows key ~equal:key_equal

  (* under [shared_shape], the label sets applied so far since the last
     restart, oldest first: a new row replays them to reach the others' shape *)
  let history = (* global-ok: one per [Make] instance *) ref []

  let add_row key =
    match row_of key with
    | Some m -> m
    | None ->
        let ((module M : Function.Type) as m) = Table.member () in
        if Table.shared_shape then List.iter !history ~f:M.update_with_labels;
        rows := !rows @ [ (key, m) ];
        m

  let iter_rows f = List.iter !rows ~f:(fun (_, m) -> f m)

  (* the keyless group's one row exists from the start *)
  let () =
    if List.exists !groups ~f:List.is_empty then ignore (add_row ([], []))

  (* the shape label of the row template, known once a row was generated;
     [Shape] before that, which every template accepts *)
  let row_shape_label = (* global-ok: one per [Make] instance *) ref Shape

  let () =
    Table.row_labels :=
      fun t ->
        List.map (keys_of_tuple t) ~f:(fun (g, t) ->
            At (g, t, !row_shape_label))

  let () =
    Table.row_count :=
      fun ts ->
        List.length
        @@ List.dedup_and_sort
             ~compare:
               (Tuple2.compare ~cmp1:(List.compare Int.compare)
                  ~cmp2:(List.compare Z.compare))
        @@
        if class_mode then
          List.concat_map ts ~f:(fun t -> List.map (keys_of_tuple t) ~f:canon)
        else List.concat_map ts ~f:keys_of_tuple

  let name_of () = Arg.name

  let kind_of () =
    let (module P : Function.Type) = proto in
    sprintf "tuple table of %s" (P.kind_of ())

  let kind = Kind.Ord
  let flexible = false
  let sort_of () = Sort.mk_fun @@ Arg.sorts @ [ T_bool.SBool ]
  let params_of () = sort_env_list_of_sorts Arg.sorts

  let show_state ?config labels =
    iter_rows (fun (module M : Function.Type) -> M.show_state ?config labels)

  let str_of () =
    sprintf "tuple table at positions [%s], groups %s, with %d rows:\n%s"
      (String.concat ~sep:"," (List.map Table.positions ~f:string_of_int))
      (String.concat ~sep:" " (List.map !groups ~f:str_of_group))
      (List.length !rows)
      (String.concat ~sep:""
      @@ List.map !rows ~f:(fun (key, (module M : Function.Type)) ->
          sprintf "row %s:\n%s\n" (str_of_key key) (M.str_of ())))

  let in_space () =
    List.for_all !rows ~f:(fun (_, (module M : Function.Type)) -> M.in_space ())

  let adjust_quals_terms qt =
    let (module P : Function.Type) = proto in
    P.adjust_quals_terms qt

  let update_hspace hspace =
    let (module P : Function.Type) = proto in
    P.update_hspace hspace

  let kind_cert_template () = None

  (* the indicator terms over the parameters [params] (the hypothesis
     space's, by position) *)
  let indicator_terms params =
    List.concat_map Table.indicator_classes ~f:(fun (ps, ds) ->
        List.map ds ~f:(fun d ->
            match
              List.map ps ~f:(fun p ->
                  let x, s = List.nth_exn params p in
                  T_bool.ifte
                    (Formula.eq (Term.mk_var x s) (T_int.mk_int d))
                    (T_int.one ()) (T_int.zero ()))
            with
            | [] -> T_int.zero ()
            | t :: ts -> T_int.mk_sum t ts))

  (* Contract: the result binds the hypothesis space's parameters and is the
     conjunction over the groups of the disjunction over the group's rows of
     [ks_g = t /\ body_{g,t}] (the keyless group: its row's body alone), with
     [unseen_true] a further disjunct [ks_g] differs from every row's tuple;
     [body_{g,t}] is the row's template body under the same binders; the
     parameters and holes are the rows' (pairwise disjoint); each row's
     bound constraints carry the row's own label.  Rows are created for the
     tuples [Table.tuples ()] reports before generating, so every tuple of
     the current examples has a row in every group.  Each row sees the
     hypothesis space without the qualifiers and terms that mention one of
     its own group's keys, plus the key qualifiers and the indicator terms
     where configured.  In class mode a member's group has instead one
     disjunct per row of its class (stored under the representative's
     group), [k_p = t /\ instance_p(body_{r,t})], so every member has a
     disjunct at every value any member's example holds; a class row's
     selector and coefficient parameters are shared by its instances and its
     holes are replaced by each instance's own (the holes returned are those
     in the result); its bound constraints are stated once, with the
     representative's label. *)
  let gen_template ~ucore (hspace : HypSpace.hspace) =
    if class_mode then
      List.iter (Table.tuples ()) ~f:(fun t ->
          List.iter (keys_of_tuple t) ~f:(fun key ->
              ignore (add_row (canon key))))
    else
      List.iter (Table.tuples ()) ~f:(fun t ->
          List.iter (keys_of_tuple t) ~f:(fun key -> ignore (add_row key)));
    let k_of p = List.nth_exn hspace.params p in
    let var_of p = fst (k_of p) in
    let indicator_ts = indicator_terms hspace.params in
    let indicator_quals =
      let rec subsets n = function
        | [] -> [ [] ]
        | t :: rest ->
            let without = subsets n rest in
            if n <= 0 then without
            else List.map (subsets (n - 1) rest) ~f:(List.cons t) @ without
      in
      let sums =
        List.filter_map (subsets Table.indicator_qualifiers indicator_ts)
          ~f:(function
          | [] -> None
          | t :: ts -> Some (T_int.mk_sum t ts))
      in
      List.concat_mapi hspace.params ~f:(fun p (x, s) ->
          if
            Term.is_int_sort s
            && not (List.mem Table.positions p ~equal:Int.equal)
          then List.map sums ~f:(fun sum -> Formula.eq (Term.mk_var x s) sum)
          else [])
    in
    let has_keyless = List.exists !groups ~f:List.is_empty in
    (* the hypothesis space of the rows of group [g]: without the qualifiers
       and terms that mention one of [g]'s own keys (constant within a row);
       with [key_qualifiers], [k = d] for every other position [k] and every
       literal [d] the clauses give it (a row says where the other threads
       are); with the indicator terms and their qualifiers where configured *)
    let hspace_of_group_uncached g =
      let own = Set.Poly.of_list (List.map g ~f:var_of) in
      let mentions_own tvs = not (Set.are_disjoint tvs own) in
      let key_quals =
        if Table.key_qualifiers then
          List.concat_map Table.position_literals ~f:(fun (p, ds) ->
              if List.mem g p ~equal:Int.equal then []
              else
                let x, s = k_of p in
                List.map ds ~f:(fun d ->
                    Formula.eq (Term.mk_var x s) (T_int.mk_int d)))
        else []
      in
      let with_ind =
        Table.indicators_in_all_rows || (not has_keyless) || List.is_empty g
      in
      {
        hspace with
        quals =
          Set.Poly.union_list
            [
              Set.filter hspace.quals ~f:(fun q ->
                  not (mentions_own (Formula.tvs_of q)));
              Set.Poly.of_list key_quals;
              (if with_ind then Set.Poly.of_list indicator_quals
               else Set.Poly.empty);
            ];
        terms =
          Set.union
            (Set.filter hspace.terms ~f:(fun t ->
                 not (mentions_own (Term.tvs_of t))))
            (if with_ind then Set.Poly.of_list indicator_ts else Set.Poly.empty);
      }
    in
    (* class mode: the hypothesis space of the class [c]'s rows, written in
       its representative's frame: without the qualifiers and terms that
       mention a member's control position or an argument a member other
       than the representative owns (the swap carries neither to the other
       members consistently); the key qualifiers of the positions outside
       the class only; the indicator terms and qualifiers as for any row
       (a counting term sums over the whole class, so the swap only reorders
       it); and the role parameter last among the parameters when there is
       one *)
    let hspace_of_class_uncached c =
      let excluded =
        Set.Poly.of_list @@ List.map ~f:var_of @@ c.members
        @ List.concat_map c.swaps ~f:(fun (_, pairs) ->
            List.filter_map pairs ~f:(fun (_, j) ->
                if List.mem c.members j ~equal:Int.equal then None else Some j))
      in
      let mentions_excluded tvs = not (Set.are_disjoint tvs excluded) in
      let key_quals =
        if Table.key_qualifiers then
          List.concat_map Table.position_literals ~f:(fun (p, ds) ->
              if List.mem c.members p ~equal:Int.equal then []
              else
                let x, s = k_of p in
                List.map ds ~f:(fun d ->
                    Formula.eq (Term.mk_var x s) (T_int.mk_int d)))
        else []
      in
      let with_ind = Table.indicators_in_all_rows || not has_keyless in
      {
        hspace with
        params = hspace.params @ Option.to_list role_param;
        quals =
          Set.Poly.union_list
            [
              Set.filter hspace.quals ~f:(fun q ->
                  not (mentions_excluded (Formula.tvs_of q)));
              Set.Poly.of_list key_quals;
              (if with_ind then Set.Poly.of_list indicator_quals
               else Set.Poly.empty);
            ];
        terms =
          Set.union
            (Set.filter hspace.terms ~f:(fun t ->
                 not (mentions_excluded (Term.tvs_of t))))
            (if with_ind then Set.Poly.of_list indicator_ts else Set.Poly.empty);
      }
    in
    let cache = ref [] in
    let hspace_of (g, _) =
      match List.Assoc.find !cache g ~equal:group_equal with
      | Some h -> h
      | None ->
          let h =
            match if class_mode then class_of_group g else None with
            | Some c -> hspace_of_class_uncached c
            | None -> hspace_of_group_uncached g
          in
          cache := (g, h) :: !cache;
          h
    in
    if Option.is_none ucore then
      Debug.print
      @@ lazy
           (sprintf "[%s] tuple table: %d rows in groups %s: %s"
              (Ident.name_of_tvar Arg.name)
              (List.length !rows)
              (String.concat ~sep:" " (List.map !groups ~f:str_of_group))
              (String.concat ~sep:" " (List.map !rows ~f:(fst >> str_of_key))));
    let binders = Logic.of_old_sort_env_list hspace.params in
    let gens =
      List.map !rows ~f:(fun (key, (module M : Function.Type)) ->
          (key, M.gen_template ~ucore (hspace_of key)))
    in
    (match gens with
    | (_, ((label, _), _, _, _)) :: _ -> row_shape_label := label
    | [] -> ());
    let body_of pred =
      let xs, body = Logic.Term.let_lam pred in
      if not (List.equal (fun (x, _) (y, _) -> Ident.tvar_equal x y) xs binders)
      then failwith "PredicateTable: a row binds different parameters";
      body
    in
    let k_logic p = Logic.ExtTerm.mk_var (fst (k_of p)) in
    (* class mode: [instance p perm (pred, holes)] is the class row [pred]
       (over the parameters, the role parameter last when there is one) at
       the member [p] whose argument permutation is [perm]:
       [fun xs -> pred(perm(xs), p)], with each of the row's holes [h]
       replaced by a fresh hole [h'] whose qualifiers are [h]'s with the
       arguments permuted (and the role fixed at [p]) and whose selector
       parameters are [h]'s own.  Assumes [pred] applies each hole to its
       binders in order, as the row templates build it.  Guarantees: the
       result is a formula over [binders] and holes applied to [binders] in
       order, the new holes paired with their qualifiers (over the
       predicate's parameters, without the role). *)
    let instance p perm (pred, holes) =
      let xs, body = Logic.Term.let_lam pred in
      let expected =
        binders @ Logic.of_old_sort_env_list (Option.to_list role_param)
      in
      if
        not (List.equal (fun (x, _) (y, _) -> Ident.tvar_equal x y) xs expected)
      then failwith "PredicateTable: a class row binds different parameters";
      let n = List.length binders in
      let renamed =
        List.map holes ~f:(fun (h, quals) ->
            (h, Ident.mk_fresh_tvar ~prefix:(Some "hole") (), quals))
      in
      let rec rename_holes t =
        let head, args = Logic.Term.let_apps t in
        match head with
        | Logic.Var (h, _)
          when (not (List.is_empty args))
               && List.exists renamed ~f:(fun (h0, _, _) ->
                   Ident.tvar_equal h0 h) ->
            let _, h', _ =
              List.find_exn renamed ~f:(fun (h0, _, _) -> Ident.tvar_equal h0 h)
            in
            (* [h(args)] becomes [h'(args at perm)], so that after the
               parameters are permuted below it reads [h'(xs)] *)
            Logic.Term.mk_apps (Logic.Term.mk_var h')
              (List.init n ~f:(fun j -> List.nth_exn args (perm j)))
        | _ -> (
            match t with
            | Logic.App (t1, t2, info) ->
                Logic.App (rename_holes t1, rename_holes t2, info)
            | Logic.Bin (b, x, s, t1, info) ->
                Logic.Bin (b, x, s, rename_holes t1, info)
            | Logic.Let (x, s, t1, t2, info) ->
                Logic.Let (x, s, rename_holes t1, rename_holes t2, info)
            | Logic.TyApp (t1, s, info) -> Logic.TyApp (rename_holes t1, s, info)
            | Logic.TyLam (sv, t1, info) ->
                Logic.TyLam (sv, rename_holes t1, info)
            | Logic.Var _ | Logic.Con _ -> t)
      in
      let role_value = Z.of_int p in
      let sub_new =
        Map.Poly.of_alist_exn
        @@ List.filter_map (List.init n ~f:Fn.id) ~f:(fun j ->
            if perm j = j then None
            else Some (fst (k_of j), Logic.ExtTerm.mk_var (fst (k_of (perm j)))))
        @ List.map (Option.to_list role_param) ~f:(fun (r, _) ->
            (r, Logic.ExtTerm.mk_int role_value))
      in
      let sub_old =
        Map.Poly.of_alist_exn
        @@ List.filter_map (List.init n ~f:Fn.id) ~f:(fun j ->
            if perm j = j then None
            else
              let x, _ = k_of j and y, s = k_of (perm j) in
              Some (x, Term.mk_var y s))
        @ List.map (Option.to_list role_param) ~f:(fun (r, _) ->
            (r, T_int.mk_int role_value))
      in
      let body' = Logic.Term.subst sub_new (rename_holes body) in
      let holes' =
        List.map renamed ~f:(fun (_, h', quals) ->
            ( h',
              List.map quals ~f:(fun (key, (_, phi)) ->
                  (key, (hspace.params, Formula.subst sub_old phi))) ))
      in
      (body', holes')
    in
    (* class mode: the instances of each class row at each member, keyed by
       the member's singleton group and the row's tuple *)
    let instances =
      if not class_mode then []
      else
        List.concat_map gens ~f:(fun ((g, t), ((_, pred), _, _, holes)) ->
            match class_of_group g with
            | None -> []
            | Some c ->
                List.map c.members ~f:(fun p ->
                    let pairs =
                      Option.value ~default:[]
                        (List.Assoc.find c.swaps p ~equal:Int.equal)
                    in
                    let perm j =
                      match
                        List.find_map pairs ~f:(fun (a, b) ->
                            if a = j then Some b
                            else if b = j then Some a
                            else None)
                      with
                      | Some j' -> j'
                      | None -> j
                    in
                    (([ p ], t), instance p perm (pred, holes))))
    in
    let conjuncts_of_class g =
      let rows_g =
        List.filter instances ~f:(fun ((g', _), _) -> group_equal g g')
      in
      let disjuncts =
        List.map rows_g ~f:(fun ((_, t), (body, _)) ->
            let eqs =
              List.map2_exn g t ~f:(fun p v ->
                  Logic.ExtTerm.(eq_of SInt (k_logic p) (mk_int v)))
            in
            Logic.BoolTerm.and_of (eqs @ [ body ]))
      in
      let unseen =
        if Table.unseen_true then
          [
            Logic.BoolTerm.and_of
            @@ List.map rows_g ~f:(fun ((_, t), _) ->
                Logic.BoolTerm.or_of
                @@ List.map2_exn g t ~f:(fun p v ->
                    Logic.ExtTerm.(neq_of SInt (k_logic p) (mk_int v))));
          ]
        else []
      in
      Logic.BoolTerm.or_of (disjuncts @ unseen)
    in
    let conjuncts =
      List.map !groups ~f:(fun g ->
          match if class_mode then class_of_group g else None with
          | Some _ -> conjuncts_of_class g
          | None ->
              let rows_g =
                List.filter gens ~f:(fun ((g', _), _) -> group_equal g g')
              in
              let disjuncts =
                List.map rows_g ~f:(fun ((_, t), ((_, pred), _, _, _)) ->
                    let eqs =
                      List.map2_exn g t ~f:(fun p v ->
                          Logic.ExtTerm.(eq_of SInt (k_logic p) (mk_int v)))
                    in
                    Logic.BoolTerm.and_of (eqs @ [ body_of pred ]))
              in
              let unseen =
                if Table.unseen_true && not (List.is_empty g) then
                  [
                    Logic.BoolTerm.and_of
                    @@ List.map rows_g ~f:(fun ((_, t), _) ->
                        Logic.BoolTerm.or_of
                        @@ List.map2_exn g t ~f:(fun p v ->
                            Logic.ExtTerm.(neq_of SInt (k_logic p) (mk_int v))));
                  ]
                else []
              in
              Logic.BoolTerm.or_of (disjuncts @ unseen))
    in
    let pred = Logic.Term.mk_lambda binders (Logic.BoolTerm.and_of conjuncts) in
    let constrs =
      List.concat_map gens ~f:(fun ((g, t), (_, cs, _, _)) ->
          List.map cs ~f:(fun (hard, l, c) ->
              (* the row's label goes to the row, and a bound its atoms need
                 stays recognisable as one ([Function.with_atom_bounds]) *)
              match l with
              | BoundOfSingleTermAtoms l ->
                  (hard, BoundOfSingleTermAtoms (At (g, t, l)), c)
              | l -> (hard, At (g, t, l), c)))
    in
    let senv =
      List.fold gens ~init:Map.Poly.empty ~f:(fun acc (_, (_, _, senv, _)) ->
          Map.force_merge acc senv)
    in
    let holes =
      if class_mode then
        List.concat_map gens ~f:(fun ((g, _), (_, _, _, holes)) ->
            match class_of_group g with None -> holes | Some _ -> [])
        @ List.concat_map instances ~f:(fun (_, (_, holes)) -> holes)
      else List.concat_map gens ~f:(fun (_, (_, _, _, holes)) -> holes)
    in
    ((All !row_shape_label, pred), constrs, senv, holes)

  (* the labels of each row: [At] to its row (created when absent, while its
     group exists), [All] and the labels every template accepts to every
     row; under [shared_shape], every label to every row *)
  let route labels =
    let all =
      Set.Poly.filter_map labels ~f:(function
        | All l -> Some l
        | (Shape | TimeOut | QualDep) as l -> Some l
        | At (g, t, l) ->
            if List.mem !groups g ~equal:group_equal then
              if class_mode then ignore (add_row (canon (g, t)))
              else ignore (add_row (g, t));
            if Table.shared_shape then Some l else None
        | _ ->
            (* another template module's label: excluded by the contract of
               [Function.Type.update_with_labels] *)
            assert false)
    in
    List.map !rows ~f:(fun (key, m) ->
        let own =
          if Table.shared_shape then Set.Poly.empty
          else
            Set.Poly.filter_map labels ~f:(function
              | At (g', t', l)
                when if class_mode then key_equal key (canon (g', t'))
                     else key_equal key (g', t') ->
                  Some l
              | _ -> None)
        in
        (m, Set.union own all))

  let actions_of labels =
    List.concat_map (route labels) ~f:(fun ((module M : Function.Type), ls) ->
        if Set.is_empty ls then [] else M.actions_of ls)

  (* failures of the template since the last pair refinement *)
  let failures = (* global-ok: one per [Make] instance *) ref 0

  (* [Table.pairs]: after the configured number of failures, add pair
     groups over the positions of the singleton groups the labels blame.
     A new group's rows are made at the next generation, from the tuples. *)
  let refine_with_pairs labels =
    match Table.pairs with
    | Pairs_never -> ()
    | Pairs_after_failures (n, m) ->
        incr failures;
        if !failures >= n then (
          failures := 0;
          let blamed =
            List.dedup_and_sort ~compare:Int.compare
            @@ Set.to_list
            @@ Set.Poly.filter_map labels ~f:(function
              | At ([ p ], _, _) -> Some p
              | _ -> None)
          in
          let ps =
            if List.length blamed >= 2 then blamed else Table.positions
          in
          let candidates =
            List.concat_mapi ps ~f:(fun i p ->
                List.filter_mapi ps ~f:(fun j q ->
                    if
                      i < j
                      && not (List.mem !groups [ p; q ] ~equal:group_equal)
                    then Some [ p; q ]
                    else None))
          in
          let added = List.take candidates m in
          if not (List.is_empty added) then (
            Common.PhaseTime.event "synthesis/tuple-table-pairs";
            Debug.print
            @@ lazy
                 (sprintf "[%s] tuple table: pair groups added: %s"
                    (Ident.name_of_tvar Arg.name)
                    (String.concat ~sep:" " (List.map added ~f:str_of_group)));
            groups := !groups @ added))

  let update_with_labels labels =
    let routed = route labels in
    (if Table.shared_shape then
       match routed with
       | (_, ls) :: _ when not (Set.is_empty ls) -> history := !history @ [ ls ]
       | _ -> ());
    List.iter routed ~f:(fun ((module M : Function.Type), ls) ->
        if not (Set.is_empty ls) then M.update_with_labels ls);
    refine_with_pairs labels

  let rl_action labels =
    List.iter (route labels) ~f:(fun ((module M : Function.Type), ls) ->
        M.rl_action ls)

  let coeff_labels, const_labels =
    let (module P : Function.Type) = proto in
    ( List.map P.coeff_labels ~f:(fun l -> All l),
      List.map P.const_labels ~f:(fun l -> All l) )

  let restart () =
    history := [];
    iter_rows (fun (module M : Function.Type) -> M.restart ())

  let update_with_solution _ = failwith "not implemented"
  let sync _thre = assert false

  (* the rows' templates may read the generated qualifiers; [true] is the
     answer that is always safe *)
  let reads_generated_qualifiers () = true

  let reads_learned_qualifiers () = true
end
