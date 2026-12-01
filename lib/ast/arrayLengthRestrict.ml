(* A satisfiability attempt on an arrays-as-functions translation that lets a
   free predicate see only the LENGTH of a sequence argument.

   WHY.  A counterexample question of a candidate for a problem whose unknown
   relation takes a sequence -- represented as a product [tuple(cells, len)] of
   an array of cells and an integer length -- carries the problem's laws about
   that relation as universals over sequences: [forall s. len(s) = 0 =>
   q(x, s, x)], and a push law [forall x s e t. t = push(s, e) /\ q(x, s, y)
   /\ .. => q(x, t, y')].  After the arrays-as-functions translation [q] is a
   free function symbol, so the question asks the solver to FIND an
   interpretation of [q] meeting universals that range over a sort holding an
   array.  Z3 (5.1.0) answers [unknown] there ("incomplete (theory array)"):
   model-based quantifier instantiation cannot certify a model while a bound
   variable ranges over arrays.  On 75 such questions dumped from one
   problem, the rewriting below followed by the same Z3 decided 73 [sat],
   every model checked against the original question, each in at most
   0.035 s, where the question as asked decided 11.

   THE REWRITING (on the translated formula [N], for each translated function
   [f_q] of Boolean range, some of whose argument sorts is a one-constructor
   inductive datatype that holds an array and has exactly one [Int] field,
   the length):
   R   every application [f_q(.., s, ..)] becomes [q'(.., len(s), ..)], with
       [q'] a fresh function symbol taking that [Int] in place of the product;
   then, repeated until nothing changes (at most ten rounds):
       a selector applied to a constructor is replaced by the field it selects;
       the one-point rule under a quantifier: [forall v. v <> u \/ phi] is
       [forall. phi[u/v]], and [exists v. v = u /\ phi] is [exists. phi[u/v]],
       when [v] does not occur in [u];
       O2: a bound variable of a one-constructor inductive datatype that holds
       an array becomes one bound variable per field, the variable replaced by
       the constructor applied to them;
   then once:
       O3: a bound array variable (one index, an element sort without arrays)
       that occurs only as [select(a, t)], each [t] free of [a] and of every
       variable bound between [a]'s binder and the read, becomes one bound
       element variable [c_i] per distinct index term [t_i], with the premise
       [t_i = t_j => c_i = c_j] for each pair ([=>] under [forall], a conjunct
       under [exists]); a bound array that does not occur is dropped;
   and last the arrays-as-functions translation again ([ArrayAsFun.translate]),
   since a free array that reached [f_q] only inside a product may now be read
   only by cells.  What is asked is then usually first-order over [Int], the
   uninterpreted sorts, the array-free datatypes and free functions.

   THE CLAIM: a model of the rewritten formula reads back ([read_back]) to a
   model of [N], hence (through [ArrayAsFun.read_back]) of the input question.
   The converse does not hold: [unsat] of the rewritten formula says only that
   no length-determined [q] refutes the candidate, and is never used -- the
   caller asks [N] as before.
   - R (substitution lemma).  Put [N_r = N[f_q := lambda x s y. q'(x, len s,
     y)]], beta-reduced: that is exactly R.  For any structure [M] and any
     interpretation of [q'], [M, q' |= N_r] iff [M, f_q := (x, s, y) |->
     q'(x, len(s), y) |= N], by induction on [N] (the interpretation of a term
     after substitution is the interpretation of the term under the updated
     assignment).  [f_q] is a free symbol of [N] -- a translated array
     variable -- so any interpretation of it is allowed, and the model of [N]
     is the model of [N_r] with [f_q] so defined.  [read_back] writes this
     definition down as [f_q]'s function value; [q'] itself is not listed.
   - The selector rule, the one-point rule and O2 are equivalences in every
     model of the theory of datatypes: every element of a one-constructor
     inductive datatype is that constructor applied to its fields (SMT-LIB's
     datatype semantics; the sorts are nonempty), and the one-point rule is
     the instance at [v := u] together with its converse by substitution.
   - O3, under [forall]: if the rewritten universal holds, then for any array
     [a] the values [c_i := a[t_i]] meet the premises, so the body holds at
     [a]: the rewritten formula implies the original in every model.  Under
     [exists], and for the converse under [forall]: congruent values [c_i] are
     the cells of some array -- in the standard array structure, where every
     function from the index sort to the element sort is an array.  So O3 is
     an equivalence in the standard structure.
   - The read-back of the second translation is [ArrayAsFun]'s own claim.
   HYPOTHESIS, the one the arrays-as-functions translation's [sat] direction
   already rests on: a [sat] answer of the solver is read in the standard array
   structure.  It holds when no binder of the asked formula ranges over a sort
   holding an array (a first-order model's array domains can then be enlarged
   to all functions without changing any truth value); [t.left] counts the
   binders that still do, for the caller's trace.

   The rewriting reads only [ArrayAsFun.t]; it raises nothing but asynchronous
   exceptions ([rewrite] answers [Error] on anything unexpected). *)

open Core
open Common.Ext
open LogicOld

type restricted = {
  binding : ArrayAsFun.binding;  (** the translated array [q] and its [f_q] *)
  fun_var : Ident.tvar;  (** [q'] *)
  index_sorts : Sort.t list;  (** [q']'s argument sorts *)
  lengths : (int * Datatype.t * string) list;
      (** each restricted argument position, its datatype and the name of its
          length selector *)
}

type t = {
  formula : Formula.t;  (** what is asked *)
  restricted : restricted list;
  inner : ArrayAsFun.t option;  (** the second translation, when it applied *)
  apps : int;  (** applications rewritten by R *)
  onepoint : int;
  o2 : int;
  o3 : int;  (** bound arrays replaced by cells or dropped *)
  left : int;
      (** binders of the asked formula that still range over a sort holding an
          array *)
}

(* the constructor of a one-constructor inductive datatype *)
let product_of = function
  | T_dt.SDT dt when Datatype.is_dt dt -> (
      match Datatype.conses_of dt with [ cons ] -> Some (dt, cons) | _ -> None)
  | _ -> None

let is_int_sort = function T_int.SInt -> true | _ -> false

(* the length selector of [sort]: a one-constructor inductive datatype that
   holds an array and has exactly one [Int] field *)
let length_of sort =
  if not (ArrayAsFun.has_array_sort sort) then None
  else
    match product_of sort with
    | None -> None
    | Some (dt, cons) -> (
        let fields =
          List.zip_exn
            (List.map (Datatype.sels_of_cons cons) ~f:Datatype.name_of_sel)
            (Datatype.sorts_of_cons dt cons)
        in
        match List.filter fields ~f:(fun (_, s) -> is_int_sort s) with
        | [ (sel, _) ] -> Some (dt, sel)
        | _ -> None)

let targets (tr : ArrayAsFun.t) =
  List.filter_map tr.bindings ~f:(fun (b : ArrayAsFun.binding) ->
      match b.elem_sort with
      | T_bool.SBool -> (
          let lengths =
            List.filter_mapi b.index_sorts ~f:(fun k s ->
                Option.map (length_of s) ~f:(fun (dt, sel) -> (k, dt, sel)))
          in
          match lengths with
          | [] -> None
          | _ ->
              let index_sorts =
                List.mapi b.index_sorts ~f:(fun k s ->
                    if List.exists lengths ~f:(fun (k', _, _) -> k = k') then
                      T_int.SInt
                    else s)
              in
              Some
                {
                  binding = b;
                  fun_var = Ident.mk_fresh_tvar ();
                  index_sorts;
                  lengths;
                })
      | _ -> None)

let length_at (r : restricted) k =
  List.find_map r.lengths ~f:(fun (k', dt, sel) ->
      if k = k' then Some (dt, sel) else None)

(* ---- R ---- *)

let restrict_apps (rs : restricted list) phi =
  let by_fun =
    Map.Poly.of_alist_exn
    @@ List.map rs ~f:(fun r -> (r.binding.ArrayAsFun.fun_var, r))
  in
  let count = ref 0 in
  let f t =
    if Term.is_fvar_app t then
      let g, _, _, args, info = Term.let_fvar_app t in
      match Map.Poly.find by_fun g with
      | Some r when List.length args = List.length r.index_sorts ->
          incr count;
          let args =
            List.mapi args ~f:(fun k a ->
                match length_at r k with
                | Some (dt, sel) -> T_dt.mk_sel dt sel a
                | None -> a)
          in
          Term.mk_fvar_app ~info r.fun_var r.index_sorts
            r.binding.ArrayAsFun.elem_sort args
      | _ -> t
    else t
  in
  let phi = Formula.map_term ~f phi in
  (phi, !count)

(* ---- a selector of a constructor ---- *)

let simp_sel phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp (T_dt.DTSel (sel, dt, _), [ arg ], _) as t -> (
        match T_dt.eval_select sel dt arg with
        | Some v -> v
        | None -> t
        | exception exn_ when not (Common.Timer.is_async exn_) -> t)
    | t -> t)

(* ---- the one-point rule under a quantifier ---- *)

let mem_tvar senv x = List.exists senv ~f:(fun (y, _) -> Stdlib.(x = y))

(* [v <> u] (under [forall], [neg]) or [v = u] (under [exists]) with [v]
   bound by [senv] and not in [u] *)
let defining ~neg senv part =
  let sides =
    match part with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ l; r ], _), _)
      when neg ->
        Some (l, r)
    | Formula.UnaryOp
        ( Formula.Not,
          Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _),
          _ )
      when neg ->
        Some (l, r)
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _)
      when not neg ->
        Some (l, r)
    | _ -> None
  in
  Option.bind sides ~f:(fun (l, r) ->
      let as_def v u =
        match v with
        | Term.Var (x, _, _)
          when mem_tvar senv x && not (Set.mem (Term.tvs_of u) x) ->
            Some (x, u)
        | _ -> None
      in
      match as_def l r with Some _ as d -> d | None -> as_def r l)

let rec onepoint count (phi : Formula.t) : Formula.t =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), senv, body, info) ->
      let body = onepoint count body in
      let neg = match b with Formula.Forall -> true | _ -> false in
      let split, join =
        if neg then (Formula.disjuncts_list_of, Formula.or_of)
        else (Formula.conjuncts_list_of, Formula.and_of)
      in
      let rec go senv body =
        let parts = split body in
        match
          List.find_mapi parts ~f:(fun i p ->
              Option.map (defining ~neg senv p) ~f:(fun d -> (i, d)))
        with
        | None -> Formula.mk_bind_if_bounded ~info b senv body
        | Some (i, (x, u)) ->
            incr count;
            let rest = List.filteri parts ~f:(fun j _ -> j <> i) in
            go
              (List.filter senv ~f:(fun (y, _) -> not Stdlib.(x = y)))
              (Formula.subst (Map.Poly.singleton x u) (join rest))
      in
      go senv body
  | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (onepoint count p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (onepoint count p) (onepoint count q)
  | Formula.LetFormula (x, s, d, p, info) ->
      Formula.mk_let_formula ~info x s d (onepoint count p)
  | _ -> phi

(* ---- O2 ---- *)

let rec o2 count (phi : Formula.t) : Formula.t =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), senv, body, info) ->
      let body = o2 count body in
      let senv', sub =
        List.fold senv ~init:([], []) ~f:(fun (acc, sub) (x, s) ->
            match
              if ArrayAsFun.has_array_sort s then product_of s else None
            with
            | Some (dt, cons) ->
                incr count;
                let fs =
                  List.map (Datatype.sorts_of_cons dt cons) ~f:(fun s ->
                      (Ident.mk_fresh_tvar (), s))
                in
                ( List.rev_append fs acc,
                  ( x,
                    T_dt.mk_cons dt
                      (Datatype.name_of_cons cons)
                      (List.map fs ~f:(fun (y, s) -> Term.mk_var y s)) )
                  :: sub )
            | None -> ((x, s) :: acc, sub))
      in
      let body =
        if List.is_empty sub then body
        else Formula.subst (Map.Poly.of_alist_exn sub) body
      in
      Formula.mk_bind ~info b (List.rev senv') body
  | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (o2 count p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (o2 count p) (o2 count q)
  | Formula.LetFormula (x, s, d, p, info) ->
      Formula.mk_let_formula ~info x s d (o2 count p)
  | _ -> phi

(* ---- O3 ---- *)

(* The distinct index terms at which [body] reads [x], when every occurrence
   of [x] is such a read whose index mentions neither [x] nor a variable bound
   between [x]'s binder and the read; [None] otherwise, and when a binder
   inside [body] rebinds [x]. *)
let cells_of x body =
  let exception Not_cells in
  let idxs = ref [] in
  let binds y = if Stdlib.(x = y) then raise Not_cells in
  let rec st inner (t : Term.t) =
    match t with
    | Term.Var (y, _, _) -> if Stdlib.(x = y) then raise Not_cells
    | Term.FunApp (T_array.ASelect _, [ Term.Var (y, _, _); i ], _)
      when Stdlib.(x = y) ->
        let fv = Term.tvs_of i in
        if Set.mem fv x || not (Set.is_empty (Set.inter fv inner)) then
          raise Not_cells;
        if not (List.mem !idxs i ~equal:Stdlib.( = )) then idxs := !idxs @ [ i ]
    | Term.FunApp (T_bool.Formula phi, [], _) -> sf inner phi
    | Term.FunApp (T_array.ALambda ((y, _), _), args, _) ->
        binds y;
        List.iter args ~f:(st (Set.add inner y))
    | Term.FunApp (_, args, _) -> List.iter args ~f:(st inner)
    | Term.LetTerm (y, _, d, b, _) ->
        st inner d;
        binds y;
        st (Set.add inner y) b
  and sf inner (phi : Formula.t) =
    match phi with
    | Formula.Atom (Atom.App (Predicate.Psym _, args, _), _) ->
        List.iter args ~f:(st inner)
    | Formula.Atom (Atom.App _, _) -> raise Not_cells
    | Formula.Atom _ -> ()
    | Formula.UnaryOp (_, p, _) -> sf inner p
    | Formula.BinaryOp (_, p, q, _) ->
        sf inner p;
        sf inner q
    | Formula.Bind ((Formula.Forall | Formula.Exists), senv, p, _) ->
        List.iter senv ~f:(fun (y, _) -> binds y);
        sf (Set.union inner (Set.Poly.of_list (List.map senv ~f:fst))) p
    | Formula.Bind _ | Formula.LetRec _ -> raise Not_cells
    | Formula.LetFormula (y, _, d, p, _) ->
        st inner d;
        binds y;
        sf (Set.add inner y) p
  in
  match sf Set.Poly.empty body with
  | () -> Some !idxs
  | exception Not_cells -> None

let rec o3 count (phi : Formula.t) : Formula.t =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), senv, body, info) ->
      let body = o3 count body in
      let senv, body =
        List.fold senv ~init:(senv, body) ~f:(fun (senv, body) (x, s) ->
            match s with
            | T_array.SArray (_, se) when not (ArrayAsFun.has_array_sort se)
              -> (
                let without =
                  List.filter senv ~f:(fun (y, _) -> Stdlib.(x <> y))
                in
                match cells_of x body with
                | None -> (senv, body)
                | Some [] ->
                    incr count;
                    (without, body)
                | Some idxs ->
                    incr count;
                    let cells =
                      List.map idxs ~f:(fun i -> (i, Ident.mk_fresh_tvar ()))
                    in
                    let body =
                      Formula.map_term body ~f:(function
                        | Term.FunApp
                            (T_array.ASelect _, [ Term.Var (y, _, _); i ], _) as
                          t
                          when Stdlib.(x = y) -> (
                            match
                              List.Assoc.find cells i ~equal:Stdlib.( = )
                            with
                            | Some c -> Term.mk_var c se
                            | None -> t)
                        | t -> t)
                    in
                    let rec pairs = function
                      | [] -> []
                      | (ti, ci) :: rest ->
                          List.map rest ~f:(fun (tj, cj) ->
                              Formula.mk_imply (Formula.eq ti tj)
                                (Formula.eq (Term.mk_var ci se)
                                   (Term.mk_var cj se)))
                          @ pairs rest
                    in
                    let cong = pairs cells in
                    let body =
                      match b with
                      | Formula.Forall ->
                          Formula.mk_imply (Formula.and_of cong) body
                      | _ -> Formula.and_of (cong @ [ body ])
                    in
                    (without @ List.map cells ~f:(fun (_, c) -> (c, se)), body))
            | _ -> (senv, body))
      in
      Formula.mk_bind_if_bounded ~info b senv body
  | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (o3 count p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (o3 count p) (o3 count q)
  | Formula.LetFormula (x, s, d, p, info) ->
      Formula.mk_let_formula ~info x s d (o3 count p)
  | _ -> phi

(* binders of the formula's own quantifiers that range over a sort holding an
   array *)
let rec left (phi : Formula.t) =
  match phi with
  | Formula.Bind (_, senv, p, _) ->
      List.count senv ~f:(fun (_, s) -> ArrayAsFun.has_array_sort s) + left p
  | Formula.UnaryOp (_, p, _) | Formula.LetFormula (_, _, _, p, _) -> left p
  | Formula.BinaryOp (_, p, q, _) -> left p + left q
  | _ -> 0

(** [rewrite tr]: the rewriting above of [tr.formula], or [Error] when no
    translated function has a restrictable argument, none is applied, or the
    rewriting met a shape it does not expect. *)
let rewrite (tr : ArrayAsFun.t) : (t, string) Result.t =
  match targets tr with
  | [] -> Error "no predicate over a sequence-like product"
  | restricted -> (
      try
        let phi, apps = restrict_apps restricted tr.formula in
        if apps = 0 then Error "no application to restrict"
        else
          let c1 = ref 0 and c2 = ref 0 and c3 = ref 0 in
          let rec loop k phi =
            let before = !c1 + !c2 in
            let phi =
              phi |> simp_sel |> onepoint c1 |> simp_sel |> o2 c2 |> simp_sel
            in
            if k >= 9 || !c1 + !c2 = before then phi else loop (k + 1) phi
          in
          let phi = loop 0 (Formula.nnf_of phi) in
          let phi = simp_sel (o3 c3 phi) in
          let inner, formula =
            match ArrayAsFun.translate phi with
            | Ok tr2 -> (Some tr2, tr2.formula)
            | Error _ -> (None, phi)
          in
          Ok
            {
              formula;
              restricted;
              inner;
              apps;
              onepoint = !c1;
              o2 = !c2;
              o3 = !c3;
              left = left formula;
            }
      with exn_ when not (Common.Timer.is_async exn_) ->
        Error ("not rewritten: " ^ Exn.to_string exn_))

(** A model of [lr.formula] (with the function values the solver chose) read
    back as a model of the input of [tr], the translation [lr] rewrote: the
    second translation's arrays are read back first, then each [f_q] is given
    the value [(.., s, ..) |-> q'(.., len(s), ..)] and the whole is read back by
    [ArrayAsFun.read_back]. [q'] is not listed. A function absent from the asked
    formula may take any value; one the formula mentions with no readable value
    makes the answer [None], and the caller asks as before -- unless
    [declared], the names the solver's model declares (a superset is allowed),
    is given and omits it: the solver left it uninterpreted, so any value of it
    satisfies [lr.formula] and it is read as a don't care, as an absent one. *)
let read_back ?declared (lr : t) (tr : ArrayAsFun.t) (model : model)
    (fun_values : (sort_bind * FunValue.t) list) : model option =
  let mentioned = Formula.tvs_of lr.formula in
  let route = "arrays-as-functions/length-restriction" in
  let undeclared f =
    match declared with Some d -> not (Set.mem d f) | None -> false
  in
  let find f =
    List.find_map fun_values ~f:(fun ((g, _), fv) ->
        if Stdlib.(f = g) then Some fv else None)
  in
  let model =
    match lr.inner with
    | None -> Some model
    | Some tr2 -> ArrayAsFun.read_back ?declared ~route tr2 model fun_values
  in
  Option.bind model ~f:(fun model ->
      let own =
        Set.Poly.of_list (List.map lr.restricted ~f:(fun r -> r.fun_var))
      in
      let model =
        List.filter model ~f:(fun ((x, _), _) -> not (Set.mem own x))
      in
      let restricted_values =
        List.map lr.restricted ~f:(fun r ->
            let params =
              List.map r.binding.ArrayAsFun.index_sorts ~f:(fun s ->
                  (Ident.mk_fresh_tvar (), s))
            in
            let args =
              List.mapi params ~f:(fun k (x, s) ->
                  let v = Term.mk_var x s in
                  match length_at r k with
                  | Some (dt, sel) -> T_dt.mk_sel dt sel v
                  | None -> v)
            in
            let default =
              match find r.fun_var with
              | Some fv when List.length fv.FunValue.params = List.length args
                ->
                  Some (FunValue.apply fv args)
              | Some _ -> None
              | None ->
                  if not (Set.mem mentioned r.fun_var) then
                    Some (T_bool.mk_false ())
                  else if undeclared r.fun_var then (
                    Common.PhaseTime.event (route ^ "/undeclared-dont-care");
                    Some (T_bool.mk_false ()))
                  else None
            in
            Option.map default ~f:(fun default ->
                ( (r.binding.ArrayAsFun.fun_var, r.binding.ArrayAsFun.elem_sort),
                  { FunValue.params; entries = []; default } )))
      in
      (* a translated function of [tr] that the rewriting removed from the
         formula (a conjunct simplified away) may take any value *)
      let absent_values =
        List.filter_map tr.bindings ~f:(fun (b : ArrayAsFun.binding) ->
            if
              List.exists lr.restricted ~f:(fun r ->
                  Stdlib.(r.binding.ArrayAsFun.fun_var = b.fun_var))
              || Set.mem mentioned b.fun_var
              || Option.is_some (find b.fun_var)
            then None
            else
              match Term.mk_dummy b.elem_sort with
              | default ->
                  Some
                    ( (b.fun_var, b.elem_sort),
                      {
                        FunValue.params =
                          List.map b.index_sorts ~f:(fun s ->
                              (Ident.mk_fresh_tvar (), s));
                        entries = [];
                        default;
                      } )
              | exception exn_ when not (Common.Timer.is_async exn_) -> None)
      in
      Option.bind (Option.all restricted_values) ~f:(fun values ->
          ArrayAsFun.read_back ?declared ~route tr model
            (values @ absent_values @ fun_values)))
