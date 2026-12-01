(* A formula asked with each array it reads only through [select] an
   uninterpreted function.

   WHY.  A counterexample query for a candidate that states a universal over
   array cells -- [forall ka kb. ... a[ka] ... b[kb] ...] asserted as a
   premise, with reads of two free arrays -- asks the solver for arrays meeting
   a universal.  Z3 (4.15.2) leaves such queries undecided at a 10 s budget,
   where the same question with [a] and [b] declared as functions [Int -> Int]
   is answered in a tenth of a second: model-based quantifier instantiation
   builds a finite function graph for a function symbol directly, while for an
   array it has to go through the array axioms and extensionality.

   THE FRAGMENT.  The translation is per variable.  After the read-over-write
   rewriting below, an array variable [a] is TRANSLATED when it is free and
   occurs only as the base of FULL read chains [select(...select(a, i1)...,
   in)] at its declared depth (a curried array is read at all its indices),
   its element sort contains no array (its index sorts may), and no binder
   ([forall], [exists], [let]) binds an array of its name.  Every other array -- one that is
   compared ([a = b], [b = const(0)]), written outside a read, passed to a
   function or a constructor, read partially, or bound -- is left an array,
   untouched, and the formula around it is kept as it is (array literals,
   [lambda]s, equalities and all).  [translate] returns [Error reason] when no
   variable is translated, and when the formula holds a fixpoint predicate or
   a recursive definition ([letrec]).
   A translated variable may be read under a binder: its function symbol is
   global, so reading it there is what reading the array there means.
   Why per variable: a counterexample query of a candidate that states a
   universal over the cells of one array, for a step whose guard compares
   another array with a constant array ([b <> const(false)]), was refused
   whole while that guard was in it, and Z3 left it undecided as arrays.

   READ OVER WRITE.  Before the test, a read of a write and a read of an
   array-valued [ite] are pushed down:
     select(store(a, j, v), t) = ite(t = j, v, select(a, t))
     select(ite(c, x, y), t)   = ite(c, select(x, t), select(y, t))
   Both are identities in every model of the array theory, so the rewritten
   formula is equivalent to the input; they widen the fragment to step clauses
   that write an array and only read the result.

   THE TRANSLATION.  Each array variable [a : Array S1 (... (Array Sn E))] is
   replaced by a fresh function symbol [f_a : S1 x ... x Sn -> E], every full
   read chain of [a] at [i1 .. in] by [f_a(i1, .., in)].

   THE CLAIM: the input and its translation are EQUISATISFIABLE, and a model of
   the translation reads back to a model of the input.
   - An array model gives a function model: interpret [f_a] as
     [x1..xn |-> select(..select(a, x1).., xn)], and keep every untranslated
     variable's value.  Since the formula reads a translated [a] only through
     full chains, every subformula has the same value in both.
     So [unsat] of the translation implies [unsat] of the input, in every
     model of the array theory.
   - A function model gives an array model in the standard array structure,
     where the arrays of index sort [S] and element sort [E] are all functions
     from [S] to [E]: take [a] to be the function [f_a] denotes (curried), and
     every untranslated variable the value the model gives it.  No atom
     relates a translated [a] to anything but through its reads, so nothing
     else constrains the array chosen for it.  So
     [sat] of the translation yields a model of the input, and [read_back]
     writes the function down as an array term that denotes exactly it.
   - The index sorts [S1 .. Sn] are unrestricted: they may hold arrays (a
     tuple of an array and a length, a datatype with an array field).  Neither
     direction looks inside them: the function model and the array model
     interpret every sort but [a]'s own array sorts alike, the arrays inside
     an index included.  Only the element sort [E] must be array-free, so that
     [f_a]'s range is a sort the solver builds function graphs over.
   - HYPOTHESIS of the [sat] direction: the solver's model is read in the
     standard array structure.  The solver answers in first-order array
     theory, where an array sort's domain may lack the graph of [f_a]; the
     argument holds when no binder of the formula ([forall], [exists], [let],
     or one over a sort containing it) ranges over [a]'s array sort or one of
     its curried suffix sorts [Array Sk (.. (Array Sn E))], for then those
     domains can be enlarged to all functions without changing any truth
     value.  A binder over that sort under another name is not excluded by
     the test below (it excludes a bound array by name only); the [unsat]
     direction holds in every model regardless.
   A counterexample to a candidate is a model of the negated clause, and one
   model suffices to refute a candidate: the candidate must hold in every model
   of the theory, so a countermodel in the standard structure is enough.

   CONTRACT.  [translate] raises nothing but asynchronous exceptions; it draws
   fresh names (one function symbol per array variable) only on a formula that
   has an array variable and translates one.  A formula with no array
   variable is [Error "no array"] with nothing drawn. *)

open Core
open Common.Ext
open LogicOld

exception Outside of string

type binding = {
  arr_var : Ident.tvar;
  arr_sort : Sort.t;
  fun_var : Ident.tvar;
  index_sorts : Sort.t list;
  elem_sort : Sort.t;
}

type t = {
  formula : Formula.t;  (** equisatisfiable with the input *)
  bindings : binding list;  (** one per translated array variable *)
  kept : int;
      (** how many array variables that are read were left arrays (nonzero only
          where the whole-formula fragment would have refused) *)
}

let rec uncurry = function
  | T_array.SArray (si, se) ->
      let is, e = uncurry se in
      (si :: is, e)
  | s -> ([], s)

(* Does [sort] contain an array, at the top or inside a tuple, a sequence, a
   reference or a datatype's constructor arguments?  [Term.sorts_of_sort] is
   not the test: it lists the index and element sorts of an array but not the
   array sort itself. *)
let has_array_sort sort =
  let rec go visited = function
    | T_array.SArray _ -> true
    | T_tuple.STuple sorts -> List.exists sorts ~f:(go visited)
    | T_seq.SSeq se -> go visited se
    | T_ref.SRef s -> go visited s
    | T_dt.SDT dt as s ->
        if Set.mem visited s then false
        else
          let visited = Set.add visited s in
          List.exists (Datatype.conses_of dt) ~f:(fun cons ->
              List.exists (Datatype.sorts_of_cons dt cons) ~f:(go visited))
    | _ -> false
  in
  go Set.Poly.empty sort

(* ---- read over write ---- *)

let rec row_term (t : Term.t) : Term.t =
  match t with
  | Term.Var _ -> t
  | Term.FunApp (T_array.ASelect (si, se), [ a; i ], info) ->
      push_select si se (row_term a) (row_term i) info
  | Term.FunApp (T_bool.Formula phi, [], info) ->
      Term.mk_fsym_app ~info (T_bool.Formula (row_formula phi)) []
  | Term.FunApp (sym, args, info) ->
      Term.mk_fsym_app ~info sym (List.map args ~f:row_term)
  | Term.LetTerm (x, s, d, b, info) ->
      Term.mk_let_term ~info x s (row_term d) (row_term b)

and push_select si se a i info =
  match a with
  | Term.FunApp (T_array.AStore _, [ a'; j; v ], _) ->
      T_bool.ifte (Formula.eq i j) v (push_select si se a' i info)
  | Term.FunApp (T_bool.IfThenElse, [ c; x; y ], _) ->
      T_bool.mk_if_then_else c
        (push_select si se x i info)
        (push_select si se y i info)
  | _ -> Term.mk_fsym_app ~info (T_array.ASelect (si, se)) [ a; i ]

and row_formula (phi : Formula.t) : Formula.t =
  match phi with
  | Formula.Atom (Atom.App (p, args, ai), info) ->
      Formula.mk_atom ~info (Atom.mk_app ~info:ai p (List.map args ~f:row_term))
  | Formula.Atom _ -> phi
  | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (row_formula p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (row_formula p) (row_formula q)
  | Formula.Bind (b, senv, p, info) ->
      Formula.mk_bind ~info b senv (row_formula p)
  | Formula.LetRec _ -> raise (Outside "a recursive definition")
  | Formula.LetFormula (x, s, d, b, info) ->
      Formula.mk_let_formula ~info x s (row_term d) (row_formula b)

type state = {
  vars : (Ident.tvar, binding) Hashtbl.Poly.t;
  arr_memo : (Sort.t, bool) Hashtbl.Poly.t;
}

let arrayish st sort =
  Hashtbl.Poly.find_or_add st.arr_memo sort ~default:(fun () ->
      has_array_sort sort)

(* the base and the indices of a read chain, outermost index last *)
let rec chain (t : Term.t) acc =
  match t with
  | Term.FunApp (T_array.ASelect _, [ a; i ], _) -> chain a (i :: acc)
  | _ -> (t, acc)

(* ---- which arrays are translated ---- *)

(* [collect phi] (on [phi] after read over write): the array variables read
   by a full chain [select(...select(a, i1)..., in)] at their declared depth,
   each with its sort, and the names to leave as arrays -- a variable that
   also occurs anywhere else (compared, written, passed, bound in [let], read
   partially), one read at two sorts, one whose element sort contains an
   array, and every name a binder binds at an array sort (so a bound array
   never shares a function with a free one of its name).  Raises [Outside]
   on a fixpoint predicate or a recursive definition. *)
let collect st phi =
  let reads = Hashtbl.Poly.create () in
  let excluded = Hash_set.Poly.create () in
  let exclude x = Hash_set.add excluded x in
  let rec ct (t : Term.t) =
    match t with
    | Term.Var (x, s, _) -> if arrayish st s then exclude x
    | Term.FunApp (T_array.ASelect _, [ _; _ ], _) -> (
        match chain t [] with
        | Term.Var (x, s, _), idxs when T_array.is_sarray s ->
            let index_sorts, elem_sort = uncurry s in
            (if
               List.length idxs <> List.length index_sorts
               || arrayish st elem_sort
             then exclude x
             else
               match Hashtbl.Poly.find reads x with
               | Some s' -> if Stdlib.(s' <> s) then exclude x
               | None -> Hashtbl.Poly.set reads ~key:x ~data:s);
            List.iter idxs ~f:ct
        | base, idxs ->
            ct base;
            List.iter idxs ~f:ct)
    | Term.FunApp (T_bool.Formula phi, [], _) -> cf phi
    | Term.FunApp (_, args, _) -> List.iter args ~f:ct
    | Term.LetTerm (x, s, d, b, _) ->
        if arrayish st s then exclude x;
        ct d;
        ct b
  and cf (phi : Formula.t) =
    match phi with
    | Formula.Atom (Atom.App (Predicate.Psym _, args, _), _) ->
        List.iter args ~f:ct
    | Formula.Atom (Atom.App _, _) ->
        raise (Outside "a predicate variable or a fixpoint")
    | Formula.Atom _ -> ()
    | Formula.UnaryOp (_, p, _) -> cf p
    | Formula.BinaryOp (_, p, q, _) ->
        cf p;
        cf q
    | Formula.Bind (_, senv, p, _) ->
        List.iter senv ~f:(fun (x, s) -> if arrayish st s then exclude x);
        cf p
    | Formula.LetRec _ -> raise (Outside "a recursive definition")
    | Formula.LetFormula (x, s, d, b, _) ->
        if arrayish st s then exclude x;
        ct d;
        cf b
  in
  cf phi;
  (reads, excluded)

(* ---- the replacement ---- *)

(* every full read chain whose base is a translated variable becomes an
   application of its function; everything else is rebuilt as it is *)
let rec tr_term st (t : Term.t) : Term.t =
  match t with
  | Term.Var _ -> t
  | Term.FunApp (T_array.ASelect _, [ _; _ ], _) -> (
      match chain t [] with
      | Term.Var (x, _, _), idxs when Hashtbl.Poly.mem st.vars x ->
          let b = Hashtbl.Poly.find_exn st.vars x in
          Term.mk_fvar_app b.fun_var b.index_sorts b.elem_sort
            (List.map idxs ~f:(tr_term st))
      | _ -> rebuild st t)
  | Term.FunApp (T_bool.Formula phi, [], info) ->
      Term.mk_fsym_app ~info (T_bool.Formula (tr_formula st phi)) []
  | Term.FunApp _ -> rebuild st t
  | Term.LetTerm (x, s, d, b, info) ->
      Term.mk_let_term ~info x s (tr_term st d) (tr_term st b)

and rebuild st t =
  match t with
  | Term.FunApp (sym, args, info) ->
      Term.mk_fsym_app ~info sym (List.map args ~f:(tr_term st))
  | _ -> t

and tr_formula st (phi : Formula.t) : Formula.t =
  match phi with
  | Formula.Atom (Atom.App (p, args, ai), info) ->
      Formula.mk_atom ~info
        (Atom.mk_app ~info:ai p (List.map args ~f:(tr_term st)))
  | Formula.Atom _ -> phi
  | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (tr_formula st p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (tr_formula st p) (tr_formula st q)
  | Formula.Bind (b, senv, p, info) ->
      Formula.mk_bind ~info b senv (tr_formula st p)
  | Formula.LetRec _ -> raise (Outside "a recursive definition")
  | Formula.LetFormula (x, s, d, b, info) ->
      Formula.mk_let_formula ~info x s (tr_term st d) (tr_formula st b)

let mentions_array phi =
  Set.exists (Formula.term_sort_env_of phi) ~f:(fun (_, s) -> has_array_sort s)

let translate (phi : Formula.t) : (t, string) Result.t =
  if not (mentions_array phi) then Error "no array"
  else
    let st =
      { vars = Hashtbl.Poly.create (); arr_memo = Hashtbl.Poly.create () }
    in
    match
      try
        let phi = row_formula phi in
        let reads, excluded = collect st phi in
        if Hashtbl.Poly.is_empty reads then Error "no array read"
        else (
          Hashtbl.Poly.iteri reads ~f:(fun ~key:x ~data:sort ->
              if not (Hash_set.mem excluded x) then
                let index_sorts, elem_sort = uncurry sort in
                Hashtbl.Poly.set st.vars ~key:x
                  ~data:
                    {
                      arr_var = x;
                      arr_sort = sort;
                      fun_var = Ident.mk_fresh_tvar ();
                      index_sorts;
                      elem_sort;
                    });
          if Hashtbl.Poly.is_empty st.vars then
            Error "no array read only through full reads"
          else
            Ok
              ( tr_formula st phi,
                Hashtbl.Poly.length reads - Hashtbl.Poly.length st.vars ))
      with
      | Outside reason -> Error reason
      | exn_ when not (Common.Timer.is_async exn_) ->
          Error ("not translatable: " ^ Exn.to_string exn_)
    with
    | Error _ as e -> e
    | Ok (phi', kept) ->
        let bindings =
          List.sort (Hashtbl.Poly.data st.vars) ~compare:(fun a b ->
              String.compare
                (Ident.name_of_tvar a.arr_var)
                (Ident.name_of_tvar b.arr_var))
        in
        Ok { formula = phi'; bindings; kept }

(* ---- reading a function model back as arrays ---- *)

(** The array term denoting the function [fv] gives, curried at [index_sorts]. A
    one-dimensional function whose default does not mention its parameter is
    written the way a solver writes an array, as writes over a constant array --
    the entries are read in order and the first match wins, so the first entry
    is the outermost write.  Such a default may still name a model's element of
    an uninterpreted sort ([<sort>!val!<k>], decoded as a variable of that name;
    [FunValue]'s contract admits no other free variable but the parameters):
    it is a closed value of the model, the same at every index, exactly as the
    element a solver writes as the constant of a native array model.  Any other
    is written as nested [lambda]s over the parameters, whose body is the
    entries' [ite] chain ending in the default: a default that depends on its
    argument (Z3 writes, for instance, [ite(1 <= x, 5, 0)]) has no
    store-over-constant form.  Writing an element-valued default as a [lambda]
    too turned every sequence-as-array function over a [declare-forall-sort]
    element sort into a lambda, and the examples built from it took the
    lambda route of the cell reader. The parameters are the value's own fresh
    variables, so the binders are fresh. Either term agrees with [fv] at every
    index, not only at the ones the formula reads. *)
let array_of_fun_value ~index_sorts ~elem_sort (fv : FunValue.t) : Term.t =
  match (index_sorts, fv.params) with
  | [ si ], [ (p, _) ]
    when (not (Set.mem (Term.fvs_of fv.default) p))
         && List.for_all fv.entries ~f:(fun (args, _) -> List.length args = 1)
    ->
      List.fold_right fv.entries
        ~init:(T_array.mk_const_array si elem_sort fv.default)
        ~f:(fun (args, v) acc ->
          T_array.mk_store si elem_sort acc (List.hd_exn args) v)
  | _ ->
      let body =
        FunValue.apply fv
          (List.map fv.params ~f:(fun (x, s) -> Term.mk_var x s))
      in
      let rec wrap = function
        | [] -> (body, elem_sort)
        | (x, s) :: rest ->
            let inner, inner_sort = wrap rest in
            ( T_array.mk_lambda (x, s) inner_sort inner,
              T_array.SArray (s, inner_sort) )
      in
      fst (wrap fv.params)

(** [dont_care_value b]: a value for [b]'s function where any value will do --
    every index mapped to [Term.mk_dummy] of the element sort; [None] when that
    sort has no dummy. *)
let dont_care_value (b : binding) : FunValue.t option =
  match Term.mk_dummy b.elem_sort with
  | default ->
      Some
        {
          FunValue.params =
            List.map b.index_sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s));
          entries = [];
          default;
        }
  | exception exn_ when not (Common.Timer.is_async exn_) -> None

(** A model of the translation read back as a model of the input: every array
    variable is given the array its function denotes, the function names are not
    listed, and every other entry is kept. [None] when some function has no
    value in [fun_values] -- a value the reader could not decode is dropped
    there, and treating it as "any array" would turn a model that constrains the
    array into one that does not -- or a value has the wrong number of
    parameters. Then the caller asks the untranslated query.

    [declared], when given, is the set of function names the solver's model
    declares (a superset is allowed, never a subset): a function in neither
    [fun_values] nor [declared] is one the solver left uninterpreted because
    any value of it satisfies the asked formula, so it is given
    [dont_care_value] and the read-back goes on.  Without [declared] nothing
    tells a dropped value from an absent one, and a missing value is [None].
    Each don't care given raises the phase-time event
    [<route>/undeclared-dont-care]. *)
let read_back ?declared ?(route = "arrays-as-functions") (tr : t)
    (model : model)
    (fun_values : (sort_bind * FunValue.t) list) : model option =
  let undeclared f =
    match declared with Some d -> not (Set.mem d f) | None -> false
  in
  let values =
    List.map tr.bindings ~f:(fun b ->
        let value =
          match
            List.find_map fun_values ~f:(fun ((f, _), fv) ->
                if Stdlib.(f = b.fun_var) then Some fv else None)
          with
          | Some fv -> Some fv
          | None when undeclared b.fun_var ->
              Common.PhaseTime.event (route ^ "/undeclared-dont-care");
              dont_care_value b
          | None -> None
        in
        match value with
        | Some fv when List.length fv.params = List.length b.index_sorts ->
            Some
              ( (b.arr_var, b.arr_sort),
                Some
                  (array_of_fun_value ~index_sorts:b.index_sorts
                     ~elem_sort:b.elem_sort fv) )
        | _ -> None)
  in
  match Option.all values with
  | None -> None
  | Some values ->
      let own =
        Set.Poly.of_list @@ List.map tr.bindings ~f:(fun b -> b.fun_var)
      in
      let rest =
        List.filter model ~f:(fun ((x, _), _) -> not (Set.mem own x))
      in
      Some (rest @ values)
