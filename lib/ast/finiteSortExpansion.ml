(* Quantifiers over a sort variable expanded into their instances, after
   read-over-write elimination: an equivalence for validity on a shape.

   CONTEXT. Pass the defining environment used by the subsequent solver.
   Definitions can observe the carrier cardinality through a ground
   application, so
   a nonempty [fenv] is declined without changing the question -- unless
   [~svar_free_definitions:true] is passed and every definition of [fenv] either
   reads only sorts in which no sort variable occurs, transitively through
   containers and datatype fields ([svar_free_definition]), and applies
   only definitions of that kind, transitively ([svar_free_closed]), or is not reached
   by the question and is either not recursive (with no property), the size
   function of an inductive datatype ([structural_size_function]) or a
   recursion on an integer that decreases under a lower bound
   ([bounded_descent_recursion])
   ([admissible_context]).  A definition of the second kind defines its
   symbol uniquely over any structure (by its body, or by structural
   recursion), so it is a conservative extension and the question, which
   does not mention it, has the same validity with and without it.  A definition of the first kind's axiom
   mentions no sort variable and no sort built from one, and the equivalence
   below changes a structure only at the sort variables and the containers
   built from them, every other sort and every symbol over other sorts kept;
   so a structure satisfies the definitions after the change exactly when it
   did before, and the equivalence holds over the models of the definitions
   as over all structures (a datatype whose fields reach no sort variable is
   a term algebra over unchanged carriers, so it is unchanged too).  A
   recursive definition, or one the question
   reaches, with a parameter, a result or a subterm at a sort variable (a
   datatype, an uninterpreted sort) is still declined, since it can
   constrain that sort's carrier.

   WHAT.  [expand ~fenv ~max_instances phi] first rewrites every array read of a
   store chain or a constant array by the theory of arrays (read over write):
   [select (store a k v) i] becomes [ite (i = k) v (select a i)],
   [select (const d) i] becomes [d] and [select (ite c a1 a2) i] becomes
   [ite c (select a1 i) (select a2 i)].  It then looks at every sort variable
   [S] (a [Sort.SVar], which the SMT encoding declares as an uninterpreted
   sort) bound by a [forall] or [exists] of the rewritten formula, and when
   the formula has the SHAPE below it replaces each such binder by the
   conjunction ([forall]) or disjunction ([exists]) of its body at every
   element of the domain [D_S]: the ground terms of sort [S] that occur in the
   formula, followed by [r_S] fresh variables of sort [S], where [r_S] is the
   largest number of [S]-binders nested along one path of the formula (its
   quantifier rank in [S]); and, for each ground sequence [c] of [S] read at
   an index that mentions a bound variable (a FAMILY), one more instance: the
   body at [seq.nth c e] under a fresh integer binder [e] of the same kind
   ([forall] in a conjunction, [exists] in a disjunction).  Binders of other
   sorts are kept.  Last, every read [seq.nth s i] at a sort variable has its
   out-of-range value named ([name_out_of_range] below).  The result is
   [Some phi'] when at least one binder was expanded, [None] when the formula
   binds no sort variable, does not have the shape, or would have more than
   [max_instances] instances of one quantified body (the product of the
   domain sizes of the [S]-binders nested above it).

   SHAPE.  After read over write, (1) every occurrence of a variable bound in
   [phi] at a sort variable [S] is a direct argument of an equation or a
   disequation; (2) every other term of sort [S], and every term whose sort
   mentions a sort variable without being one (a sequence or an array with
   [S] inside), contains no variable bound in [phi], except a family read
   [seq.nth c i] with [c] ground and [i] of a sort without sort variables;
   (3) such a container
   term occurs only as the first argument of [seq.nth], [seq.len] or
   [select]; (4) no [let], [letrec], array lambda, random binder or
   predicate variable occurs.  "Ground" below means: free of the variables
   bound in [phi]; the free variables of [phi] are ground.

   CLAIM.  With the shape, [phi] is valid if and only if [phi'] is (its fresh
   variables read universally, as every free variable of a validity question
   is).  Read over write is an equivalence in every model of the theory of
   arrays.  For the expansion, a model [M] gives a substructure [M|D] whose
   [S] is the set of values of [D_S] (the other sorts unchanged): every term
   of sort [S] the formula can evaluate is a variable (ranging over that set),
   a ground term (in [D_S] by construction) or a family read (its values,
   [seq.nth c e] for every integer [e], in range or not, are kept in [M|D],
   and the family instance ranges over exactly them), and a container is observed
   only at ground positions (shape (3)), so [M|D] is a model once each
   container's elements outside the set are replaced by one inside, which
   changes no value the formula reads (a family's sequence keeps all its
   elements).  In [M|D] each [S]-quantifier ranges over exactly the values of
   [D_S] and of the family reads, so [phi'] holds in [M] (at an assignment
   of the fresh variables) iff [phi] holds in [M|D].  Hence [phi] valid gives
   [phi'] valid.  Conversely, if [phi] fails in a model [M], keep in [S] the
   values of the ground terms and of the family reads, and at most [r_S]
   other elements: the two
   structures differ only in [S], where the formula has equality alone and
   rank at most [r_S] (the family values are kept with the ground terms'
   values, as named elements the game maps to themselves), so an
   Ehrenfeucht-Fraisse game of [r_S] rounds over
   [S] (with every other sort answered by the identity) shows [phi] still
   fails there; assigning the kept other elements to the fresh variables
   makes [phi'] fail.  This is the small-model property of equality logic
   with constants, applied per sort.  It is a special case of the complete
   instantiation of Ge and de Moura, "Complete Instantiation for Quantified
   Formulas in Satisfiability Modulo Theories", CAV 2009, which decides its
   essentially uninterpreted fragment by instantiating quantifiers over finite
   sets of ground terms, and a relative of the array property fragment of
   Bradley, Manna and Sipma, "What's Decidable About Arrays?", VMCAI 2006,
   whose decision procedure instantiates universal index quantifiers over the
   index terms of the formula.

   Nothing is claimed off the shape, where [None] is returned and the
   question is asked as it was.

   WHY.  A truth-table cell whose atom carries finite maps (store chains over
   constant arrays) indexed by a sort variable, with quantifiers over that
   sort around them, was answered "unknown" by Z3 (5.1.0) after 18 to 46 s,
   and one such question did not return within 134 s; the same questions
   rewritten as here were decided ([sat] of the negation) in 0.1-0.2 s. *)
open Core
open Common.Ext
open LogicOld

(* raised off the shape, with the condition that failed (its name, then
   after ": " the offending term where there is one) *)
exception Off_shape of string

let is_svar_sort = function Sort.SVar _ -> true | _ -> false

let mentions_svar s =
  try not (Set.is_empty (Term.svs_of_sort s))
  with exn_ when not (Common.Timer.is_async exn_) -> true

(* does [phi] bind a variable at a sort variable (outside terms)? *)
let rec binds_svar = function
  | Formula.Atom _ -> false
  | Formula.UnaryOp (_, p, _) -> binds_svar p
  | Formula.BinaryOp (_, p, q, _) -> binds_svar p || binds_svar q
  | Formula.Bind (_, senv, body, _) ->
      List.exists senv ~f:(fun (_, s) -> is_svar_sort s) || binds_svar body
  | Formula.LetRec (_, body, _) -> binds_svar body
  | Formula.LetFormula (_, _, _, body, _) -> binds_svar body

let rec has_binder = function
  | Formula.Atom _ -> false
  | Formula.UnaryOp (_, p, _) -> has_binder p
  | Formula.BinaryOp (_, p, q, _) -> has_binder p || has_binder q
  | Formula.Bind _ | Formula.LetRec _ | Formula.LetFormula _ -> true

(* read over write: the read of [a] at [i], with [a] already rewritten *)
let rec select_of a i =
  match a with
  | Term.FunApp (T_array.AStore _, [ a'; k; v ], _) ->
      T_bool.mk_if_then_else
        (T_bool.of_atom (T_bool.mk_eq i k))
        v (select_of a' i)
  | Term.FunApp (T_array.AConst _, [ d ], _) -> d
  | Term.FunApp (T_bool.IfThenElse, [ c; a1; a2 ], _) ->
      T_bool.mk_if_then_else c (select_of a1 i) (select_of a2 i)
  | _ -> (
      match Term.sort_of a with
      | T_array.SArray (si, se) -> T_array.mk_select si se a i
      | _ -> raise (Off_shape "select-of-non-array"))

(* [Formula.map_term] rebuilds bottom-up, so [f] sees a read whose array and
   index are already rewritten; read over write holds under any binder *)
let row phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp (T_array.ASelect _, [ a; i ], _) -> select_of a i
    | t -> t)

(* The shape check.  Returns, per sort variable, its ground terms (in order of
   first occurrence, without repeats) and its rank (the largest number of
   binders at that sort nested along one path); raises [Off_shape] off the
   shape. *)
let check phi =
  (* Ground terms and observed containers are atomic for domain collection,
     but their syntax must still satisfy the binder restrictions. *)
  ignore
    (Formula.map_term phi ~f:(fun t ->
         (match t with
         | Term.LetTerm _ -> raise (Off_shape "let-term")
         | Term.FunApp (T_array.ALambda _, _, _) ->
             raise (Off_shape "array-lambda")
         | Term.FunApp (T_bool.Formula psi, [], _) when has_binder psi ->
             raise (Off_shape "binder-in-term")
         | _ -> ());
         t));
  let ground : (Sort.t, Term.t list) Hashtbl.Poly.t = Hashtbl.Poly.create () in
  let add_ground s t =
    Hashtbl.Poly.update ground s ~f:(function
      | None -> [ t ]
      | Some ts ->
          if
            List.exists ts ~f:(fun t0 ->
                String.equal (Term.str_of t0) (Term.str_of t))
          then ts
          else ts @ [ t ])
  in
  let rank : (Sort.t, int) Hashtbl.Poly.t = Hashtbl.Poly.create () in
  (* per sort variable, the ground sequences read at a non-ground index *)
  let families : (Sort.t, Term.t list) Hashtbl.Poly.t =
    Hashtbl.Poly.create ()
  in
  let add_family s c =
    Hashtbl.Poly.update families s ~f:(function
      | None -> [ c ]
      | Some cs ->
          if
            List.exists cs ~f:(fun c0 ->
                String.equal (Term.str_of c0) (Term.str_of c))
          then cs
          else cs @ [ c ])
  in
  let is_ground bound t =
    Set.for_all (Term.tvs_of t) ~f:(fun x -> not (Map.Poly.mem bound x))
  in
  (* [eq_arg]: [t] is a direct argument of an equation or a disequation;
     [observed]: [t] is the first argument of nth, len or select *)
  let rec term ~eq_arg ~observed bound t =
    let s = Term.sort_of t in
    if mentions_svar s && not (is_svar_sort s) then (
      if
        (* a container: allowed ground and observed at a position only *)
        not (observed && is_ground bound t)
      then
        raise
          (Off_shape
             ("container-unobserved: " ^ String.prefix (Term.str_of t) 300)))
    else
      match t with
      | Term.Var (x, s, _) ->
          if Map.Poly.mem bound x then (
            if is_svar_sort s && not eq_arg then
              raise (Off_shape "bound-var-outside-equation"))
          else if is_svar_sort s then add_ground s t
      | Term.LetTerm _ -> raise (Off_shape "let-term")
      | Term.FunApp (T_array.ALambda _, _, _) ->
          raise (Off_shape "array-lambda")
      | Term.FunApp (T_bool.Formula psi, [], _) ->
          (* an embedded formula with a binder is declined: the expansion
             below does not enter terms *)
          if has_binder psi then raise (Off_shape "binder-in-term")
          else formula bound [] psi
      | Term.FunApp (fsym, args, _) ->
          if is_svar_sort s then
            if is_ground bound t then add_ground s t
            else
              match (fsym, args) with
              | T_seq.SqNth _, [ c; i ]
                when is_ground bound c && not (mentions_svar (Term.sort_of i))
                ->
                  (* a read of a ground sequence at an index that mentions
                     bound variables: every value it can take is an element
                     of the family [seq.nth c _], which the expansion covers
                     by one integer-quantified instance *)
                  add_family s c;
                  term ~eq_arg:false ~observed:false bound i
              | _ ->
                  raise
                    (Off_shape
                       ("nonground-svar-term: "
                       ^ String.prefix (Term.str_of t) 300))
          else
            List.iteri args ~f:(fun idx a ->
                let observed =
                  idx = 0
                  &&
                  match fsym with
                  | T_seq.SqNth _ | T_seq.SqLen _ | T_array.ASelect _ -> true
                  | _ -> false
                in
                term ~eq_arg:false ~observed bound a)
  and formula bound path psi =
    match psi with
    | Formula.Atom (Atom.True _, _) | Formula.Atom (Atom.False _, _) -> ()
    | Formula.Atom
        (Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), args, _), _) ->
        List.iter args ~f:(term ~eq_arg:true ~observed:false bound)
    | Formula.Atom (Atom.App (Predicate.Psym _, args, _), _) ->
        List.iter args ~f:(term ~eq_arg:false ~observed:false bound)
    | Formula.Atom _ -> raise (Off_shape "predicate-variable")
    | Formula.UnaryOp (_, p, _) -> formula bound path p
    | Formula.BinaryOp (_, p, q, _) ->
        formula bound path p;
        formula bound path q
    | Formula.Bind ((Formula.Forall | Formula.Exists), senv, body, _) ->
        List.iter senv ~f:(fun (_, s) ->
            if mentions_svar s && not (is_svar_sort s) then
              raise (Off_shape "container-binder"));
        let path =
          path
          @ List.filter_map senv ~f:(fun (_, s) ->
              if is_svar_sort s then Some s else None)
        in
        List.iter path ~f:(fun s ->
            let n = List.count path ~f:(Stdlib.( = ) s) in
            Hashtbl.Poly.update rank s ~f:(function
              | None -> n
              | Some m -> Int.max m n));
        let bound =
          List.fold senv ~init:bound ~f:(fun b (x, s) ->
              Map.Poly.set b ~key:x ~data:s)
        in
        formula bound path body
    | Formula.Bind _ | Formula.LetRec _ | Formula.LetFormula _ ->
        raise (Off_shape "other-binder")
  in
  formula Map.Poly.empty [] phi;
  (ground, rank, families)

(* Every read [seq.nth s i] whose element sort is a sort variable, made
   explicit about its out-of-range value: [ite (0 <= i < seq.len s) (seq.nth
   s i) (oob s i)], and for a literal [s = seq.unit t] the in-range instance
   directly, [ite (i = 0) t (oob s i)], with one fresh uninterpreted function
   [oob] per element sort.  An equivalence for validity: an out-of-range read
   is a value the theory leaves unspecified, a function of the sequence and
   the index only, and naming it by one uninterpreted function read
   universally (as every free symbol of a validity question is) quantifies
   over exactly those functions; every read of the sort is rewritten, so no
   read is left whose out-of-range value the solver relates to [oob]
   differently.  Why: after the expansion below, cells whose family
   instances read [seq.nth (seq.unit _) e] at an integer binder were left
   undecided by Z3 (5.1.0) after 30 s, and decided in 0.3-0.7 s once those
   reads were written this way; the same split keeping the solver's own
   out-of-range value did not help. *)
let name_out_of_range phi =
  let oobs = Hashtbl.Poly.create () in
  let oob se s i =
    let f =
      Hashtbl.Poly.find_or_add oobs se ~default:(fun () ->
          Ident.mk_fresh_tvar ())
    in
    Term.mk_fsym_app (FVar (f, [ T_seq.SSeq se; T_int.SInt ], se)) [ s; i ]
  in
  Formula.map_term phi ~f:(function
    | Term.FunApp (T_seq.SqNth se, [ s; i ], _) as t when is_svar_sort se -> (
        match s with
        | Term.FunApp (T_seq.SqUnit _, [ x ], _) ->
            T_bool.mk_if_then_else
              (T_bool.of_atom (T_bool.mk_eq i (T_int.zero ())))
              x (oob se s i)
        | _ ->
            T_bool.mk_if_then_else
              (T_bool.of_formula
                 (Formula.and_of
                    [
                      Formula.mk_atom (T_int.mk_leq (T_int.zero ()) i);
                      Formula.mk_atom (T_int.mk_lt i (T_seq.mk_len se s));
                    ]))
              t (oob se s i))
    | t -> t)

(* [svar_free_sort s]: no sort reachable from [s] -- through arrays,
   sequences, tuples and the fields of datatypes, transitively -- is a sort
   variable, an uninterpreted sort, or any sort other than the booleans,
   integers, reals, bit-vectors, strings and those constructors.  Such a
   sort's carrier is fixed by the carriers of sorts of the same kind, so
   restricting a sort variable's carrier leaves it, and every function over
   it, as it was.  Any exception (a sort the census does not know) refuses. *)
let svar_free_sort s =
  try
    Set.for_all (Term.sorts_of_sort s) ~f:(function
      | T_bool.SBool | T_int.SInt | T_real.SReal | T_bv.SBV _
      | T_string.SString | T_array.SArray _ | T_seq.SSeq _ | T_tuple.STuple _
      | T_dt.SDT _ ->
          true
      | _ -> false)
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [svar_free_term t] / [svar_free_formula phi]: every subterm has a
   [svar_free_sort], no array lambda occurs, and every variable bound in a
   formula inside has a [svar_free_sort].  [Term.sort_of] may raise; the
   caller refuses then. *)
let bad_term t =
  (match t with Term.FunApp (T_array.ALambda _, _, _) -> true | _ -> false)
  || not (svar_free_sort (Term.sort_of t))

let svar_free_binders phis =
  List.for_all phis ~f:(fun phi ->
      Set.for_all (Formula.quantified_sort_env_of phi) ~f:(fun (_, s) ->
          svar_free_sort s))

let embedded_formulas t =
  Term.filtered_terms_of t ~f:(function
    | Term.FunApp (T_bool.Formula _, _, _) -> true
    | _ -> false)
  |> Set.to_list
  |> List.filter_map ~f:(function
       | Term.FunApp (T_bool.Formula phi, _, _) -> Some phi
       | _ -> None)

let svar_free_term t =
  Set.is_empty (Term.filtered_terms_of t ~f:bad_term)
  && svar_free_binders (embedded_formulas t)

let svar_free_formula phi =
  Set.is_empty (Formula.filtered_terms_of phi ~f:bad_term)
  && svar_free_binders [ phi ]

(* [svar_free_definition (params, ret, body, _, property)]: every sort the
   definition reads is [svar_free_sort]: its parameters', its result's, every
   subterm's of its body and of its recorded property, and every variable
   bound in either (an array lambda is refused outright).  Any exception
   refuses.  Why it matters (the argument is in the header): the axiom such a
   definition adds mentions no sort the expansion restricts, so restricting a
   sort variable's carrier leaves it true or false as it was. *)
let svar_free_definition (params, ret, body, _, property) =
  try
    List.for_all params ~f:(fun (_, s) -> svar_free_sort s)
    && svar_free_sort ret
    && svar_free_term body
    && svar_free_formula property
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* the definitions of [fenv] that [phi] reaches: those it applies, closed
   under the applications in their bodies and properties *)
let reached_by fenv phi =
  let called syms =
    Set.Poly.filter_map syms ~f:(function
      | FVar (v, _, _) when Map.Poly.mem fenv v -> Some v
      | _ -> None)
  in
  let rec close seen frontier =
    if Set.is_empty frontier then seen
    else
      let seen = Set.union seen frontier in
      let next =
        Set.Poly.union_list
        @@ List.map (Set.to_list frontier) ~f:(fun v ->
            let _, _, def, _, property = Map.Poly.find_exn fenv v in
            called (Set.union (Term.funsyms_of def) (Formula.funsyms_of property)))
      in
      close seen (Set.diff next seen)
  in
  close Set.Poly.empty (called (Formula.funsyms_of phi))

(* [admissible_context fenv phi]: every definition of [fenv] is either
   [svar_free_definition], or not recursive, with a trivial property, and not
   reached by [phi].  The second kind is a conservative extension of any
   structure for the other symbols (its body defines it, whatever the
   carriers), so it changes no validity of [phi], which does not mention it.
   Any exception refuses. *)
(* [structural_size_function key d]: [d] is, symbol for symbol, the size
   function [Datatype.size_fun_of] builds for the inductive (not
   co-inductive) datatype of its one parameter, under that function's name.
   Such a function is defined by structural recursion, so every structure
   interpreting the datatype as its constructors' term algebra has exactly
   one interpretation of it, and its property follows from the definition
   (argued at [Datatype.size_fun_of]): adding it is a conservative extension.
   Any exception refuses. *)
let structural_size_function key (params, _, body, _, property) =
  try
    Ident.is_size_fun_var key
    &&
    match params with
    | [ (_, T_dt.SDT dt) ] when Datatype.is_dt dt ->
        let v, (_, _, def, _, prop) = Datatype.size_fun_of dt in
        Ident.tvar_equal v key
        && String.equal (Term.str_of def) (Term.str_of body)
        && String.equal (Formula.str_of prop) (Formula.str_of property)
    | _ -> false
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [bounded_descent_recursion key d]: [d] defines [key] by a recursion that
   terminates in every structure: some integer parameter [v] decreases at
   every self-application ([v - c] or [v + (-c)] in [v]'s position, [c] a
   literal of at least 1), every self-application sits in a branch of a term
   [ite] whose condition, read with that branch's polarity, bounds [v] below
   by a literal (a literal [v <= k] read false gives [v >= k + 1]; [v >= k]
   read true gives [v >= k]; and their mirrors, [<], [>], negation and the
   conjuncts of a true conjunction or disjuncts of a false disjunction), the
   body applies no other definition of [fenv], and the property is trivial.
   Then the depth of the unfolding from any argument is finite, so by
   well-founded recursion the equation has exactly one solution in every
   structure, whatever the carriers of the sorts the body reads (a sort
   variable included): adding the definition is a conservative extension,
   as for a datatype's size function.  Any other shape -- a self-application
   inside a formula embedded in a term, under a binder, or not under such a
   guard -- refuses.  Any exception refuses. *)
let bounded_descent_recursion fenv key (params, _, body, is_rec, property) =
  try
    is_rec && Formula.is_true property
    &&
    let int_lit = function
      | Term.FunApp (T_int.Int n, [], _) -> Some n
      | _ -> None
    in
    let is_v v = function
      | Term.Var (x, _, _) -> Ident.tvar_equal x v
      | _ -> false
    in
    (* the variables bounded below by literal [phi] read with [pol] *)
    let rec bounded pol phi =
      match phi with
      | Formula.UnaryOp (Formula.Not, p, _) -> bounded (not pol) p
      | Formula.BinaryOp (Formula.And, p, q, _) when pol ->
          bounded pol p @ bounded pol q
      | Formula.BinaryOp (Formula.Or, p, q, _) when not pol ->
          bounded pol p @ bounded pol q
      | Formula.Atom (Atom.App (Predicate.Psym ps, [ t1; t2 ], _), _) -> (
          let var t =
            match t with Term.Var (x, _, _) -> Some x | _ -> None
          in
          (* [lower]: the predicate read with [pol] says t1 is bounded below
             (by t2) or t2 is (by t1) *)
          let lower_left, lower_right =
            match (ps, pol) with
            | (T_int.Geq | T_int.Gt), true | (T_int.Leq | T_int.Lt), false ->
                (true, false)
            | (T_int.Leq | T_int.Lt), true | (T_int.Geq | T_int.Gt), false ->
                (false, true)
            | _ -> (false, false)
          in
          match (var t1, int_lit t2, var t2, int_lit t1) with
          | Some x, Some _, _, _ when lower_left -> [ x ]
          | _, _, Some x, Some _ when lower_right -> [ x ]
          | _ -> [])
      | _ -> []
    in
    let self_apps t =
      Term.filtered_terms_of t ~f:(function
        | Term.FunApp (FVar (f, _, _), _, _) -> Ident.tvar_equal f key
        | _ -> false)
    in
    let other_defs t =
      Set.exists (Term.funsyms_of t) ~f:(function
        | FVar (f, _, _) -> Map.Poly.mem fenv f && not (Ident.tvar_equal f key)
        | _ -> false)
    in
    let decreasing i v = function
      | Term.FunApp (FVar (_, _, _), args, _) -> (
          match List.nth args i with
          | Some (Term.FunApp (T_int.Sub, [ x; c ], _)) when is_v v x -> (
              match int_lit c with Some n -> Z.(geq n one) | None -> false)
          | Some (Term.FunApp (T_int.Add, [ x; c ], _)) when is_v v x -> (
              match int_lit c with Some n -> Z.(leq n minus_one) | None -> false)
          | _ -> false)
      | _ -> false
    in
    (* every self-application of [t] is guarded for [v] at position [i];
       [lb]: whether the path so far bounds [v] below *)
    let rec guarded i v lb t =
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) -> (
          match c with
          | Term.FunApp (T_bool.Formula phi, [], _) ->
              Set.is_empty (self_apps c)
              && guarded i v
                   (lb || List.exists (bounded true phi) ~f:(Ident.tvar_equal v))
                   a
              && guarded i v
                   (lb || List.exists (bounded false phi) ~f:(Ident.tvar_equal v))
                   b
          | _ -> Set.is_empty (self_apps c) && guarded i v lb a && guarded i v lb b)
      | Term.FunApp (FVar (f, _, _), args, _) when Ident.tvar_equal f key ->
          lb && decreasing i v t && List.for_all args ~f:(guarded i v lb)
      | Term.FunApp (T_bool.Formula _, _, _) -> Set.is_empty (self_apps t)
      | Term.FunApp (_, args, _) -> List.for_all args ~f:(guarded i v lb)
      | Term.LetTerm _ -> Set.is_empty (self_apps t)
      | Term.Var _ -> true
    in
    (not (other_defs body))
    && List.existsi params ~f:(fun i (v, s) ->
           (match s with T_int.SInt -> true | _ -> false) && guarded i v false body)
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [svar_free_closed fenv]: the definitions of [fenv] that are
   [svar_free_definition] and whose bodies and properties apply, directly or
   through other definitions, only definitions that are themselves
   [svar_free_definition] (a greatest fixpoint: start from every S-free
   definition and drop one that applies a dropped or non-S-free one until
   nothing changes).  Why the closure: an S-free definition's axiom mentions
   only S-free sorts, but a symbol it applies may be defined by a body that
   reads a sort variable -- for example an integer-valued [h] whose body is
   [ite (exists x y z : S. distinct x y z) 1 0], applied by an integer-valued
   recursive [g k = ite (h k = 1) 0 (g k + 1)], which has a solution only when
   [S] has at least three elements.  Neither is applied by the question, [h]
   alone would be admitted as an unreached non-recursive definition and [g]
   as S-free, yet together they constrain the carrier of [S], which the
   expansion restricts.  Requiring the closure removes that case: then the
   axioms of the admitted S-free definitions, with every symbol they apply
   unfolded, still mention no sort variable. *)
let svar_free_closed fenv =
  let calls (_, _, def, _, property) =
    Set.Poly.filter_map
      (Set.union (Term.funsyms_of def) (Formula.funsyms_of property))
      ~f:(function FVar (v, _, _) when Map.Poly.mem fenv v -> Some v | _ -> None)
  in
  let rec fix kept =
    let kept' =
      Set.filter kept ~f:(fun k ->
          Set.for_all (calls (Map.Poly.find_exn fenv k)) ~f:(Set.mem kept))
    in
    if Set.length kept' = Set.length kept then kept else fix kept'
  in
  fix
    (Set.Poly.of_list
    @@ Map.Poly.keys
    @@ Map.Poly.filter fenv ~f:svar_free_definition)

let unadmitted_definition fenv phi =
  try
    let reached = reached_by fenv phi in
    let closed = svar_free_closed fenv in
    Map.Poly.fold fenv ~init:None
      ~f:(fun ~key ~data:((_, _, _, is_rec, property) as d) acc ->
        match acc with
        | Some _ -> acc
        | None ->
            if
              Set.mem closed key
              || (not (Set.mem reached key))
                 && ((not is_rec) && Formula.is_true property
                    || structural_size_function key d
                    || bounded_descent_recursion fenv key d)
            then None
            else
              Some
                (sprintf "%s-%s:%s"
                   (if svar_free_definition d then "svar-free-applying-unadmitted"
                    else if is_rec then "recursive"
                    else "nonrecursive")
                   (if Set.mem reached key then "reached" else "unreached")
                   (Ident.name_of_tvar key)))
  with exn_ when not (Common.Timer.is_async exn_) -> Some "exception:"

(* [conservative_unreached fenv phi]: every definition of [fenv] that [phi]
   does not reach ([reached_by]) is not recursive, the size function of an
   inductive datatype, or a [bounded_descent_recursion] (its recorded
   property, a proved consequence of the definition, set aside);
   each such definition has a solution over any interpretation of the other
   symbols, so a structure satisfying the reached definitions and [not phi]
   extends to one satisfying all of [fenv] (a non-recursive definition by
   its body, the others by well-founded recursion).  Used to read a
   countermodel found without the unreached definitions as one with them.
   Any exception refuses.  [unconservative_unreached] names the first
   definition that fails, as [recursive|nonrecursive][-property]:NAME. *)
let unconservative_unreached fenv phi =
  try
    let reached = reached_by fenv phi in
    Map.Poly.fold fenv ~init:None
      ~f:(fun ~key ~data:((_, _, _, is_rec, property) as d) acc ->
        match acc with
        | Some _ -> acc
        | None ->
            (* a recorded property is a fact proved about the definition
               (the contract of the function environment: a pass may only
               strengthen it with a proved lemma), so it holds in every
               model of the definition and adds no constraint; the
               definition alone decides conservativeness here *)
            let params, ret, body, _, _ = d in
            let d' = (params, ret, body, is_rec, Formula.mk_true ()) in
            if
              Set.mem reached key
              || not is_rec
              || structural_size_function key d
              || bounded_descent_recursion fenv key d'
            then None
            else
              Some
                (sprintf "%s%s:%s"
                   (if is_rec then "recursive" else "nonrecursive")
                   (if Formula.is_true property then "" else "-property")
                   (Ident.name_of_tvar key)))
  with exn_ when not (Common.Timer.is_async exn_) -> Some "exception:"

let conservative_unreached fenv phi =
  Option.is_none (unconservative_unreached fenv phi)

let admissible_context fenv phi = Option.is_none (unadmitted_definition fenv phi)

let expand_why ?(svar_free_definitions = false) ~fenv ~max_instances phi =
  if not (binds_svar phi) then `Inapplicable
  else if (not (Map.Poly.is_empty fenv)) && not svar_free_definitions then
    `Declined "defining-context"
  else
    match
      if Map.Poly.is_empty fenv then None else unadmitted_definition fenv phi
    with
    | Some why -> `Declined ("defining-context-" ^ why)
    | None ->
    try
      let phi = row phi in
      let ground, rank, families = check phi in
      if Hashtbl.Poly.is_empty rank then `Inapplicable
      else
        let domain =
          Hashtbl.Poly.mapi rank ~f:(fun ~key:s ~data:r ->
              Option.value (Hashtbl.Poly.find ground s) ~default:[]
              @ List.init r ~f:(fun _ -> Term.mk_var (Ident.mk_fresh_tvar ()) s))
        in
        let dom s = Hashtbl.Poly.find_exn domain s in
        let fams s = Option.value (Hashtbl.Poly.find families s) ~default:[] in
        (* [mult]: how many instances of the current body the binders above
           it make *)
        let rec go mult psi =
          match psi with
          | Formula.Atom _ -> psi
          | Formula.UnaryOp (op, p, info) ->
              Formula.mk_unop ~info op (go mult p)
          | Formula.BinaryOp (op, p, q, info) ->
              Formula.mk_binop ~info op (go mult p) (go mult q)
          | Formula.Bind
              (((Formula.Forall | Formula.Exists) as b), senv, body, info) ->
              let svs, others =
                List.partition_tf senv ~f:(fun (_, s) -> is_svar_sort s)
              in
              let mult =
                List.fold svs ~init:mult ~f:(fun m (_, s) ->
                    m * (List.length (dom s) + List.length (fams s)))
              in
              if mult > max_instances then
                raise (Off_shape "too-many-instances");
              let body = go mult body in
              let body =
                List.fold_right svs ~init:body ~f:(fun (x, s) body ->
                    let insts =
                      List.map (dom s) ~f:(fun d ->
                          Formula.subst (Map.Poly.singleton x d) body)
                      @ List.map (fams s) ~f:(fun c ->
                          let e = Ident.mk_fresh_tvar () in
                          let d = T_seq.mk_nth s c (Term.mk_var e T_int.SInt) in
                          Formula.mk_bind b
                            [ (e, T_int.SInt) ]
                            (Formula.subst (Map.Poly.singleton x d) body))
                    in
                    match b with
                    | Formula.Forall -> Formula.and_of insts
                    | _ -> Formula.or_of insts)
              in
              if List.is_empty others then body
              else Formula.mk_bind ~info b others body
          | _ -> raise (Off_shape "other-binder")
        in
        `Expanded (name_out_of_range (go 1 phi))
    with Off_shape why -> `Declined why

let expand ~fenv ~max_instances phi =
  match expand_why ~fenv ~max_instances phi with
  | `Expanded phi' -> Some phi'
  | `Declined _ | `Inapplicable -> None
