open Core
open Common.Ext

(* Fixing the free relations a clause uses with one polarity only.

   The shape it is for.  A clause [C] (valid when it holds for every value of
   its free variables) whose free variables include curried Boolean-valued
   arrays [r : A1 -> ... -> An -> Bool] that no clause defines -- the
   universally quantified relations of an input, such as a callee's opaque
   well-formedness predicate or a bit set's word-tracking relation.  Some of
   them occur in [C] only fully applied and only with one polarity: only in
   premises (negatively), or only in the conclusion (positively).  A
   countermodel then has to give such a relation a value, and the solver,
   asked the negation with the relation free and every premise quantified
   over it, searches for one by quantifier instantiation and does not return.

   The rewrite.  Read [C] in negation normal form.  If every occurrence of
   [r] is a full application [r(t1, .., tn)] in a literal, and every such
   literal is positive, [C] is monotone in [r] (pointwise order on
   relations): conjunction, disjunction and both quantifiers are monotone,
   so enlarging [r] can only make [C] truer.  Hence [forall r. C(r)] holds
   exactly when [C(false)] does, [false] the empty relation; dually, if every
   such literal is negative, exactly when [C(true)] does.  The pinned clause
   is

     C' = (r <> K) \/ C[r := K]

   with [K] the constant array of that value.  [C'] is valid exactly when
   [C] is: [C'] is implied by [C] (its second disjunct is an instance of [C]
   at [r = K], and where [r <> K] the first disjunct holds), and if [C] has
   a countermodel then, by monotonicity, it has one with [r = K], which is a
   countermodel of [C'].  So a proof of [C'] proves [C] and a countermodel of
   [C'] is a countermodel of [C] with [r] given the value [K] -- the
   disequation keeps [r] in the question so that a model names it.  Several
   relations are pinned at once by applying the argument to each in turn
   (pinning one leaves the others' occurrences, and so their polarities, as
   they were).  Nothing else is changed: a relation used any other way
   (partially applied, compared as an array, passed to a function, read in
   the arguments of another application, under a connective that negation
   normal form does not remove, or bound somewhere in [C]) is left free.

   Why it is worth asking.  On a Rust-derived clause whose conclusion was an
   opaque relation and whose premises asserted a word-tracking relation at
   twenty points and a membership relation under six universals, Z3 5.1.0
   and cvc5 both ran out of 300 s on the negation; with those three
   relations pinned and the free sequences given small lengths the negation
   was satisfiable in 0.1 s (either pin alone: no answer). *)

open Ast.LogicOld

(** the constant array of [sort] (a curried Boolean-valued array sort) whose
    every application is [b] *)
let rec const_relation sort b =
  match sort with
  | T_array.SArray (si, T_bool.SBool) ->
      T_array.mk_const_array si T_bool.SBool
        (if b then T_bool.mk_true () else T_bool.mk_false ())
  | T_array.SArray (si, se) ->
      T_array.mk_const_array si se (const_relation se b)
  | _ -> invalid_arg "PolarityPin.const_relation: not a relation sort"

(** For each relation of [rels] (name and arity) occurring in [phi] (in
    negation normal form): [`Pos] or [`Neg] when every occurrence is a full
    application in a literal of that polarity, [`Mixed] otherwise *)
let polarities rels phi =
  let tbl = Hashtbl.Poly.create () in
  let is_rel x = List.Assoc.mem rels x ~equal:Ast.Ident.tvar_equal in
  let mark r p =
    Hashtbl.update tbl r ~f:(function
      | None -> p
      | Some q -> if Poly.equal q p then q else `Mixed)
  in
  let mixed_in tvs = Set.iter tvs ~f:(fun x -> if is_rel x then mark x `Mixed) in
  let rec go = function
    | Formula.BinaryOp ((Formula.And | Formula.Or), p, q, _) ->
        go p;
        go q
    | Formula.Bind (_, senv, body, _) ->
        (* a binder that reuses a relation's name makes its occurrences
           below ambiguous: leave that relation free *)
        List.iter senv ~f:(fun (x, _) -> if is_rel x then mark x `Mixed);
        go body
    | (Formula.Atom _ | Formula.UnaryOp (Formula.Not, Formula.Atom _, _)) as l
      -> (
        match RelationPin.rel_literal rels l with
        | Some (pos, r, args) ->
            mark r (if pos then `Pos else `Neg);
            List.iter args ~f:(fun a -> mixed_in (Term.tvs_of a))
        | None -> mixed_in (Formula.tvs_of l))
    | f -> mixed_in (Formula.tvs_of f)
  in
  go phi;
  tbl

(** [Some (c', pinned)]: [c] with each free relation that occurs with one
    polarity only pinned as above ([c'] is valid exactly when [c] is, and a
    countermodel of [c'] is one of [c]), and the pinned relations with their
    values; [None] when no relation can be pinned or a name occurs at two
    sorts in [c] *)
let pin_clause c =
  match ScalarPin.free_vars c with
  | None -> None
  | Some vars -> (
      let rels =
        List.filter_map vars ~f:(fun (x, s) ->
            Option.map (RelationPin.relation_arity s) ~f:(fun n -> (x, n)))
      in
      if List.is_empty rels then None
      else
        let pol = polarities rels (Formula.nnf_of c) in
        let pins =
          List.filter_map vars ~f:(fun (x, s) ->
              match Hashtbl.find pol x with
              | Some `Pos -> Some (x, s, const_relation s false)
              | Some `Neg -> Some (x, s, const_relation s true)
              | Some `Mixed | None -> None)
        in
        match pins with
        | [] -> None
        | _ ->
            let sub =
              Map.Poly.of_alist_exn
              @@ List.map pins ~f:(fun (x, _, k) -> (x, k))
            in
            let pinned =
              Formula.or_of
                (List.map pins ~f:(fun (x, s, k) ->
                     Formula.mk_neg (Formula.eq (Term.mk_var x s) k))
                @ [ Ast.Evaluator.simplify (Formula.subst sub c) ])
            in
            Some (pinned, List.map pins ~f:(fun (x, s, k) -> ((x, s), k))))

(** [c] pinned when [pin_clause] pins something, [c] otherwise; the event
    [polarity-pinned] counts the clauses changed *)
let pinned_or_same c =
  match pin_clause c with
  | Some (c', _) ->
      Common.PhaseTime.event_here ~in_copy:false "polarity-pinned";
      c'
  | None -> c

(* The length shapes of a pinned clause, shortest first.

   The sequence-length pin guesses one length per free sequence from one
   model of the quantifier-free relaxation of the negation, then tries the
   fixed lengths 0, 1 and 2 for every sequence at once.  A countermodel whose
   sequences need different small lengths -- one sequence of length one, the
   others empty, where a premise states [len s5 = 1 + len s10 + len s89] --
   is reached by neither when the relaxation's model happens to give other
   lengths.  So, for each clause that [pin_clause] changes, the length
   vectors the relaxation admits are enumerated by their sum, smallest first
   ([RelationPin.shapes]: a few per sum, each confirmed by a model of the
   relaxation with those lengths, at most [RelationPin.max_attempts] in all),
   and the pinned clause's negation with those lengths stated
   ([SeqPin.length_pinned_negation]) is asked.  Every such question is a
   strengthening of the pinned clause's negation, which is a strengthening
   of the clause's own (see above), so only a model is read and it is a
   countermodel of the clause. *)

(* Integer-valued arrays fixed to zero.

   The shape it is for.  A length-pinned question as above whose free
   variables also include arrays with integer values: an opaque integer
   function of the input (a bit set's cardinality, a curried [A -> Int]), or
   an integer-array field of a tuple (a bit set's words).  Its countermodel
   has to give each a value; with the relations pinned, the solver still
   searches for those arrays by quantifier instantiation and, on a
   Rust-derived goal whose premises bound a cardinality by a sequence's
   length and read the words under universals, does not return.  That
   question with the cardinality and the words fixed to the constant zero
   array was satisfiable in 0.1-0.2 s (Z3 5.1.0), and with either alone it
   was not answered in 60 s.

   The rewrite.  Every free variable of an integer-valued array sort (any
   index sorts, curried) is replaced by the constant array of [0]: the result
   implies the question at those values, so a model of it, extended with
   those values, is a model of the question; an [unsat] says nothing and is
   not read.  The equation [a = const 0] is kept beside the substitution so
   that a model names the arrays. *)

(** whether [s] is an array sort whose values, after every index, are
    integers *)
let rec int_valued_array = function
  | T_array.SArray (_, T_int.SInt) -> true
  | T_array.SArray (_, se) -> int_valued_array se
  | _ -> false

let rec const_int_array = function
  | T_array.SArray (si, T_int.SInt) ->
      T_array.mk_const_array si T_int.SInt (T_int.zero ())
  | T_array.SArray (si, se) ->
      T_array.mk_const_array si se (const_int_array se)
  | _ -> invalid_arg "PolarityPin.const_int_array: not an integer array sort"

(** [Some psi']: the satisfiability question [psi] with every free
    integer-valued array fixed to the constant zero array, the equations
    kept (a strengthening: read only for a model); [None] when [psi] has no
    such array or a name occurs at two sorts in it *)
let int_arrays_zero psi =
  match ScalarPin.free_vars psi with
  | None -> None
  | Some vars -> (
      match List.filter vars ~f:(fun (_, s) -> int_valued_array s) with
      | [] -> None
      | arrs ->
          let pins =
            List.map arrs ~f:(fun (x, s) -> (x, s, const_int_array s))
          in
          let sub =
            Map.Poly.of_alist_exn @@ List.map pins ~f:(fun (x, _, k) -> (x, k))
          in
          Some
            (Formula.and_of
               (List.map pins ~f:(fun (x, s, k) ->
                    Formula.eq (Term.mk_var x s) k)
               @ [ Formula.subst sub psi ])))

(** A countermodel of [and_of clauses] found as above, or [None].  [guess]
    answers a quantifier-free satisfiability question with a model (only its
    lengths are read), [ask] a pinned question with a model; clauses whose
    index [already_valid] holds, and clauses [pin_clause] leaves unchanged or
    without a free sequence, are not asked about.  With [int_arrays], a shape
    whose question [ask] leaves without a model is asked once more with its
    integer-valued arrays fixed to zero ([int_arrays_zero]), which also reads
    only a model. *)
let refute ?(already_valid = fun (_ : int) -> false) ?(int_arrays = false)
    ~(guess : Formula.t -> model option) ~(ask : Formula.t -> model option)
    clauses =
  List.find_mapi clauses ~f:(fun i c ->
      if already_valid i then None
      else
        match pin_clause c with
        | None -> None
        | Some (c', _) -> (
            match SeqPin.free_sequences c' with
            | [] -> None
            | seqs ->
                let relaxed =
                  Ast.Evaluator.simplify @@ ScalarPin.drop_quantified
                  @@ Formula.nnf_of @@ Formula.mk_neg c'
                in
                Common.PhaseTime.with_phase "polarity-shapes" @@ fun () ->
                List.find_map (RelationPin.shapes ~guess ~relaxed seqs)
                  ~f:(fun lengths ->
                    Option.bind
                      (SeqPin.length_pinned_negation
                         (List.map2_exn seqs lengths ~f:(fun (s, se) k ->
                              (s, se, k)))
                         [ c' ])
                      ~f:(fun q ->
                        Common.PhaseTime.event_here ~in_copy:false
                          "polarity-shape-asked";
                        match ask q with
                        | Some _ as m -> m
                        | None when int_arrays ->
                            Option.bind (int_arrays_zero q) ~f:(fun q' ->
                                Common.PhaseTime.event_here ~in_copy:false
                                  "polarity-int-arrays-asked";
                                ask q')
                        | None -> None))))
