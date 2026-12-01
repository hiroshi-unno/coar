open Core
open Common.Ext

(* Refuting a constraint with no predicate variable left by fixing the length
   of its free sequence variables -- the sequence counterpart of pinning an
   array literal's range bounds on the same path.

   The constraint [phi] (the conjunction of the clauses, each read as valid
   when it holds for every value of its free variables) is refuted by a model
   of its NEGATION, in which those free variables are existential.  Adding a
   conjunct to that negation only removes models, so a model of a
   strengthened negation is a model of the negation: a satisfiable
   strengthening is a refutation, and an unsatisfiable or undecided one says
   nothing and is dropped.  Nothing here may be read as validity -- the
   strengthening discards models, so its unsatisfiability is not the
   negation's -- which is why [refute] returns a countermodel or nothing and
   has no answer meaning "valid".

   The strengthening used is [s = unit c1 ++ ... ++ unit ck] for each free
   sequence [s], with fresh element variables [c_i] (the empty sequence for
   k = 0), and [s] is also substituted by that literal inside the negation.
   Keeping the equation alongside the substitution is exact -- [exists s.
   s = t /\ psi(s)] is [exists s. s = t /\ psi(t)] -- and asserting the
   equation is the same strengthening as asserting [seq.len s = k], because
   every sequence of length [k] is such a concatenation for some elements.
   The substituted form is what makes it worth asking: a read [seq.nth s j]
   at a symbolic index becomes a read of a concatenation of units, which the
   exact read-over-concatenation split turns into a case analysis over
   [j]'s value, and [seq.len s] a length the solver computes; pinning only the
   length would leave every read to the sequence solver.  The equation keeps
   [s] in the query so that the model names its value, which the
   countermodel witness is checked against.  No rewrite that is exact only
   under validity (the per-clause substitution of a sequence's definition)
   is applied, because the model must satisfy the negation pointwise.

   A name that occurs at two sorts is left unpinned: clauses may reuse a
   variable name at different sorts, and substituting a sequence into an
   occurrence of another sort would build an ill-sorted term.  All free
   sequences take the same length at once, and only 0, 1 and 2 are tried, as
   on the array side: three bounded queries on a path that was about to
   return [unknown] or [timeout], so it cannot cost an answer.  Lengths that
   differ per sequence are read from a model when a caller asks (below). *)

open Ast.LogicOld

let lengths = [ 0; 1; 2 ]

(** the variables free in [phi] at a sequence sort and at no other sort,
    each with its element sort, sorted by name *)
let free_sequences phi =
  let env = Set.to_list (Formula.term_sort_env_of phi) in
  List.filter_map env ~f:(function
    | x, T_seq.SSeq se
      when List.for_all env ~f:(fun (y, s') ->
               (not (Ast.Ident.tvar_equal x y))
               || Ast.Evaluator.equal_sorts s' (T_seq.SSeq se)) ->
        Some (x, se)
    | _ -> None)
  |> List.dedup_and_sort ~compare:(fun (x, _) (y, _) ->
      Ast.Ident.tvar_compare x y)

(** [unit c1 ++ (unit c2 ++ ... unit ck)] over fresh [c_i : se], or the
    empty sequence when [k = 0].  Precondition: [k >= 0] (raises
    [Invalid_argument] otherwise).  A length read from a solver's model must
    be range-checked by the caller before it gets here ([lengths_of_model]
    keeps [0 <= k <= max_model_length]; the relation pin's shape reader keeps
    its own bounds): a solver has returned a model that violated the very
    bound [n >= 0] the question stated. *)
let literal_of se k =
  List.fold_right
    (List.init k ~f:(fun _ ->
         T_seq.mk_unit se (Term.mk_var (Ast.Ident.mk_fresh_tvar ()) se)))
    ~init:None
    ~f:(fun u acc ->
      Some (match acc with None -> u | Some t -> T_seq.mk_concat se u t))
  |> Option.value ~default:(T_seq.mk_empty se)

(** A formula every model of which is a model of the negation of
    [and_of clauses], with every free sequence of length [length]; [None]
    when the clauses have no free sequence variable. *)
let strengthened_negation ~length clauses =
  match free_sequences (Formula.and_of clauses) with
  | [] -> None
  | seqs ->
      let defs =
        List.map seqs ~f:(fun (s, se) -> (s, se, literal_of se length))
      in
      let sub =
        Map.Poly.of_alist_exn @@ List.map defs ~f:(fun (s, _, t) -> (s, t))
      in
      let body =
        List.map clauses ~f:(fun c ->
            Ast.Evaluator.rewrite_seq_read_over_concat (Formula.subst sub c))
      in
      let eqs =
        List.map defs ~f:(fun (s, se, t) ->
            Formula.eq (Term.mk_var s (T_seq.SSeq se)) t)
      in
      Some
        (Formula.and_of
        @@ (Formula.nnf_of @@ Formula.negate @@ Formula.and_of body)
           :: eqs)

(* Lengths read from a model, one per sequence.

   The fixed lengths above give every free sequence the same length, and a
   countermodel whose sequences must have different lengths -- a sequence of
   closures one longer than the sequence of values they produced, ten items
   where the premises force ten -- is not among them.  Its lengths are often
   fixed by the quantifier-free part of the negation alone, by linear
   arithmetic over [seq.len] terms, while the solver, asked the whole negation,
   is left to find them while instantiating the quantified parts and does not
   (a ten-line negation of that shape: no answer in 60 s, [sat] in 0.2 s once
   one length equation was added).

   So a GUESS is taken from a model of the RELAXATION [R]: the negation in
   negation normal form with every quantified part reached through
   conjunctions and disjunctions replaced by [true]
   ([ScalarPin.drop_quantified]).  Every model of the negation satisfies [R],
   so the lengths of any countermodel are among the lengths [R] admits; a
   model of [R] is NOT a countermodel, and nothing about it is reported.  Each
   free sequence [s] whose length in that model is a literal [k] with
   [0 <= k <= max_model_length] is then pinned by the conjunct
   [seq.len s = k], the others are left free, and the pinned negation is asked
   like the fixed ones.  The soundness argument is the fixed lengths' own:
   the pinned query is a STRENGTHENING of the negation, so only a model of it
   is read, and that model is a countermodel.  Only the length equations are
   added -- not the literal substitution the fixed lengths use, which at
   [k = 32] would bring 32 fresh element variables per sequence; the measured
   effect is of the equations. *)

let max_model_length = 32

(** the quantifier-free relaxation of the negation of [and_of clauses] with
    one fresh integer [n_s = seq.len s] per free sequence [s], and the list of
    [(s, se, n_s)]; [None] when there is no free sequence *)
let length_guess_query clauses =
  match free_sequences (Formula.and_of clauses) with
  | [] -> None
  | seqs ->
      let named =
        List.map seqs ~f:(fun (s, se) -> (s, se, Ast.Ident.mk_fresh_tvar ()))
      in
      let relaxed =
        ScalarPin.drop_quantified
        @@ Formula.nnf_of @@ Formula.negate @@ Formula.and_of clauses
      in
      let defs =
        List.map named ~f:(fun (s, se, n) ->
            Formula.eq (Term.mk_var n T_int.SInt)
              (T_seq.mk_len se (Term.mk_var s (T_seq.SSeq se))))
      in
      Some (Formula.and_of (relaxed :: defs), named)

(* The length-abstracted relaxation.

   The relaxation above is itself a sequence question whenever the negation
   reads a sequence out of a sequence: a premise [seq.len s[i] = 3] about a
   row of a two-dimensional array makes Z3 5.1.0 answer [unknown] (theory seq
   incomplete) on the relaxation as on the negation, and no length is read.
   When such a countermodel needs a free sequence longer than the fixed
   lengths (a row index [i >= seq.len s[i] = 3] inside [s], so [seq.len s >=
   4]), neither source reaches it, although its lengths follow from linear
   arithmetic alone.

   So a second relaxation [A] is built from [R] by
   - replacing [seq.len s] of each free sequence [s] by its [n_s], and every
     other [seq.len t] (over a sequence term [t] that is not a variable) by a
     fresh integer [m_t], one per distinct [t], so that two occurrences of the
     same row's length stay one unknown;
   - replacing by [true] every literal (an atom or a negated atom reached
     through conjunctions and disjunctions of the negation normal form) that
     still mentions a sequence-sorted term;
   - adding [n_s >= 0] and [m_t >= 0].
   [A] is implied by [R] -- and so by the negation -- under the assignment
   [n_s := seq.len s], [m_t := seq.len t]: the abstraction is a consistent
   renaming of terms by variables that take their values, a literal replaced
   by [true] only weakens a formula in negation normal form, and lengths are
   non-negative.  So [A] is a relaxation exactly as [R] is: a model of it is
   read only for lengths, and [A] having no model proves the clause's
   negation has none.  [None] when [R] has no [seq.len] over a non-variable
   term: [A] would then add nothing to [R]. *)

(** the length-abstracted relaxation [A] of the negation of [and_of clauses]
    described above, with [(s, se, n_s)] per free sequence as in
    [length_guess_query]; [None] when there is no free sequence or no
    [seq.len] over a non-variable sequence term *)
let length_abstracted_query clauses =
  match free_sequences (Formula.and_of clauses) with
  | [] -> None
  | seqs ->
      let named =
        List.map seqs ~f:(fun (s, se) -> (s, se, Ast.Ident.mk_fresh_tvar ()))
      in
      let n_of s =
        List.find_map named ~f:(fun (s', _, n) ->
            if Ast.Ident.tvar_equal s s' then Some n else None)
      in
      (* the fresh integer of each non-variable sequence term, in order *)
      let nested = ref [] in
      let abstract (t : Term.t) =
        match t with
        | Term.FunApp (T_seq.SqLen _, [ Term.Var (s, _, _) ], _) -> (
            match n_of s with
            | Some n -> Term.mk_var n T_int.SInt
            | None -> t)
        | Term.FunApp (T_seq.SqLen _, [ arg ], _) ->
            let m =
              match List.Assoc.find !nested ~equal:Stdlib.( = ) arg with
              | Some m -> m
              | None ->
                  let m = Ast.Ident.mk_fresh_tvar () in
                  nested := (arg, m) :: !nested;
                  m
            in
            Term.mk_var m T_int.SInt
        | _ -> t
      in
      (* the binder-free map: a term under a binder may name a bound
         variable, which no fresh integer of the outer scope can stand for *)
      let abstracted =
        Formula.map_term_no_binders ~f:abstract
        @@ ScalarPin.drop_quantified @@ Formula.nnf_of @@ Formula.negate
        @@ Formula.and_of clauses
      in
      if List.is_empty !nested then None
      else
        let mentions_sequence phi =
          let found = ref false in
          Formula.iter_term phi ~f:(fun t ->
              (* a term whose sort cannot be read is treated as a sequence:
                 dropping its literal only weakens the relaxation *)
              match Term.sort_of t with
              | T_seq.SSeq _ -> found := true
              | _ -> ()
              | exception exn when not (Common.Timer.is_async exn) ->
                  found := true);
          !found
        in
        let rec sequence_free phi =
          match phi with
          | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, _) ->
              Formula.mk_binop op (sequence_free p) (sequence_free q)
          | _ when mentions_sequence phi -> Formula.mk_true ()
          | _ -> phi
        in
        let nonneg =
          List.map
            (List.map named ~f:(fun (_, _, n) -> n) @ List.map !nested ~f:snd)
            ~f:(fun v -> Formula.geq (Term.mk_var v T_int.SInt) (T_int.zero ()))
        in
        Some (Formula.and_of (sequence_free abstracted :: nonneg), named)

(* The longest length the length-abstracted relaxation's model may pin.  A
   pinned sequence is spelled out as that many element variables, and Z3
   5.1.0's answer depends on how many: on the negation this was built for (a
   sequence of rows [s], a row index [i] with [seq.len s[i] = 3] and
   [i >= seq.len s[i]]), with [s] spelled out as [k] units and its reads split
   over the concatenation, Z3 answered [sat] within 0.3 s for each k from 4
   to 7 and [unknown] for k = 8, 16 and 32, while cvc5 answered [sat] at 8,
   16 and 32 (over the unsplit concatenation Z3 answered [sat] only at 4:
   [unknown] at 5 and 6, nothing within 60 s at 7, 16 and 32, and a wrong
   [unsat] after 20 s at 8).  A pinned question beyond the
   cap would only cost its time, so it is not asked.  This bounds which
   questions are asked, not how long one may take. *)
let abstracted_max_length = 7

(** the length [model] gives each [n_s] of [named], kept only where it is an
    integer literal in [0, max_model_length] *)
let lengths_of_model named (model : model) =
  List.filter_map named ~f:(fun (s, se, n) ->
      model_value model (n, T_int.SInt)
      |> Option.bind ~f:(function
        | Term.FunApp (T_int.Int k, [], _)
          when Z.(geq k zero && leq k (of_int max_model_length)) ->
            Some (s, se, Z.to_int k)
        | _ -> None))

(** the negation of [and_of clauses] strengthened by [seq.len s = k] for each
    [(s, se, k)] of [pins]; [None] when [pins] is empty *)
let length_pinned_negation pins clauses =
  if List.is_empty pins then None
  else
    Some
      (Formula.and_of
      @@ (Formula.nnf_of @@ Formula.negate @@ Formula.and_of clauses)
         :: List.map pins ~f:(fun (s, se, k) ->
             Formula.eq
               (T_seq.mk_len se (Term.mk_var s (T_seq.SSeq se)))
               (T_int.from_int k)))

(* Lengths the negation states.

   A clause's negation often fixes a free sequence's length itself: a
   top-level conjunct of its negation normal form is a linear equation in
   [seq.len s] and integer literals alone ([0 = -3 + seq.len s], from a
   premise [seq.len s = 3] of the clause).  Every model of the negation then
   gives [s] exactly that length, so the literal of that many fresh units
   pinned in place of [s] (as [strengthened_negation] pins the fixed
   lengths) removes no model at all, and the read-over-concatenation split
   turns every read of [s] at a constant index into one of its element
   variables.  Neither of the other two sources reaches such a length when
   it is above 2 and the relaxation is itself a sequence question the solver
   leaves undecided: on a Rust-derived query writing [a[1][0] = 5] into a
   three-row array of arrays, the relaxation and the clause were both
   [unknown] for Z3 5.1.0 (theory seq incomplete), the fixed lengths 0-2
   were [unsat], and the negation with [s] pinned to its stated length 3 was
   [sat] in 0.08 s.  Only a length in [0, max_model_length] is pinned.

   Equisatisfiability (why the pinned question is exact, not only a
   strengthening).  Let [N] be the clause's negation and [seq.len s = k] one
   of its top-level conjuncts, so [N] is [N /\ seq.len s = k].  A sequence
   of length [k] is exactly a concatenation [unit e1 ++ ... ++ unit ek] of
   [k] elements, so [N] is equivalent to
   [exists e1..ek. N /\ s = lit] with [lit] that concatenation, and, since
   substitution under an equation is exact, to
   [exists e1..ek. N[s := lit] /\ s = lit].  The read-over-concatenation
   split rewrites [N[s := lit]] into an equivalent formula (a read of a
   literal at an index is the element at that index, or the read of the
   rest).  So the pinned question has a model exactly when [N] has one, and
   each of its models, read on [N]'s variables, is a model of [N]: a
   refutation, as for every pin here.  Pinning several sequences repeats the
   argument once per sequence. *)

(** [t] as [c * seq.len s + k] with integer literals [c], [k], when [t] is
    built from [seq.len s], integer literals, [+], [-] and multiplication
    by a literal only *)
let rec len_affine s (t : Term.t) : (Z.t * Z.t) option =
  match t with
  | Term.FunApp (T_seq.SqLen _, [ Term.Var (x, _, _) ], _)
    when Ast.Ident.tvar_equal x s ->
      Some (Z.one, Z.zero)
  | Term.FunApp (T_int.Int k, [], _) -> Some (Z.zero, k)
  | Term.FunApp (T_int.Add, [ a; b ], _) ->
      Option.map2 (len_affine s a) (len_affine s b) ~f:(fun (ca, ka) (cb, kb) ->
          (Z.(ca + cb), Z.(ka + kb)))
  | Term.FunApp (T_int.Sub, [ a; b ], _) ->
      Option.map2 (len_affine s a) (len_affine s b) ~f:(fun (ca, ka) (cb, kb) ->
          (Z.(ca - cb), Z.(ka - kb)))
  | Term.FunApp (T_int.Neg, [ a ], _) ->
      Option.map (len_affine s a) ~f:(fun (c, k) -> (Z.neg c, Z.neg k))
  | Term.FunApp (T_int.Mul, [ Term.FunApp (T_int.Int n, [], _); a ], _)
  | Term.FunApp (T_int.Mul, [ a; Term.FunApp (T_int.Int n, [], _) ], _) ->
      Option.map (len_affine s a) ~f:(fun (c, k) -> (Z.(n * c), Z.(n * k)))
  | _ -> None

(** the [(s, se, k)] for each free sequence [s] of [clause] whose length a
    top-level conjunct of the clause's negation (in negation normal form)
    states as the literal [k], [0 <= k <= max_model_length]; the first such
    conjunct is read *)
let stated_lengths clause =
  match free_sequences clause with
  | [] -> []
  | seqs ->
      let conjs =
        Set.to_list
        @@ Formula.conjuncts_of @@ Formula.nnf_of @@ Formula.negate clause
      in
      let sides = function
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
        | Formula.UnaryOp
            ( Formula.Not,
              Formula.Atom
                (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _),
              _ ) ->
            Some (t1, t2)
        | _ -> None
      in
      List.filter_map seqs ~f:(fun (s, se) ->
          List.find_map conjs ~f:(fun phi ->
              Option.bind (sides phi) ~f:(fun (t1, t2) ->
                  match (len_affine s t1, len_affine s t2) with
                  | Some (c1, k1), Some (c2, k2) ->
                      (* (c1 - c2) * len s = k2 - k1 *)
                      let c = Z.(c1 - c2) and d = Z.(k2 - k1) in
                      if Z.(equal c one || equal c minus_one) then
                        let k = Z.(d * c) in
                        if Z.(geq k zero && leq k (of_int max_model_length))
                        then Some (s, se, Z.to_int k)
                        else None
                      else None
                  | _ -> None)))

(** The negation of [clause] with each [(s, se, k)] of [pins] replaced by a
    literal of [k] fresh units, reads over it split, and [s = literal] kept
    as a conjunct so that a model names [s]: a strengthening of the
    negation, as in [strengthened_negation], with a length per sequence *)
let stated_pinned_negation pins clause =
  let defs = List.map pins ~f:(fun (s, se, k) -> (s, se, literal_of se k)) in
  let sub = Map.Poly.of_alist_exn @@ List.map defs ~f:(fun (s, _, t) -> (s, t)) in
  Formula.and_of
  @@ (Formula.nnf_of @@ Formula.negate
     @@ Ast.Evaluator.rewrite_seq_read_over_concat (Formula.subst sub clause))
     :: List.map defs ~f:(fun (s, se, t) ->
         Formula.eq (Term.mk_var s (T_seq.SSeq se)) t)

(** A countermodel of [and_of clauses] found under the strengthening, or
    [None]; [ask] is asked for a model of each strengthened negation in
    turn.  With [stated] (default false), first, for each clause in turn
    whose negation states the length of some of its free sequences
    ([stated_lengths]), that clause's negation with those sequences pinned
    to literals of the stated lengths ([stated_pinned_negation]) is asked:
    one question per such clause, before any other.  Nothing is asked when [enabled] is false.  With [guess] (the
    model-read lengths above), first, for each clause in turn, [guess] is
    asked for a model of the relaxation of that clause's negation, and the
    clause's negation pinned to the lengths it gives is asked; then the fixed
    lengths.  [guess]'s model is only ever read for lengths.

    Applicability ([already_valid], [classify]; both absent: the search
    above, step for step).  A clause whose index [already_valid] holds -- one
    a question before the pin has PROVED valid -- is left out of every
    question, and with [classify] in place of [guess] (the same question,
    telling [`Unsat] apart from an undecided answer) so is a clause whose
    relaxation has no model.  Why nothing is lost: the negation of the
    conjunction is the disjunction of the clauses' negations, and the negation
    of a clause of either kind has no model (a valid clause's is false in
    every model; the relaxation is implied by the negation).  Substituting a
    literal for a sequence under the equation [s = lit] keeps a disjunct
    without a model without one, so each fixed-length question with those
    disjuncts left out has the same models, read on the variables it still
    mentions, as the question with them; and no per-clause question is
    asked about such a clause, since it could only be [unsat].

    [fixed_per_clause] (default false): the fixed lengths are asked of each
    live clause on its own -- for each length in turn, each clause in turn --
    rather than of their conjunction, when more than one clause is live.  The
    models are the same in total: the negation of the conjunction pinned at a
    length is the disjunction of the clauses' negations pinned at it, so a
    model of the conjunction's question is a model of some clause's, and each
    clause's question is itself a strengthening of the negation.  What changes
    is which questions are asked: one clause whose question the solver does
    not decide no longer takes the others' with it, at the price of up to
    [3k] questions for [k] live clauses in place of 3.  With one live clause
    the questions are the conjunction's.

    [askable] (default: every question): a pinned or fixed-length
    negation for which it is [false] is not handed to [ask] and counts as
    undecided; the relaxations [guess] and [classify] are asked as before.
    Leaving a question out only removes models, so whatever is returned is
    still a countermodel; a refutation that question would have given is
    lost. *)
let refute ?guess ?classify ?(already_valid = fun (_ : int) -> false)
    ?(fixed_per_clause = false) ?(askable = fun (_ : Formula.t) -> true)
    ?(stated = false) ~enabled ~(ask : Formula.t -> model option) clauses =
  if not enabled then None
  else
    let ask q = if askable q then ask q else None in
    let indexed = List.filteri clauses ~f:(fun i _ -> not (already_valid i)) in
    let from_stated () =
      if not stated then None
      else
        List.find_map indexed ~f:(fun c ->
            match stated_lengths c with
            | [] -> None
            | pins ->
                (* counted for a firing census: a question asked only
                   because the clause's negation states a length *)
                Common.PhaseTime.event_here ~in_copy:false "stated";
                ask (stated_pinned_negation pins c))
    in
    match from_stated () with
    | Some model -> Some model
    | None ->
    let hopeless = Hash_set.Poly.create () in
    let classify =
      match (classify, guess) with
      | Some f, _ -> Some f
      | None, Some g ->
          Some
            (fun q -> match g q with Some m -> `Model m | None -> `Undecided)
      | None, None -> None
    in
    (* one clause at a time: the negation of the conjunction is the
       disjunction of the clauses' negations, so a model of its relaxation may
       satisfy the relaxed negation of one clause and give the lengths of
       another's countermodel nothing; a countermodel of one clause is one of
       the conjunction *)
    let from_model () =
      match classify with
      | None -> None
      | Some classify ->
          (* the relaxation [R] of clause [j] undecided: its
             length-abstracted relaxation (above) is asked, and the lengths
             of a model of it are pinned by spelling each sequence out as
             that many element variables ([stated_pinned_negation]), not by
             length equations as [R]'s are: on the negation that needed this
             ([seq.len s >= 4] for a row index [i >= seq.len s[i] = 3]),
             Z3 5.1.0 answered [unknown] with [seq.len s = 4] added and
             [sat] with [s] spelled out as four units.  Only lengths up to
             [abstracted_max_length] are pinned.  The pinned question is a
             strengthening of the negation (a sequence of length [k] is
             exactly a concatenation of [k] units), so only its model is
             read; an unsatisfiable [A] proves the clause's negation has no
             model and marks the clause hopeless as an unsatisfiable [R]
             does *)
          let from_abstracted j c =
            match length_abstracted_query [ c ] with
            | None -> None
            | Some (q, named) -> (
                Common.PhaseTime.event_here ~in_copy:false "abstracted";
                match classify q with
                | `Unsat ->
                    Hash_set.add hopeless j;
                    None
                | `Undecided -> None
                | `Model model -> (
                    match
                      List.filter (lengths_of_model named model)
                        ~f:(fun (_, _, k) -> k <= abstracted_max_length)
                    with
                    | [] -> None
                    | pins ->
                        Common.PhaseTime.event_here ~in_copy:false
                          "abstracted-pinned";
                        ask (stated_pinned_negation pins c)))
          in
          List.find_mapi indexed ~f:(fun j c ->
              Option.bind (length_guess_query [ c ]) ~f:(fun (q, named) ->
                  Common.PhaseTime.event_here ~in_copy:false "clause";
                  match classify q with
                  | `Unsat ->
                      Hash_set.add hopeless j;
                      None
                  | `Undecided -> from_abstracted j c
                  | `Model model ->
                      Option.bind
                        (length_pinned_negation (lengths_of_model named model)
                           [ c ])
                        ~f:ask))
    in
    match from_model () with
    | Some model -> Some model
    | None ->
        let live =
          List.filteri indexed ~f:(fun j _ -> not (Hash_set.mem hopeless j))
        in
        if Hash_set.length hopeless > 0 then
          Common.PhaseTime.event_here ~in_copy:false "skip-infeasible";
        let per_clause = fixed_per_clause && List.length live > 1 in
        let groups =
          if per_clause then List.map live ~f:(fun c -> [ c ]) else [ live ]
        in
        List.find_map lengths ~f:(fun length ->
            List.find_map groups ~f:(fun group ->
                Option.bind (strengthened_negation ~length group) ~f:(fun q ->
                    Common.PhaseTime.event_here ~in_copy:false "fixed";
                    (* counted for the act set of a batch: a fixed-length
                       question about one clause of several, which the
                       conjunction's questions replace without
                       [fixed_per_clause]; raised before the question is
                       handed to [ask], deciding nothing *)
                    if per_clause then
                      Common.PhaseTime.event_here "fixed-per-clause";
                    ask q)))


(* The one sequence-length question worth asking before a long stage.

   [refute] asks, per clause, a relaxation and a length-pinned negation, then
   the fixed lengths 0, 1 and 2: up to [2k + 3] questions for [k] clauses.
   When something expensive is about to run first (the exact rewritten forms
   and the sequence instantiation, which on some inputs take a minute and more
   before they leave a clause undecided), a refutation the pin would have found
   in its first second is reached only after that.  [cheap_first] picks out of
   the pin the single question whose cost the problem's shape bounds: the
   negation of the open clauses with every free sequence pinned to the empty
   sequence ([strengthened_negation ~length:0]).

   Why the shape predicts that this question is cheap.  Pinning a sequence to
   the empty sequence makes every read of it a read out of range and every
   bound [i < seq.len s] false, so the simplifier removes each quantifier that
   ranges over the sequence's indices: on Rust-derived inputs half of the
   clauses' length-0 negations simplify to [false] and the others keep a third
   to a half of their quantifiers.  What is left is measured, after
   simplification, in nodes: a question at most [cheap_max_size] nodes long is
   one Z3 builds and converts in negligible time, and its solving time is the
   caller's per-question cap.  So the stage costs one question at most, whatever
   the input, and none when the shape says it cannot act.

   Applicability, decided without a solver.  A clause with no free sequence is
   left out (pinning does nothing to it; asking its plain negation is the
   ordinary questions' job), and so is a clause whose length-0 negation
   simplifies to [false] (it has no model, so leaving it out of the
   disjunction of negations leaves the question's models as they were).
   Leaving out any disjunct only removes models, so whatever model the question
   has is a countermodel of the clauses, exactly as for [refute]'s fixed
   lengths.

   When the shape is wrong -- the question is cheap and has no model, or Z3
   does not answer within the cap -- the cost is that one question and a
   linear simplification of each open clause; nothing else is changed, and the
   full pin still runs at its place in the ladder.

   The bound: the input this was built for has two clauses with a free
   sequence still open when the pin runs, and the pin's length-0 question
   about them refuted it within a one-second cap.  Its clauses' length-0
   negations simplify to at most 1,626 nodes each, so that question is at
   most 1,626 + 1,589 = 3,215 nodes (its two largest); the bound is that,
   with a quarter of headroom.  All ten of its clauses together come to
   7,864 nodes, past the bound: the test is meant to be applied to the open
   clauses only. *)
let cheap_max_size = 4000

(** the clauses of [clauses] that [cheap_first] keeps: those with a free
    sequence whose length-0 negation does not simplify to [false] *)
let cheap_first_live clauses =
  List.filter clauses ~f:(fun c ->
      match strengthened_negation ~length:0 [ c ] with
      | None -> false
      | Some q -> not (Formula.is_false (Ast.Evaluator.simplify q)))

(** [`Ask q]: the length-0 question [q] about the live clauses (see above),
    whose simplified form has at most [max_size] nodes; [`Not_applicable] when
    no clause is live; [`Too_large n] when the simplified question has
    [n > max_size] nodes.  Asks no solver.  Contract: every model of [q] is a
    model of the negation of [and_of clauses] (a countermodel) *)
let cheap_first ?(max_size = cheap_max_size) clauses =
  match cheap_first_live clauses with
  | [] -> `Not_applicable
  | live -> (
      match strengthened_negation ~length:0 live with
      | None -> `Not_applicable
      | Some q ->
          let n = Formula.ast_size (Ast.Evaluator.simplify q) in
          if n > max_size then `Too_large n else `Ask q)
