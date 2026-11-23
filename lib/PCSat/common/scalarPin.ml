open Core
open Common.Ext

(* Refuting a constraint with no predicate variable left by fixing the free
   variables of one of its clauses to a point, and then PROVING that the
   clause fails there.

   The shape it is for.  A clause [C] (read as valid when it holds for every
   value of its free variables) whose free variables are integers, tuples and
   other scalars, and whose premises are universal hypotheses over sequences:
   [(forall s. H(s, a)) /\ ... => G(a)].  A countermodel is a point, say
   [a = 10], at which every hypothesis holds and [G] fails.  A satisfiability
   question about [not C] leaves the sequence universals to the solver's
   quantifier instantiation, which has to build a model of them, and fixing
   the lengths of free sequences does nothing when every sequence is bound.

   The route, per piece [P] of [C] ([SeqInstantiation.pieces]: [C] holds in a
   model exactly when every piece does, so a countermodel of a piece is one
   of [C]):
   1. Guess.  Ask [guess] for a model of a RELAXATION of [not P] -- a formula
      every model of [not P] satisfies -- that is quantifier-free: the
      negation of [P]'s instantiated form ([SeqInstantiation.instantiate_deep]
      strengthens [P], so its negation is weaker than [not P]), then the
      same after [P]'s positive universals are made free variables and its
      one-point binders eliminated (the first is exact for validity, so its
      negation is exact for satisfiability, and the second is an
      equivalence: without them a premise [exists t. a = t /\ Q(t)] of the
      negation offers the instantiation no candidate for [t] and is dropped
      whole, so the relaxation says nothing about [a]), then [not P]
      with each quantified part reached through conjunctions and disjunctions
      replaced by [true].  Every countermodel of [P] is among the models of
      either relaxation, so the guesses cover the points worth trying; but a
      model of a relaxation is NOT a countermodel -- it may violate the
      hypotheses that were weakened or dropped -- and nothing about it is
      reported.  A strengthening of [not P] would be a refutation by itself
      and is not what this step asks for; nor may a model of the negation of
      a WEAKENING of [P] be read as anything.  After a point fails, the next
      model is asked with that point excluded.
   2. Pin.  Fix every free variable of [P] to its value in the guess: a
      closed value (a literal, not a term mentioning a variable) for each;
      where the model leaves an integer, real or Boolean variable unassigned
      it takes 0, 0 or false ([default_value]; with [default_compound] also a
      tuple or datatype variable, built from such values); where it leaves
      unassigned a variable whose sort has exactly one value (a unit such as
      the [tuple] of a Rust-derived [()], or a tuple of such sorts) it takes
      that value whatever [default_compound] says, since every model gives it
      that value and so the point is the same point; and where it leaves any
      other variable unassigned or gives it an open value the point is
      dropped.
   3. Prove.  [Q = not P[point]] is then a sentence.  It is proved VALID,
      one conjunct at a time (quantifier-free conjuncts first, so a point at
      which the conclusion holds is dropped by its cheapest question): each
      conjunct has its positive universals replaced by fresh free variables
      ([SeqInstantiation.skolemize_positive_universals], exact for validity)
      and is handed to [SeqInstantiation.prove_valid], which only ever reads
      a proof of validity of a strengthening.

   (With [drop_valid_premises_before_pin], step 3 also accepts a point whose
   quantified conjuncts not proved valid have a MODEL: the proved ones are
   true in every model, so a model of the rest is one of [Q]; see
   [proved_at].)

   Why the answer is sound.  If [Q] is valid, then in EVERY model of the
   background theory the hypotheses of [P] hold at the point and its
   conclusion fails there, so [P] -- hence [C], hence the conjunction of the
   clauses -- is false in that model with the free variables at the point.
   The theory has a model, so the constraint is not valid, which with no
   predicate variable left is a refutation; the point is returned as the
   countermodel.  Only [`Valid] answers of [ask] are read, so an undecided or
   refuted form, or a wrong guess, costs time and never an answer.

   What it cannot do.  A point at which the clause fails in SOME models but
   not in all -- one whose failure turns on an interpretation the theory
   leaves open, such as a division by zero or an uninterpreted function -- is
   not proved, since [Q] is then not valid.  A hypothesis that holds at the
   point only by an inductive argument over the sequence is not proved by
   instantiation.  A countermodel whose point the relaxations do not suggest
   within [max_points] guesses is not found.  A variable at two sorts leaves
   the piece alone, as the sequence pin does. *)

open Ast.LogicOld

let max_points = 4
let guesses_per_relaxation = 2

(** the free variables of [phi] with their sorts, sorted by name, or [None]
    when a name occurs at two sorts *)
let free_vars phi =
  let env =
    List.dedup_and_sort ~compare:Stdlib.compare
      (Set.to_list (Formula.term_sort_env_of phi))
  in
  let rec distinct = function
    | (x, _) :: ((y, _) :: _ as rest) ->
        (not (Ast.Ident.tvar_equal x y)) && distinct rest
    | _ -> true
  in
  if distinct env then Some env else None

(** [phi] (in negation normal form) with every part that is not
    quantifier-free and is reached through conjunctions and disjunctions
    alone replaced by [true]: a formula every model of [phi] satisfies *)
let rec drop_quantified phi =
  match phi with
  | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, _) ->
      Formula.mk_binop op (drop_quantified p) (drop_quantified q)
  | _ when Formula.is_quantifier_free phi -> phi
  | _ -> Formula.mk_true ()

(* The binder-free relaxation ([binder_free_relaxation]).  [not P], after
   [P]'s one-point binders are eliminated (an equivalence), in negation
   normal form, with its binders taken apart from the outside in:
   - an existential's variables are renamed apart and left free;
   - a universal over integers is replaced by the conjunction of its
     instances at the integer literals of the formula, their negations and 0
     (at most [max_int_candidates] values, at most [max_int_instances]
     instances, else by one instance at fresh variables), and a universal
     over any other sort by one instance at fresh variables;
   - any other binder (a probabilistic one) by [true].
   Why every model of [not P] extends to a model of the result.  Going in
   from the outside, an existential met is under no universal still bound
   (each one above it has been replaced by instances), so a model of the
   formula at that point gives its variables values, and fresh free
   variables take them; a universal implies each of its instances, and
   [true] is implied by anything; conjunctions and disjunctions are
   monotone.  So the models of the result, read on the clause's free
   variables, include every countermodel of [P], which is what a guess is
   for; a model of it is never reported as one.  Why it is worth having.  A
   call-site clause in the array-and-length encoding of sequences states its
   premises as [forall s. s[0] = i /\ len s = 1 => exists ta. ... /\
   forall k. 0 <= k < n => ta[k] = k /\ forall k. 3 <= k < n => ta[k] =
   s[k - 3]]; the other relaxations drop such a premise whole, so the guess
   leaves the point unconstrained, while the instances at [k = 3] fix it
   ([ta[3] = 3 = i]). *)
let max_int_candidates = 12
let max_int_instances = 64

(** the integer literals of [phi], their negations and 0, distinct, smallest
    magnitude first, at most [max_int_candidates] *)
let int_literal_candidates phi =
  Formula.filtered_terms_of phi ~f:(function
    | Term.FunApp (T_int.Int _, [], _) -> true
    | _ -> false)
  |> Set.to_list
  |> List.concat_map ~f:(function
    | Term.FunApp (T_int.Int c, [], _) -> [ c; Z.neg c ]
    | _ -> [])
  |> List.cons Z.zero
  |> List.dedup_and_sort ~compare:Z.compare
  |> List.stable_sort ~compare:(fun a b -> Z.compare (Z.abs a) (Z.abs b))
  |> (fun cs -> List.take cs max_int_candidates)
  |> List.map ~f:T_int.mk_int

let rename_apart senv phi =
  if List.is_empty senv then phi
  else
    Formula.subst
      (Map.Poly.of_alist_exn
      @@ List.map senv ~f:(fun (x, s) ->
          (x, Term.mk_var (Ast.Ident.mk_fresh_tvar ()) s)))
      phi

(** the binder-free relaxation of [not piece] (see above), or [None] when
    the result is not quantifier-free *)
(* Whether the bound [max_int_instances] counts the instances of a universal
   together with those of the universals it is nested in ([chain_bound]), or
   of each block alone, the original reading.  Off by default; set by the
   coordinator.  Why: a Rust-derived clause writes one variable per [forall],
   so each block passes the per-block bound and the instances multiply along
   the chain -- a 33,000-node piece with four nested integer blocks was
   predicted at 4e8 nodes and its build ran 42 s before the run was killed. *)
let binder_free_chain_bound =
  (* global-ok: fallback for direct helper callers outside a ladder policy *)
  ref false

let binder_free_chain_bound_key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let set_binder_free_chain_bound enabled =
  Domain.DLS.set binder_free_chain_bound_key (Some enabled)

let configured_binder_free_chain_bound () =
  Domain.DLS.get binder_free_chain_bound_key

let binder_free_chain_bound_enabled () =
  Option.value (configured_binder_free_chain_bound ())
    ~default:!binder_free_chain_bound

let binder_free_relaxation ?(log = fun (_ : string lazy_t) -> ()) piece =
  let ph = Common.PhaseTime.with_phase in
  let neg =
    Formula.nnf_of @@ Formula.mk_neg
    @@ Ast.Evaluator.elim_onepoint_and_split_binders piece
  in
  let ints = int_literal_candidates neg in
  (* [outer]: the number of instances the universals enclosing [phi] were
     replaced by, counted only with [binder_free_chain_bound] *)
  let rec go ?(outer = 1) phi =
    let go = go ~outer in
    match phi with
    | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, _) ->
        Formula.mk_binop op (go p) (go q)
    | Formula.Bind (Formula.Exists, senv, body, _) -> go (rename_apart senv body)
    | Formula.Bind (Formula.Forall, senv, body, _) -> (
        let is, others =
          List.partition_tf senv ~f:(fun (_, s) ->
              Stdlib.( = ) s T_int.SInt)
        in
        let body = rename_apart others body in
        let n = List.length is in
        let start = if binder_free_chain_bound_enabled () then outer else 1 in
        let count =
          List.fold is ~init:start ~f:(fun acc _ ->
              if acc > max_int_instances then acc else acc * List.length ints)
        in
        let go = if binder_free_chain_bound_enabled () then go_at count else go in
        if n = 0 || List.is_empty ints || count > max_int_instances then
          (if binder_free_chain_bound_enabled () then go_at outer else go)
            (rename_apart is body)
        else
          let rec combos = function
            | [] -> [ [] ]
            | (x, _) :: rest ->
                List.concat_map ints ~f:(fun c ->
                    List.map (combos rest) ~f:(fun cs -> (x, c) :: cs))
          in
          match combos is with
          | subs ->
              Formula.and_of
              @@ List.map subs ~f:(fun sub ->
                  go (Formula.subst (Map.Poly.of_alist_exn sub) body)))
    | Formula.Bind (_, _, _, _) -> Formula.mk_true ()
    | _ when Formula.is_quantifier_free phi -> phi
    | _ -> Formula.mk_true ()
  and go_at outer phi = go ~outer phi in
  (* the size [go neg] will have, computed without building it, and the
     deepest nesting of universals it instantiates: each instantiated
     universal multiplies its body by its instance count *)
  let rec predicted ?(outer = 1) phi =
    let predicted = predicted ~outer in
    match phi with
    | Formula.BinaryOp ((Formula.And | Formula.Or), p, q, _) ->
        let a, d1 = predicted p and b, d2 = predicted q in
        (1. +. a +. b, max d1 d2)
    | Formula.Bind (Formula.Exists, _, body, _) -> predicted body
    | Formula.Bind (Formula.Forall, senv, body, _) ->
        let n =
          List.count senv ~f:(fun (_, s) -> Stdlib.( = ) s T_int.SInt)
        in
        let start = if binder_free_chain_bound_enabled () then outer else 1 in
        let count =
          List.fold (List.init n ~f:Fn.id) ~init:start ~f:(fun acc _ ->
              if acc > max_int_instances then acc else acc * List.length ints)
        in
        if n = 0 || List.is_empty ints || count > max_int_instances then
          predicted body
        else
          let b, d =
            if binder_free_chain_bound_enabled () then predicted_at count body
            else predicted body
          in
          (Float.of_int (count / start) *. (b +. 1.), d + 1)
    | Formula.Bind (_, _, _, _) -> (1., 0)
    | _ when Formula.is_quantifier_free phi ->
        (Float.of_int (Formula.ast_size phi), 0)
    | _ -> (1., 0)
  and predicted_at outer phi = predicted ~outer phi in
  log
  @@ lazy
       (let size, depth = predicted neg in
        sprintf
          "[scalar pin] binder-free relaxation to build: negation %d nodes, %d \
           integer candidates, predicted %.3g nodes, instantiated universals \
           nested %d deep"
          (Formula.ast_size neg) (List.length ints) size depth);
  let built = ph "relax-binder-free-build" (fun () -> go neg) in
  let r = ph "relax-binder-free-simplify" (fun () -> Ast.Evaluator.simplify built) in
  log
  @@ lazy
       (sprintf
          "[scalar pin] binder-free relaxation: negation %d nodes, built %d, \
           simplified %d"
          (Formula.ast_size neg) (Formula.ast_size built) (Formula.ast_size r));
  if Formula.is_quantifier_free r then Some r else None

(* The relaxations instantiate the piece without splitting reads of
   concatenations ([SeqInstantiation.instantiate_deep ~split_reads:false]).
   The split is an identity, so each relaxation is the same formula up to
   equivalence and has the same models; it helps a solver only under a
   quantified hypothesis, and a relaxation is kept only when it is
   quantifier-free.  On an input whose pieces read concatenations of sequence
   literals the split, with the simplification after it, took one relaxation
   to 6.2 million nodes and 45 s of CPU (against 0.02 s without it), past any
   deadline, since a deadline is read only between relaxations. *)
let inst_relaxation ?(skolem = false) piece =
  Formula.nnf_of @@ Formula.mk_neg
  @@ SeqInstantiation.instantiate_deep ~split_reads:false
  @@
  if skolem then
    (* [P] with its positive universals made free (exact for validity, so
       its negation is exact for satisfiability) and its one-point binders
       eliminated (equivalent), before the instantiation *)
    SeqInstantiation.skolemize_positive_universals
    @@ Common.PhaseTime.with_phase "relax-onepoint" (fun () ->
        Ast.Evaluator.elim_onepoint_and_split_binders piece)
  else piece

(** quantifier-free formulas every model of [not piece] satisfies, in the
    order they are asked for guesses *)
let relaxations piece =
  let neg = Formula.nnf_of (Formula.mk_neg piece) in
  let inst = inst_relaxation piece in
  let exact = inst_relaxation ~skolem:true piece in
  List.filter ~f:Formula.is_quantifier_free
    [ inst; exact; drop_quantified neg ]

(** [relaxations piece] as lazy values, in the same order, each built only
    when forced; a forced value that is not quantifier-free is to be skipped.
    For a caller with a deadline ([refute]'s [expired]): building the two
    instantiated relaxations of one piece was measured at 17-25 s on a
    Rust-derived clause, so building all three before asking any guess spends
    a deadline many times over. *)
let lazy_relaxations piece =
  let ph = Common.PhaseTime.with_phase in
  let neg = lazy (Formula.nnf_of (Formula.mk_neg piece)) in
  [
    lazy (ph "relax-inst" @@ fun () -> inst_relaxation piece);
    lazy (ph "relax-exact" @@ fun () -> inst_relaxation ~skolem:true piece);
    lazy (ph "relax-drop" @@ fun () -> drop_quantified (Lazy.force neg));
  ]

(** The relaxations of [piece] a caller with [expired] may use: without it,
    [relaxations piece], all built at once; with it, the lazy ones, each
    forced only while [expired ()] is false, the quantifier-free among them
    kept.  Same formulas in the same order when nothing expires. *)
let relaxations_until ?expired piece =
  match expired with
  | None -> Sequence.of_list (relaxations piece)
  | Some expired ->
      Sequence.of_list (lazy_relaxations piece)
      |> Sequence.take_while ~f:(fun _ -> not (expired ()))
      |> Sequence.map ~f:Lazy.force
      |> Sequence.filter ~f:Formula.is_quantifier_free

(** [relaxations_until], with [binder_free] the binder-free relaxation
    first (built only when reached, and only when [expired] has not
    fired) *)
let relaxations_with ?log ?expired ~binder_free piece =
  let rest = relaxations_until ?expired piece in
  if not binder_free then rest
  else
    let first =
      Sequence.of_lazy
        (lazy
          (if match expired with Some f -> f () | None -> false then
             Sequence.empty
           else
             Sequence.of_list
               (Option.to_list
                  (Common.PhaseTime.with_phase "relax-binder-free" (fun () ->
                       binder_free_relaxation ?log piece)))))
    in
    Sequence.append first rest


(** a closed value of sort [s] for a variable the guessed model leaves
    unassigned: [0], [0.0] or [false], and with [compound] also a tuple of
    such values, or a datatype's constructor of fewest arguments among those
    whose arguments all have one, applied to them (a constructor reaching
    back to a datatype being built is not taken, so the recursion ends);
    [None] for any other sort (a sort variable, an uninterpreted sort, an
    array, a sequence, ...).  Any closed value of the right sort will do:
    the point is only a candidate, and it is reported only after the
    pinned negation is proved valid there. *)
let rec default_value ?(compound = false) ?(building = []) = function
  | T_int.SInt -> Some (T_int.zero ())
  | T_real.SReal -> Some (T_real.rzero ())
  | T_bool.SBool -> Some (T_bool.mk_false ())
  | T_tuple.STuple sorts when compound ->
      Option.map
        (Option.all (List.map sorts ~f:(default_value ~compound ~building)))
        ~f:(T_tuple.mk_tuple_cons sorts)
  | T_dt.SDT dt as sort
    when compound && Datatype.is_dt dt
         && not (List.mem building sort ~equal:Stdlib.( = )) ->
      Datatype.conses_of dt
      |> List.stable_sort ~compare:(fun c1 c2 ->
          Int.compare
            (List.length (Datatype.sels_of_cons c1))
            (List.length (Datatype.sels_of_cons c2)))
      |> List.find_map ~f:(fun cons ->
          Option.map
            (Option.all
               (List.map (Datatype.sorts_of_cons dt cons)
                  ~f:(default_value ~compound ~building:(sort :: building))))
            ~f:(T_dt.mk_cons dt (Datatype.name_of_cons cons)))
  | _ -> None

(* Applicability: which pieces no pin can act on, decided before any question.

   [opaque_sort s] holds when EVERY value of sort [s] contains an element of an
   uninterpreted sort or a sort variable: such a sort itself, a tuple with such
   a component, or a datatype each of whose constructors takes such an argument
   (a datatype met again while it is being examined counts as not opaque, so
   this under-approximates and claims opacity only where every value has such
   an element).  Arrays and sequences are never opaque (a constant array, the
   empty sequence).

   Why a piece with a free variable of opaque sort admits no point.  [point_of]
   needs a CLOSED value for every free variable.  A variable the model leaves
   unassigned takes [default_value], which is [None] for an opaque sort (the
   defaults are built from integers, reals and Booleans only, and a tuple or a
   datatype gets one only when every component, or every argument of one
   constructor, has one).  A variable the model assigns gets the decoded model
   value, and the decoder renders an element of an uninterpreted sort -- a
   sort variable is declared to the solver as one -- as a variable (Z3 names
   it [s!val!k]), so a value containing one is open and the point is dropped.
   So the guesses of such a piece are asked and every one is thrown away,
   which on Rust-derived inputs, whose clauses quantify over generic element
   types, was most of what this pin asked.  This rests on the decoder fact
   alone; if a model value of an uninterpreted sort were ever decoded as a
   closed term, a rejected piece could have had a point. *)
let rec opaque_sort ?(building = []) = function
  | Sort.SVar _ | T_dt.SUS _ -> true
  | T_tuple.STuple sorts -> List.exists sorts ~f:(opaque_sort ~building)
  | T_dt.SDT dt as sort
    when Datatype.is_dt dt && not (List.mem building sort ~equal:Stdlib.( = ))
    ->
      let conses = Datatype.conses_of dt in
      (not (List.is_empty conses))
      && List.for_all conses ~f:(fun cons ->
          List.exists (Datatype.sorts_of_cons dt cons)
            ~f:(opaque_sort ~building:(sort :: building)))
  | _ -> false

(** the free variables of [vars] at an opaque sort ([opaque_sort]) *)
let opaque_vars vars = List.filter vars ~f:(fun (_, s) -> opaque_sort s)

(** the cheapest relaxation of [not piece]: its negation normal form with the
    quantified parts reached through conjunctions and disjunctions replaced by
    [true].  Every model of [not piece] satisfies it, so when it has no model
    neither has [not piece]; every pin reads only a model of a strengthening
    of [not piece] or a proof that [not piece] holds at a point (which needs a
    model of [not piece] too), so no pin can act on such a piece *)
let cheapest_relaxation piece = drop_quantified (Formula.nnf_of (Formula.mk_neg piece))

(** whether [x] is a model's name for an element of an uninterpreted sort: the
    decoder renders such an element as a variable named [<sort>!val!<k>] (Z3's
    own name for it), distinct names denoting distinct elements *)
let is_element (Ast.Ident.Tvar name) = String.is_substring name ~substring:"!val!"

(** the point [model] gives [vars], each a closed value, or [None].  A
    variable the model leaves unassigned takes [default_value] and, where that
    is [None], the only value of its sort when the sort has exactly one
    ([SeqInstantiation.singleton_value], exact where it answers): such a
    variable has that value in every model, so filling it in adds no choice
    and the point is the one the model gives.  Without this, a free variable
    of a one-value sort that nothing in the relaxation mentions -- which a
    model leaves unassigned, as when a single-constructor split turns a
    tuple's unit field into a variable of its own -- dropped every guess.
    The event [unique-value] counts the variables so filled.

    With [open_values] the point may be OPEN: a value whose only variables are
    element names ([is_element]) is kept with them (event [open-value]), and a
    variable of an opaque sort ([opaque_sort]) that the model leaves unassigned
    is pinned to itself, i.e. left free (event [open-var]).  [proved_at] then
    proves the pinned negation valid for EVERY value of those variables, under
    the premise that distinct element names are distinct ([distinct_elements]),
    which still exhibits a countermodel (see [proved_at]).  Without it such a
    point is dropped, and so is every guess of a piece over a generic element
    type. *)
let point_of ?(default_compound = false) ?(open_values = false) vars
    (model : model) =
  Option.all
  @@ List.map vars ~f:(fun (x, s) ->
      let given = model_find model (x, s) in
      match given with
      | Some (Some t) ->
          if Set.is_empty (Term.tvs_of t) then Some ((x, s), t)
          else if open_values && Set.for_all (Term.tvs_of t) ~f:is_element then (
            (* [open_point]: the element constants stay free *)
            Common.PhaseTime.event_here "open-value";
            Some ((x, s), t))
          else None
      | Some None | None -> (
          match default_value ~compound:default_compound s with
          | Some t -> Some ((x, s), t)
          | None -> (
              match SeqInstantiation.singleton_value s with
              | Some t ->
                  Common.PhaseTime.event_here "unique-value";
                  Some ((x, s), t)
              | None when open_values && opaque_sort s ->
                  (* [open_point]: the variable stays free *)
                  Common.PhaseTime.event_here "open-var";
                  Some ((x, s), Term.mk_var x s)
              | None -> None)))

(** [open_point]: the element variables ([is_element]) of a point's values and
    the variables a point leaves free (pinned to themselves), with their
    sorts; empty for a closed point *)
let open_vars_of point =
  List.concat_map point ~f:(fun ((x, _), t) ->
      Set.to_list (Term.term_sort_env_of t)
      |> List.filter ~f:(fun (y, _) ->
             is_element y || Ast.Ident.tvar_equal x y))
  |> List.dedup_and_sort ~compare:Stdlib.compare

(** pairwise distinctness of the element variables of [open_vars] of one
    sort: the premise under which an open point's negation is proved *)
let distinct_elements open_vars =
  let elems = List.filter open_vars ~f:(fun (y, _) -> is_element y) in
  Formula.and_of
  @@ List.concat_mapi elems ~f:(fun i (y, s) ->
         List.filter_mapi elems ~f:(fun j (z, s') ->
             if j > i && String.equal (Term.str_of_sort s) (Term.str_of_sort s') then
               Some (Formula.mk_neg (Formula.eq (Term.mk_var y s) (Term.mk_var z s')))
             else None))

let excluding point =
  let point =
    List.filter point ~f:(fun (_, t) -> Set.is_empty (Term.tvs_of t))
  in
  Formula.mk_neg
  @@ Formula.and_of
  @@ List.map point ~f:(fun ((x, s), t) -> Formula.eq (Term.mk_var x s) t)

(** [Some p] when [not piece] at a point [p] is shown to hold in SOME model of
    the background theory, i.e. [p] is shown to be a countermodel of [piece],
    and [None] when nothing is shown.  [p] is [point] itself, or, with
    [choose_relations], [point] with the tables of some of its arrays taken
    from a model (see [choose] below); every check that follows is made at
    [p].  [Q = not piece[point]] is a sentence (every free variable of
    [piece] is pinned), split into its top-level conjuncts.

    Without [residual_sat]: [Q] is proved VALID, one conjunct at a time, and
    the point holds when every conjunct is proved.  A valid [Q] holds in
    every model, and the theory has one.

    With [residual_sat] (the switch [drop_valid_premises_before_pin]): each
    conjunct is still asked to be proved valid, and the quantified conjuncts
    not proved are KEPT; the point holds when every quantifier-free conjunct
    is proved and [residual_sat] returns a model of the conjunction [R] of
    the kept ones.  Why this is sound.  Write [Q = V /\ R], [V] the conjuncts
    proved valid.  A valid sentence is true in every model of the theory, so
    in any model [M], [M |= Q] iff [M |= R]: dropping [V] does not change
    the models of the negation.  A model of [R] is therefore a model of [Q],
    in which [piece], hence its clause, fails at the point; the constraint is
    not valid in that model, which is a refutation (satisfiability is truth
    in EVERY model, so one model falsifying it suffices).  [residual_sat]
    must return a model only when [R] has one -- an answer of the solver's
    [sat] -- and nothing may be read from [None].  Why it is worth asking.
    A premise of a Rust-derived call-site clause is a universal over
    sequences, [forall t. t <> a \/ exists s. len s = 1 /\ forall k. ...],
    which holds at the point by a witness [s] the instantiation does not
    offer ([unit 1], a term the clause never writes), so its validity proof
    fails; and the whole negation, asked for a model with the other
    quantified premises (laws over sequences) still in it, is left
    undecided by the solver, whose model has to satisfy every one of them.
    With the conjuncts proved valid dropped, the solver answered [sat] on
    that input when asked by hand, where the whole negation timed out at
    20 s. *)
let rec proved_at ?(free_relations = false) ?(choose_relations = false)
    ?residual_sat ~log ~ask piece point =
  let sub =
    Map.Poly.of_alist_exn @@ List.map point ~f:(fun ((x, _), t) -> (x, t))
  in
  let q = Formula.nnf_of @@ Formula.mk_neg @@ Formula.subst sub piece in
  let qf, quantified =
    List.partition_tf (Formula.conjuncts_list_of q)
      ~f:Formula.is_quantifier_free
  in
  (* [free_relations]: the same conjuncts before the point is substituted,
     position for position (substituting closed values changes neither the
     conjunct structure nor which conjuncts are quantifier-free); [None] when
     the two lists do not align, and then nothing is freed *)
  let unpinned =
    if not (free_relations || choose_relations) then None
    else
      let qu = Formula.nnf_of @@ Formula.mk_neg piece in
      let qfu, quantifiedu =
        List.partition_tf (Formula.conjuncts_list_of qu)
          ~f:Formula.is_quantifier_free
      in
      if
        List.length qfu = List.length qf
        && List.length quantifiedu = List.length quantified
      then Some (qfu @ quantifiedu)
      else None
  in
  (* An open point ([point_of ~open_values]): [D], the distinctness of its
     element variables, becomes a premise of each conjunct proved valid and a
     conjunct of the residual question.  Sound: a conjunct [D => c] valid for
     every value of the open variables holds in every model at every distinct
     choice of them; the theory has a model with as many distinct elements of
     each uninterpreted sort as the guess named (the guessed model is one), so
     some model and choice satisfy [D] and with it every proved conjunct, and
     a model of [D /\ R] (the residual) is a model of every conjunct.  For a
     closed point [D] is [true] and nothing changes. *)
  let d = distinct_elements (open_vars_of point) in
  let guard c = if Formula.is_true d then c else Formula.mk_imply d c in
  let conjuncts =
    List.map (qf @ quantified)
      ~f:(fun c -> SeqInstantiation.skolemize_positive_universals (guard c))
  in
  log
  @@ lazy
       (sprintf "[scalar pin] point %s: %d quantifier-free and %d quantified conjuncts"
          (String.concat ~sep:", "
          @@ List.map point ~f:(fun ((x, _), t) ->
              Ast.Ident.name_of_tvar x ^ " = " ^ Term.str_of t))
          (List.length qf) (List.length quantified));
  List.iteri conjuncts ~f:(fun i c ->
      log
      @@ lazy
           (sprintf "[scalar pin] conjunct %d: %s" i (Formula.str_of c)));
  let prove i c =
    match
      SeqInstantiation.prove_valid ~enabled:true
        ~already_valid:(fun _ -> false)
        ~ask [ c ]
    with
    | `Valid ->
        log (lazy (sprintf "[scalar pin] conjunct %d proved" i));
        true
    | `Undecided ->
        log (lazy (sprintf "[scalar pin] conjunct %d NOT proved" i));
        false
  in
  match residual_sat with
  | None ->
      (* one conjunct at a time, stopping at the first not proved: the same
         answer as asking [prove_valid] the list, which is a conjunction of its
         clauses, with the failing conjunct named in the trace *)
      if List.for_alli conjuncts ~f:prove then Some point else None
  | Some sat ->
      (* Every conjunct is still asked to be proved valid, the
         quantifier-free ones first and the first of those not proved
         rejecting the point as above; a QUANTIFIED conjunct not proved is
         kept, unskolemized, and the point is a countermodel when the
         conjunction of the kept ones has a model ([residual_sat]'s
         contract). *)
      let originals = qf @ quantified in
      let n_qf = List.length qf in
      (* [free_relations]: the residual question with every array variable
         of the point that occurs in some kept conjunct and in no proved one
         left free instead of pinned to the guessed table.  Sound: the proved
         conjuncts do not mention those arrays, so they stay valid whatever
         the arrays are, and a model of the residual with the arrays free
         picks values for them at which every kept conjunct holds, which with
         the rest of the point is a countermodel.  Why: the guess comes from
         a relaxation that drops the laws of opaque relations (an index map
         that is functional, total and injective), so the table the model
         gives such a relation violates them, while the conjuncts that make
         the countermodel need other tables pinned to be proved *)
      let residual_of kept_idx =
        let kept = List.map kept_idx ~f:(List.nth_exn originals) in
        match unpinned with
        | None -> kept
        | Some unp ->
            let fvs idxs =
              Set.Poly.union_list
              @@ List.map idxs ~f:(fun i -> Formula.fvs_of (List.nth_exn unp i))
            in
            let proved_idx =
              List.filter (List.init (List.length originals) ~f:Fn.id)
                ~f:(fun i -> not (List.mem kept_idx i ~equal:Int.equal))
            in
            let in_kept = fvs kept_idx and in_proved = fvs proved_idx in
            let freed =
              List.filter_map point ~f:(fun ((x, s), _) ->
                  if free_relations && Term.is_array_sort s && Set.mem in_kept x
                     && not (Set.mem in_proved x)
                  then Some x
                  else None)
            in
            if List.is_empty freed then kept
            else (
              Common.PhaseTime.event_here "freed-relation";
              log
              @@ lazy
                   (sprintf "[scalar pin] residual with %s left free"
                      (String.concat ~sep:", "
                      @@ List.map freed ~f:Ast.Ident.name_of_tvar));
              let sub' =
                Map.Poly.filter_keys sub ~f:(fun x ->
                    not (List.mem freed x ~equal:Ast.Ident.tvar_equal))
              in
              List.map kept_idx ~f:(fun i ->
                  Formula.subst sub' (List.nth_exn unp i)))
      in
      let rec go i kept = function
        | [] -> (
            match List.rev kept with
            | [] -> Some point
            | kept -> (
                match sat (Formula.and_of (d :: residual_of kept)) with
                | Some _ ->
                    log
                    @@ lazy
                         (sprintf
                            "[scalar pin] %d unproved quantified conjuncts \
                             have a model: a countermodel"
                            (List.length kept));
                    Some point
                | None ->
                    log
                    @@ lazy
                         (sprintf
                            "[scalar pin] no model of the %d unproved \
                             quantified conjuncts"
                            (List.length kept));
                    if choose_relations then choose kept else None))
        | (_, c) :: rest ->
            if prove i c then go (i + 1) kept rest
            else if i < n_qf then None
            else go (i + 1) (i :: kept) rest
      (* [choose_relations]: when the kept conjuncts have no model at the
         guessed tables, ask for one with EVERY array of the point that occurs
         in a kept conjunct left free -- also those a proved conjunct mentions,
         which [free_relations] keeps pinned -- and take the tables that model
         gives as a new point, which is then checked from the start like any
         other ([proved_at] without this step, so at most one new point per
         point).  Sound: the new point is only a candidate; whatever is
         accepted is accepted by the checks above at that point.  Why: the
         guess comes from a relaxation that drops the laws the clause states
         of an opaque relation, so the table it picks for a relation that a
         proved conjunct also reads can make a kept universal false at the
         point, although another table makes the kept conjuncts true and
         leaves the proved ones valid.  Element names of the new model are
         mapped back to the point's element variables they are the values of;
         any other element is given a fresh name, so the distinctness premise
         recomputed at the new point covers it. *)
      and choose kept_idx =
        match unpinned with
        | None -> None
        | Some unp -> (
            let in_kept =
              Set.Poly.union_list
              @@ List.map kept_idx ~f:(fun i ->
                  Formula.fvs_of (List.nth_exn unp i))
            in
            let chosen =
              List.filter_map point ~f:(fun ((x, s), _) ->
                  if Term.is_array_sort s && Set.mem in_kept x then Some (x, s)
                  else None)
            in
            if List.is_empty chosen then None
            else
              let is_chosen x =
                List.exists chosen ~f:(fun (y, _) -> Ast.Ident.tvar_equal x y)
              in
              let sub' = Map.Poly.filter_keys sub ~f:(Fn.non is_chosen) in
              let kept =
                List.map kept_idx ~f:(fun i ->
                    Formula.subst sub' (List.nth_exn unp i))
              in
              log
              @@ lazy
                   (sprintf "[scalar pin] choosing tables of %s for the %d kept conjuncts"
                      (String.concat ~sep:", "
                      @@ List.map chosen ~f:(fun (x, _) -> Ast.Ident.name_of_tvar x))
                      (List.length kept));
              match sat (Formula.and_of (d :: kept)) with
              | None ->
                  log (lazy "[scalar pin] no tables make the kept conjuncts true");
                  None
              | Some model -> (
                  (* the model's element for each element variable of the
                     point, read back to that variable *)
                  let back =
                    List.filter_map (open_vars_of point) ~f:(fun (e, s) ->
                        if not (is_element e) then None
                        else
                          match Ast.LogicOld.model_find model (e, s) with
                          | Some (Some (Term.Var (v, _, _))) when is_element v ->
                              Some (v, Term.mk_var e s)
                          | _ -> None)
                  in
                  let back =
                    List.dedup_and_sort back ~compare:(fun (a, _) (b, _) ->
                        Ast.Ident.tvar_compare a b)
                  in
                  let table (x, s) =
                    match Ast.LogicOld.model_find model (x, s) with
                    | Some (Some t) ->
                        let ren =
                          Map.Poly.of_alist_exn
                          @@ List.filter_map
                               (Set.to_list (Term.term_sort_env_of t))
                               ~f:(fun (v, sv) ->
                                 if not (is_element v) then None
                                 else
                                   match
                                     List.Assoc.find back v
                                       ~equal:Ast.Ident.tvar_equal
                                   with
                                   | Some e -> Some (v, e)
                                   | None ->
                                       Some
                                         ( v,
                                           Term.mk_var
                                             (Ast.Ident.Tvar
                                                (Ast.Ident.name_of_tvar v ^ "_chosen"))
                                             sv ))
                        in
                        let t = Term.subst ren t in
                        if Set.for_all (Term.tvs_of t) ~f:is_element then
                          Some ((x, s), t)
                        else None
                    | Some None | None -> None
                  in
                  match Option.all (List.map chosen ~f:table) with
                  | None ->
                      log (lazy "[scalar pin] chosen tables are not closed");
                      None
                  | Some tables ->
                      Common.PhaseTime.event_here "chosen-relations";
                      let point' =
                        List.map point ~f:(fun ((x, s), t) ->
                            match
                              List.find tables ~f:(fun ((y, _), _) ->
                                  Ast.Ident.tvar_equal x y)
                            with
                            | Some (_, t') -> ((x, s), t')
                            | None -> ((x, s), t))
                      in
                      proved_at ~free_relations ~choose_relations:false
                        ~residual_sat:sat ~log ~ask piece point'))
      in
      go 0 [] (List.zip_exn originals conjuncts)

(** A countermodel of [and_of clauses], as the point of one clause's free
    variables at which that clause is proved false in every model, or
    [None].  [guess] is asked for a model of quantifier-free formulas only,
    and what it returns is never reported unproved; [ask] is a validity
    question of which only [`Valid] is read.  Clauses whose index
    [already_valid] holds are skipped.  At most [max_points] points are
    tried in all.  Nothing is asked when [enabled] is false.  With
    [expired], no further clause, piece or relaxation is started once
    [expired ()] holds, nor a further guess asked, and a relaxation is built only when it is reached
    ([relaxations_until]); this only stops the search earlier, so a point it
    returns is proved as without it.  Without [expired] the search is the
    one above, step for step.  With [residual_sat], a point is also
    accepted when the quantified conjuncts of its pinned negation that are
    not proved valid have a model ([proved_at]); [residual_sat] is a
    satisfiability question of which only a model is read; with
    [choose_relations] as well, a point whose kept conjuncts have no model is
    retried once with tables of its arrays taken from a model of those
    conjuncts, and the point returned is the one proved.  With
    [skip_opaque] (and without [open_values]), a piece with a free variable at an opaque sort
    ([opaque_sort]) is skipped before any question, and with [infeasible] (a
    satisfiability question that must hold only on [unsat]) a piece whose
    [cheapest_relaxation] it shows to have no model is skipped before its
    relaxations are built; neither skips a piece at which a point could have
    been proved, so a point found is one found without them.  With
    [search_complete], it is set, when the search returns, to whether it
    returned [None] having gone through every piece of every clause not
    skipped by [already_valid] with no clause, piece, relaxation or guess
    left out for [expired] or for the [max_points] count (a guess that
    [guess] itself declines is not seen here; the caller's budget tells
    those apart); it is set to [false] when [enabled] is false or a point
    is returned, and the search is the same with and without it.  With
    [closed_pieces], a piece with no free variable is tried at the empty
    point (no guess is asked; it counts as one point): its negation is a
    sentence, and proving it valid shows the piece false in every model, the
    argument above with nothing substituted; without it such a piece is
    skipped. *)
let refute ?(log = fun (_ : string lazy_t) -> ()) ?(default_compound = false)
    ?(open_values = false) ?(open_relations = false) ?(choose_relations = false)
    ?(closed_pieces = false)
    ?(binder_free_relaxation = false) ?(skip_opaque = false) ?infeasible ?expired
    ?residual_sat ?search_complete ~enabled ~already_valid
    ~(guess : Formula.t -> model option) ~ask clauses =
  let set_complete b = Option.iter search_complete ~f:(fun r -> r := b) in
  set_complete false;
  if not enabled then None
  else
    let tried = ref 0 in
    let expired_now () = match expired with Some f -> f () | None -> false in
    let try_piece piece =
      Common.PhaseTime.event_here ~in_copy:false "piece";
      match free_vars piece with
      | Some [] when closed_pieces ->
          if !tried >= max_points || expired_now () then None
          else (
            incr tried;
            log (lazy "[scalar pin] closed piece: its negation asked at the empty point");
            Common.PhaseTime.event_here ~in_copy:false "closed-piece";
            let r =
              proved_at ~free_relations:open_relations ~choose_relations
                ?residual_sat ~log ~ask piece []
            in
            if Option.is_some r then
              Common.PhaseTime.event_here ~in_copy:false "closed-piece-refuted";
            r)
      | None | Some [] ->
          log (lazy "[scalar pin] piece skipped: no free variable or one at two sorts");
          Common.PhaseTime.event_here ~in_copy:false "skip-novars";
          None
      | Some vars
        when skip_opaque && (not open_values)
             && not (List.is_empty (opaque_vars vars)) ->
          (* [opaque_sort]: no guess of this piece can give a closed point *)
          log
          @@ lazy
               (sprintf "[scalar pin] piece skipped: free variables at an opaque sort (%s)"
                  (String.concat ~sep:", "
                  @@ List.map (opaque_vars vars) ~f:(fun (x, s) ->
                      Ast.Ident.name_of_tvar x ^ " : " ^ Term.str_of_sort s)));
          Common.PhaseTime.event_here ~in_copy:false "skip-opaque";
          None
      | Some _
        when match infeasible with
             | Some infeasible -> infeasible (cheapest_relaxation piece)
             | None -> false ->
          (* [cheapest_relaxation]: [not piece] has no model *)
          log (lazy "[scalar pin] piece skipped: its relaxation has no model");
          Common.PhaseTime.event_here ~in_copy:false "skip-infeasible";
          None
      | Some vars ->
          Sequence.find_map
            (relaxations_with ~log ?expired ~binder_free:binder_free_relaxation
               piece) ~f:(fun relaxed ->
              log
              @@ lazy
                   (sprintf "[scalar pin] relaxation: %s"
                      (Formula.str_of relaxed));
              let rec go excluded k =
                if k = 0 || !tried >= max_points || expired_now () then None
                else
                  match guess (Formula.and_of (relaxed :: excluded)) with
                  | None -> None
                  | Some model -> (
                      match point_of ~default_compound ~open_values vars model with
                      | None ->
                          log
                          @@ lazy
                               (sprintf
                                  "[scalar pin] guess gives no closed point: %s"
                                  (String.concat ~sep:"; "
                                  @@ List.map vars ~f:(fun (x, s) ->
                                      sprintf "%s : %s = %s"
                                        (Ast.Ident.name_of_tvar x)
                                        (Term.str_of_sort s)
                                        (match
                                           model_find model (x, s)
                                         with
                                        | None -> "(absent)"
                                        | Some None -> "(unassigned)"
                                        | Some (Some t) -> Term.str_of t))));
                          None
                      | Some point ->
                          incr tried;
                          Common.PhaseTime.event_here ~in_copy:false "point";
                          match
                            proved_at ~free_relations:open_relations
                              ~choose_relations ?residual_sat ~log ~ask piece
                              point
                          with
                          | Some point -> Some point
                          | None -> go (excluding point :: excluded) (k - 1))
              in
              go [] guesses_per_relaxation)
    in
    let found =
      List.find_mapi clauses ~f:(fun i c ->
          if already_valid i || expired_now () then None
          else begin
            log
            @@ lazy
                 (sprintf "[scalar pin] clause %d (points tried so far %d): %s"
                    i !tried (Formula.str_of c));
            List.find_map
              (SeqInstantiation.pieces
                 (Ast.Evaluator.simplify (Formula.nnf_of c)))
              ~f:(fun piece -> if expired_now () then None else try_piece piece)
          end)
    in
    (* [expired] only turns from false to true, so not expired now means no
       check during the search saw it expired; [tried] below [max_points]
       means the count never stopped a guess *)
    set_complete
      (Option.is_none found && !tried < max_points && not (expired_now ()));
    (* an open point's open values are reported unassigned: the countermodel
       holds at every distinct choice of them *)
    Option.map found
      ~f:(List.map ~f:(fun (b, t) ->
              (* with [open_relations] an array may have been left free in
                 the residual question, so arrays are reported unassigned *)
              ( b,
                if Set.is_empty (Term.tvs_of t)
                   && not (open_relations && Term.is_array_sort (snd b))
                then Some t
                else None )))
