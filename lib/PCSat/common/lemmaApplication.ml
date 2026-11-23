(* Proving a piece of the zero-unknown verdict by applying its quantified
   hypotheses forward, one instance at a time.

   The question.  A piece [phi] is valid exactly when its negation [N =
   nnf (not phi)] is unsatisfiable.  [N] is a conjunction: FACTS (conjuncts
   that bind no array or sequence at their top) and HYPOTHESES (conjuncts
   [forall xs. d_1 \/ ... \/ d_n] binding an array or a sequence).  A lemma
   the clause calls is such a hypothesis, [not P_1 \/ ... \/ not P_k \/ C],
   and so is the negated goal [forall ys. not B].

   The rule.  For a hypothesis [H] and a substitution [theta] of all its
   binders, the instance [H theta = e_1 \/ ... \/ e_n] follows from [N].
   Each disjunct [e_i] is asked about alone: when [facts /\ e_i] is
   unsatisfiable (a validity question the caller's [valid] proves), [e_i] is
   dropped.  If every disjunct is dropped, [N] is unsatisfiable and [phi] is
   valid.  If exactly one is left, it follows from [N] and becomes a fact for
   the next instances.  Anything else is no conclusion.
   Soundness: [N] implies [facts] and [H theta]; [facts] implies the negation
   of every dropped disjunct; so [N] implies the one left (or [false] when
   none is).  Only proofs of validity are read, never a model, and a fact
   is only ever added as a consequence of [N], so [true] is returned only
   when [phi] is valid in every model the caller's [valid] quantifies over.

   Why asked one disjunct at a time.  On a Rust-derived filter's
   transitivity law (a lemma applied at the premises' witnesses, the goal at
   the lemma's joined index map), each of the sixteen small questions is
   decided in about 0.1 s, while the same instances asked as one question,
   and the uninstantiated piece, are left undecided by z3 and cvc5 at 30 s:
   the solver does not find the order in which the lemma's premises have to
   be discharged before its conclusion meets the goal.

   Which instances.  The binders of [H] that are not index maps are matched
   against the facts' ground terms ([SeqInstantiation.matched_substitutions]:
   a lemma's premise [R(a, s, b)] against the fact [R(a, x, b)]).  An index
   map binder [f] ([Int -> _] array) read as [nth S (select f _)] with [S]
   closed by that match is offered the free maps [g] the facts read as
   [nth S (select g _)] (the map that belongs to the sequence [S]); one read
   as [nth (p ++ q) (select f _)] is offered first the joins
   [lambda k. ite (k < c) (g[k]) (h[k - c] + d)] of two such free maps, [c]
   the length of a proper prefix of another closed concatenation of the
   body and [d] of [p ++ q] -- the index map of a filter's visited items over
   the concatenation of two runs.  With [offer_read_maps], an index map
   binder is then also offered, after those, every free variable of its sort
   that the facts read ([select g _]) and that was not offered already, one
   candidate per such variable ([read_map_candidates]).  Every instance is an
   instance, so the choice affects only which are tried.  At most [max_instances] per
   hypothesis and round, [max_rounds] rounds, [max_questions] questions in
   all.

   The extended route ([extended]).  Five additions, each exact or a choice
   of which questions to ask, so the soundness argument above is unchanged:
   (1) a piece that is a conjunction is proved conjunct by conjunct, and a
   conclusion that is a conjunction holding a witness goal is split,
   one piece per conjunct ([goal_pieces], distribution of a disjunction over
   one conjunction), and each piece tries its negated goal first; (2) the
   existential facts are opened over fresh variables
   ([skolemize_existential_facts]); (3) a sequence binder is offered the
   one-step extensions [g ++ [e]] of the facts' sequences
   ([extension_candidates]), and, where any is offered, the instances that
   build their terms, then those whose terms the facts relate, are tried
   first ([rank_by_cooccurrence]; with none offered, the instances and their
   order are the plain route's); a hypothesis that leaves a fact is kept for
   the next round, its instances tried there not asked again; (4) a disjunct the facts leave undecided (neither proved
   nor given a countermodel) is asked again by cases: an existential's
   integer binders opened and its widest disjunctive conjunct distributed
   ([case_questions]), and a case still undecided split on an index against
   a concatenation's prefix ([index_cases]); (5) each such case is asked
   beside selections of the facts, smallest first ([fact_tiers]: the
   quantified facts about the instance's opened existentials, its own
   sequences, the disjunct's collections, its other variables, all), a
   refutation from a sub-list of the facts being one from all of them.  At
   most [max_questions_extended] questions.  What it is for: a loop step
   whose new witness extends the invariant's history by the one item [next]
   produced ([fs ++ [f']], [s ++ [v]]), undecided by z3 and cvc5 whole and
   with the witness given, whose cases were each decided in under a second
   beside the two or three facts about their terms. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let max_instances = 8
let max_rounds = 3
let max_questions = 64

(* the extended route asks a disjunct again by cases and fact selections, so
   it is given more questions *)
let max_questions_extended = 192

(* what this process asked and proved, read by the trace and the tests *)
let questions_asked = Atomic.make 0 (* global-ok: process-wide diagnostic total *)
let pieces_tried = Atomic.make 0 (* global-ok: process-wide diagnostic total *)
let pieces_proved = Atomic.make 0 (* global-ok: process-wide diagnostic total *)

(* The extended route, set by the coordinator from its configuration;
   process-wide, as [SeqInstantiation]'s switches are.  With it on, [prove]
   splits a conjunctive conclusion into pieces first ([goal_pieces]) and tries
   each piece's negated goal before the other hypotheses, opens the
   existential facts ([skolemize_existential_facts]), offers a sequence binder
   the one-step extensions [g ++ [e]] of the facts' sequences
   ([extension_candidates]), and tries first the instances whose terms the
   facts relate ([rank_by_cooccurrence]).  Every one of these changes only
   which questions are asked, never what a proof is. *)
let extended = ref false

type policy = {
  extended : bool;
  goal_first_probe : int option;
  offer_read_maps : bool;
  offer_map_lengths : bool;
  retry_with_laws : bool;
  keep_after_fact : bool;
  index_universals : bool;
  trace_disjuncts : bool;
  skip_redundant : bool;
  partial_index_instances : bool;
  extract_reads : bool;
  fork_unreturning : bool;
  remember_outcomes : bool;
}

let policy_key : policy option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let set_policy policy = Domain.DLS.set policy_key (Some policy)
let configured_policy () = Domain.DLS.get policy_key

let extended_enabled () =
  Option.value_map (configured_policy ()) ~default:!extended ~f:(fun p ->
      p.extended)

let with_extended enabled f =
  match configured_policy () with
  | None -> Ref.set_temporarily extended enabled ~f
  | Some policy ->
      let saved = Domain.DLS.get policy_key in
      Domain.DLS.set policy_key (Some { policy with extended = enabled });
      Exn.protect ~f ~finally:(fun () -> Domain.DLS.set policy_key saved)

(* [Some n] (set by the coordinator; [None] by default): with the extended
   route on, a piece some of whose goal pieces have a witness goal that only
   the last-disjunct rule finds (nothing was split) is first given a short
   extended probe -- each goal piece tried goal first with at most [n]
   questions, stopping at the first piece not proved -- before the plain
   route and the full extended route, which skips the pieces the probe
   proved.  Only the order and the question caps change: every question is
   still a validity question whose [`Valid] only is read.  Why: on a loop
   step whose witness goal the plain route never reaches, the plain route
   spent its whole 64-question budget (35-60 s) before the extended route
   proved the piece in 11 questions; the plain route still runs first on
   every piece the probe does not prove, which keeps the input whose pieces
   it proves in about 32 s answering (each probe costs at most [n]
   questions per piece). *)
let goal_first_probe = ref None

let current_goal_first_probe () =
  Option.value_map (configured_policy ()) ~default:!goal_first_probe ~f:(fun p ->
      p.goal_first_probe)

(* the question cap of one [prove_one] call: the probe's while it runs *)
let question_cap_override = ref None

let question_cap_override_key : int option option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let current_question_cap_override () =
  Option.value (Domain.DLS.get question_cap_override_key)
    ~default:!question_cap_override

let with_question_cap_override value f =
  let saved = Domain.DLS.get question_cap_override_key in
  Domain.DLS.set question_cap_override_key (Some value);
  Exn.protect ~f ~finally:(fun () ->
      Domain.DLS.set question_cap_override_key saved)

let question_cap () =
  match current_question_cap_override () with
  | Some n -> n
  | None -> if extended_enabled () then max_questions_extended else max_questions

(* Whether an index map binder is also offered the free maps the facts read
   ([read_map_candidates]); set by the coordinator from its configuration,
   process-wide as [extended] is.  It adds instances only, so it changes
   which questions are asked, never what a proof is. *)
let offer_read_maps = ref false

let offer_read_maps_enabled () =
  Option.value_map (configured_policy ()) ~default:!offer_read_maps ~f:(fun p ->
      p.offer_read_maps)

(* how many such maps were offered beyond the paired ones, read by the
   trace and the census *)
let read_map_offers = Atomic.make 0 (* global-ok: process-wide diagnostic total *)

(* Whether an integer binder of a hypothesis that also binds an index map is
   offered, beside its matched terms, the lengths [seq.len v] that the facts
   reading the map's term bound its reads by ([map_length_candidates]); set
   by the coordinator, process-wide.  It adds instances only (at most
   [max_instances] more per hypothesis and round, tried before the matched
   ones), so it changes which questions are asked, never what a proof is. *)
let offer_map_lengths = ref false

let offer_map_lengths_enabled () =
  Option.value_map (configured_policy ()) ~default:!offer_map_lengths ~f:(fun p ->
      p.offer_map_lengths)

let max_map_lengths = 4

(* how many such instances were offered, read by the trace and the census *)
let map_length_offers = Atomic.make 0 (* global-ok: process-wide diagnostic total *)

(* Whether a disjunct the facts leave undecided is asked again, once per
   candidate, beside one partial instance of a hypothesis that binds exactly
   one sequence ([law_instances]); set by the coordinator, process-wide.  A
   partial instance is a consequence of the negation as every instance is,
   so only which questions are asked changes. *)
let retry_with_laws = ref false

let retry_with_laws_enabled () =
  Option.value_map (configured_policy ()) ~default:!retry_with_laws ~f:(fun p ->
      p.retry_with_laws)

let max_law_retries = 2

(* Whether the plain route keeps a hypothesis one of whose instances left a
   fact for the next round, as the extended route does, instead of dropping
   it; an instance tried before is then not asked again.  Set by the
   coordinator, process-wide.  It changes only which questions are asked.
   Why: a lemma's first instance that left a fact ended its turn for good,
   so its later instances -- among them the one whose conclusion the
   negated goal's fact refutes -- were never asked; the instances of one
   hypothesis feed each other only across rounds. *)
let keep_after_fact = ref false

let keep_after_fact_enabled () =
  Option.value_map (configured_policy ()) ~default:!keep_after_fact ~f:(fun p ->
      p.keep_after_fact)

(* Whether a universal over an integer that indexes a sequence is also a
   hypothesis.  Set by the coordinator, process-wide; off by default.  Such a
   conjunct, [forall i (k ...). ... seq.nth S i ...] binding no array or
   sequence, is otherwise only a fact, handed whole to the solver; with this on
   it is also instantiated here (it stays among the facts as well, so every
   question is asked as before plus the new ones).  Its integer binder [i] read
   as [seq.nth S i] with [S] a closed concatenation [p ++ [e1] ++ ...] is
   offered only the positions of the concatenation's later parts ([len p],
   [len (p ++ [e1])], ...), and such universals are tried before every other
   hypothesis: the positions of the items a window [p ++ [a] ++ [b]] adds,
   where a step's precondition for its next item is read.  A universal with
   no such position is tried after every other hypothesis, at its
   [max_index_instances] best matched instances.  Why the restriction: tried
   at every matched scalar, each instance's range guard was a question the
   facts left undecided, and the piece's question budget ran out before the
   positions were reached.  Its other binders take matched terms as for any
   hypothesis, so a universal over a collection's indices meets the index
   terms that the positional instance just stated as facts.  Every instance of a universal
   follows from it, so only which questions are asked changes, never what a
   proof is.  Why: a closure-preservation goal over [p ++ [a] ++ [b]] needs
   per-item facts assumed for every index of the collection ([forall i k. 0 <=
   i < len s /\ index_is k i -> wf k (nth s i)]) at the index of [b]; z3 and
   cvc5 leave the goal undecided ("incomplete (theory seq)") with the universal
   as given, and z3 proves it in 0.05 s with that one instance added. *)
let index_universals = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let index_universals_enabled () =
  Option.value_map (configured_policy ()) ~default:!index_universals ~f:(fun p ->
      p.index_universals)

(* the integer binders of [senv] that [body] reads a sequence at, each with
   the sequence it indexes *)
let int_nth_binders senv body =
  let ints =
    List.filter_map senv ~f:(fun (x, s) ->
        if Stdlib.( = ) s T_int.SInt then Some x else None)
  in
  if List.is_empty ints then []
  else
    Set.to_list
      (Formula.filtered_terms_of body ~f:(function
        | Term.FunApp (T_seq.SqNth _, [ _; Term.Var (x, _, _) ], _) ->
            List.mem ints x ~equal:Ident.tvar_equal
        | _ -> false))
    |> List.filter_map ~f:(function
      | Term.FunApp (T_seq.SqNth _, [ s; Term.Var (x, _, _) ], _) -> Some (x, s)
      | _ -> None)

(* how many such questions were asked, read by the trace and the census *)
let law_retries = Atomic.make 0 (* global-ok: process-wide diagnostic total *)

(* whether the trace prints each question (facts kept by [usable], whether
   [z3_outcome] refuses it unasked, the answer) and each disjunct the facts
   do not refute in full; a diagnostic that changes no question, set from
   [zero_unknown.lemmas.trace_disjuncts] (default off) *)
let trace_disjuncts = ref false

let trace_disjuncts_enabled () =
  Option.value_map (configured_policy ()) ~default:!trace_disjuncts ~f:(fun p ->
      p.trace_disjuncts)

(* Whether the route leaves out the questions whose answer it can already
   tell, set by the coordinator; process-wide, as its siblings.  With it on:
   an instance is simplified once more after its sequence reads are split
   ([instance_of]); an instance one of whose disjuncts is valid on its face
   ([valid_on_its_face]) is skipped unasked; a disjunct that is the literal
   [false] is refuted unasked; and within one [prove] call (one piece) the
   answer to a question already asked is reused, the question identified up
   to the names of its bound variables ([question_key]).  Every one of these
   changes only which questions are asked, never what a proof is: a skipped
   instance is valid, so it follows from anything and can only ever leave a
   [true] fact, and a reused answer is the one the same question got.
   Why: on Rust-derived layout goals whose pieces the route proved at 63-64
   of its 64 questions, or failed at the cap, about 10-12 of the 64 were
   instances with a guard such as [0 > -1 + len x - len x], the literal
   [true] as a disjunct, the same disjunct asked again under the same facts,
   and [ite]s guarded by [len x < len x] that the split had produced after
   the last simplification. *)
let skip_redundant = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let skip_redundant_enabled () =
  Option.value_map (configured_policy ()) ~default:!skip_redundant ~f:(fun p ->
      p.skip_redundant)

(* how many questions [skip_redundant] answered from a piece's memory, and
   how many instances it skipped unasked, read by the trace and the census *)
let questions_reused = Atomic.make 0 (* global-ok: a process-wide tally, as [questions_asked] *)
let instances_skipped = Atomic.make 0 (* global-ok: a process-wide tally, as [questions_asked] *)

(* [valid_on_its_face d]: [true] only when [d] is valid -- [d] with its
   linear arithmetic atoms put in normal form simplifies to [true].  The
   normal form cancels [len x - len x], which [Evaluator.simplify] alone
   leaves; a formula the normaliser does not handle is not valid on its
   face. *)
let valid_on_its_face d =
  try Formula.is_true (Evaluator.simplify (Normalizer.normalize d))
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [question_key ~law q]: [q] with its bound variables renamed by position
   from names no input carries, paired with which outcome asks it, so that
   two questions get equal keys exactly when they are the same question up to
   the names of their bound variables and are asked the same way. *)
let question_key ~law q =
  let n = ref 0 (* global-ok: local to one key *) in
  ( law,
    Formula.aconv_tvar_norm_scoped
      (fun () ->
        incr n;
        Ident.Tvar (sprintf "#lemma_question%d" !n))
      q )

(* structural equality of two keys; a value that cannot be compared
   structurally is taken as different, which only asks a question again *)
let same_key (l1, q1) (l2, q2) =
  Bool.equal l1 l2
  && (try Stdlib.( = ) q1 q2
      with exn_ when not (Common.Timer.is_async exn_) -> false)

let binds_collection senv =
  List.exists senv ~f:(fun (_, s) ->
      Term.is_array_sort s || SeqInstantiation.is_seq_sort s)

(* a universal binding no array or sequence that reads a sequence at one of
   its integer binders ([index_universals]) *)
let is_index_universal = function
  | Formula.Bind (Formula.Forall, senv, body, _) ->
      (not (binds_collection senv))
      && not (List.is_empty (int_nth_binders senv body))
  | _ -> false

let is_index_map_sort = function
  | T_array.SArray (T_int.SInt, _) -> true
  | _ -> false

(* reads [nth S (select (Var g) _)] of [phi], entering binders, as (S, g) *)
let nth_select_reads phi =
  Set.to_list
  @@ Formula.filtered_terms_of phi ~f:(function
    | Term.FunApp
        ( T_seq.SqNth _,
          [ _; Term.FunApp (T_array.ASelect _, [ Term.Var _; _ ], _) ],
          _ ) ->
        true
    | _ -> false)
  |> List.filter_map ~f:(function
    | Term.FunApp
        ( T_seq.SqNth _,
          [ s; Term.FunApp (T_array.ASelect _, [ Term.Var (g, _, _); _ ], _) ],
          _ ) ->
        Some (s, g)
    | _ -> None)

let concat_lengths u =
  match u with
  | Term.FunApp (T_seq.SqConcat se, _, _) ->
      let ops = SeqInstantiation.flatten_concat u in
      List.init
        (* [flatten_concat] drops empty operands, so a chain of empty
           sequences has no operand and no proper prefix *)
        (Int.max 0 (List.length ops - 1))
        ~f:(fun p ->
          T_seq.mk_len se
            (SeqInstantiation.concat_of se (List.take ops (p + 1))))
  | _ -> []

let is_concat = function
  | Term.FunApp (T_seq.SqConcat _, _, _) -> true
  | _ -> false

(* [index_universals]: the positions offered to the integer binders of
   [forall senv. body] that it reads a sequence at, as (binder, position):
   the lengths of the proper prefixes of each closed concatenation it reads
   there ([concat_lengths]) *)
let index_positions senv body =
  let bound = Set.Poly.of_list (List.map senv ~f:fst) in
  List.concat_map (int_nth_binders senv body) ~f:(fun (x, s) ->
      if is_concat s && Set.is_empty (Set.inter (Term.tvs_of s) bound) then
        List.map (concat_lengths s) ~f:(fun t -> (x, t))
      else [])
  |> List.dedup_and_sort ~compare:Stdlib.compare

(* how many matched instances an index universal with no position is
   tried at, after ranking ([index_universals]) *)
let max_index_instances = 2

(** the terms offered to the index map binder [f] of sort [sort] in [body]
    (already instantiated at every other binder), [free] deciding which
    variables are the piece's own: the free maps the facts pair with the
    sequence [body] reads [f] over and the joins described in the header, the
    joins first when that sequence is a concatenation *)
let map_candidates ~free ~fact_reads f sort body =
  let closed t = Set.for_all (Term.tvs_of t) ~f:free in
  let own =
    List.filter_map (nth_select_reads body) ~f:(fun (s, g) ->
        if Ident.tvar_equal g f && closed s then Some s else None)
    |> SeqInstantiation.dedup_terms
  in
  let maps_of s =
    List.filter_map fact_reads ~f:(fun (s', g) ->
        if Stdlib.( = ) s s' && free g then Some (Term.mk_var g sort) else None)
  in
  let paired = SeqInstantiation.dedup_terms (List.concat_map own ~f:maps_of) in
  let joins =
    match sort with
    | T_array.SArray (T_int.SInt, T_int.SInt) ->
        let inner = List.filter own ~f:is_concat in
        let visited =
          Set.to_list
            (Formula.filtered_terms_of body ~f:(fun t ->
                 is_concat t && closed t))
          |> List.filter ~f:(fun u ->
              not (List.mem inner u ~equal:Stdlib.( = )))
          |> SeqInstantiation.dedup_terms
        in
        let maps =
          List.filter_map fact_reads ~f:(fun (_, g) ->
              if free g then Some (Term.mk_var g sort) else None)
          |> List.filter ~f:(fun t -> Stdlib.( = ) (Term.sort_of t) sort)
          |> SeqInstantiation.dedup_terms
        in
        let join g h c d =
          let k = Ident.mk_fresh_tvar () in
          let kv = Term.mk_var k T_int.SInt in
          let rd a i = T_array.mk_select T_int.SInt T_int.SInt a i in
          T_array.mk_lambda (k, T_int.SInt) T_int.SInt
            (T_bool.ifte (Formula.lt kv c) (rd g kv)
               (T_int.mk_add (rd h (T_int.mk_sub kv c)) d))
        in
        List.concat_map visited ~f:(fun v ->
            List.concat_map (concat_lengths v) ~f:(fun c ->
                List.concat_map inner ~f:(fun u ->
                    List.concat_map (concat_lengths u) ~f:(fun d ->
                        List.concat_map maps ~f:(fun g ->
                            List.filter_map maps ~f:(fun h ->
                                if Stdlib.( = ) g h then None
                                else Some (join g h c d)))))))
        |> List.filter_map ~f:(SeqInstantiation.guard_array_witness ~body f)
        |> fun ts -> List.take ts max_instances
    | _ -> []
  in
  (* the shifts [lambda k. k + len p] for the proper prefixes [p] of a
     concatenation [body] reads [f] over, and the identity: the index map of
     the items a step appends to a history [p] *)
  let shifts =
    match sort with
    | T_array.SArray (T_int.SInt, T_int.SInt) ->
        let shift d =
          let k = Ident.mk_fresh_tvar () in
          let kv = Term.mk_var k T_int.SInt in
          T_array.mk_lambda (k, T_int.SInt) T_int.SInt
            (match d with None -> kv | Some d -> T_int.mk_add kv d)
        in
        (List.concat_map (List.filter own ~f:is_concat) ~f:(fun u ->
             List.map (concat_lengths u) ~f:(fun d -> shift (Some d)))
        @ if List.is_empty own then [] else [ shift None ])
        (* a total lambda is no witness in every model: guarded by the
           ranges [body] reads [f] in *)
        |> List.filter_map ~f:(SeqInstantiation.guard_array_witness ~body f)
    | _ -> []
  in
  (* a read of a concatenation in the facts is mostly the out-of-range branch
     of a split read, which pairs the concatenation with a map of one of its
     parts: there the joins come first *)
  (if List.exists own ~f:is_concat then joins @ paired else paired @ joins)
  @ shifts

(** the free variables [g] of sort [sort] (an index map's, [Int -> _]) that
    [fact_phi] reads as [select g _], entering binders, in [Ident] order, each
    once.  What they are for: a lemma whose map binder is read through
    another sequence than the facts read the witness map through (the lemma
    [selects(keys, .., f, ..)] over a container's keys, the facts' witness
    [f] of [produces_at(.., u, f)] read over the consumed sequence [u], the
    two related only by a quantified fact) is offered no map by the pairing
    of [map_candidates], although the instance a proof needs is at that
    witness, a term the question already holds.  Offering it is exact: an
    instance of a universal hypothesis at any term follows from it, and only
    proofs are read. *)
let read_map_candidates ~free ~fact_phi sort =
  Set.to_list
    (Formula.filtered_terms_of fact_phi ~f:(function
      | Term.FunApp (T_array.ASelect _, [ Term.Var (g, s, _); _ ], _) ->
          free g && Stdlib.( = ) s sort
      | _ -> false))
  |> List.filter_map ~f:(function
    | Term.FunApp (T_array.ASelect _, [ Term.Var (g, _, _); _ ], _) -> Some g
    | _ -> None)
  |> List.dedup_and_sort ~compare:Ident.tvar_compare
  |> List.map ~f:(fun g -> Term.mk_var g sort)

(** the lengths offered to an integer binder of a hypothesis whose index
    map binder an instance gives the free map [g]: the terms [seq.len v], [v]
    a free variable ([free]), that occur in a fact of [facts] reading [g]
    ([select g _], entering binders), first occurrences in the facts' order,
    at most [max_map_lengths].  What they are for: a lemma over a map and a
    count ([selects(keys, .., f, n, ..)], every [f k] for [k < n] a selected
    position) is needed at the length of the sequence a witness map is
    defined over ([produces_at(.., u, f)] with [f] read for [k < len s]),
    and the ground matching offers the count only the integers the piece's
    ground atoms hold, never that length when no ground atom pairs it with
    the lemma's other arguments; the facts that read [g] are where its domain
    is stated.  Contract: each candidate is an integer term all of whose
    variables are free in the piece; nothing is claimed of it, since an
    instance at any term follows from the hypothesis. *)
let map_length_candidates ~free ~facts g =
  let reads_g phi =
    not
      (Set.is_empty
         (Formula.filtered_terms_of phi ~f:(function
           | Term.FunApp (T_array.ASelect _, [ Term.Var (h, _, _); _ ], _) ->
               Ident.tvar_equal h g
           | _ -> false)))
  in
  List.filter facts ~f:reads_g
  |> List.concat_map ~f:(fun phi ->
      Set.to_list
        (Formula.filtered_terms_of phi ~f:(function
          | Term.FunApp (T_seq.SqLen _, [ Term.Var (v, _, _) ], _) -> free v
          | _ -> false)))
  |> SeqInstantiation.dedup_terms
  |> fun ts -> List.take ts max_map_lengths

(** the one-step extensions offered to the sequence binder [x] (element
    sort [se]) of [body]: [g ++ [e]] for every sequence [g] of sort [Seq se]
    free in [fact_phi] and every closed term [e] that [body] compares, by [=]
    or [!=], with a read [seq.nth x i] -- elements read at an index other than
    the literal [0] first, since a history grows at its end.  What it is for:
    a loop step whose invariant says [produces(entry, v, it)] with the
    witness chain [fs] and whose call of [next] gives the chain [[f, f']] of
    one more step has as its new witness [fs ++ [f']], a term no clause
    writes; the goal pins [f'] as the read at the chain's last index. *)
let extension_candidates ~free ~fact_phi x se body =
  let closed t = Set.for_all (Term.tvs_of t) ~f:free in
  let is_zero = function
    | Term.FunApp (T_int.Int z, [], _) -> Z.equal z Z.zero
    | _ -> false
  in
  let read_of = function
    | Term.FunApp (T_seq.SqNth _, [ Term.Var (y, _, _); i ], _)
      when Ident.tvar_equal x y ->
        Some i
    | _ -> None
  in
  let pos, neg = Formula.atoms_of ~nrec:true body in
  let elements =
    Set.to_list (Set.union pos neg)
    |> List.filter_map ~f:(function
      | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ a; b ], _) -> (
          match (read_of a, read_of b) with
          | Some i, None when closed b -> Some (i, b)
          | None, Some i when closed a -> Some (i, a)
          | _ -> None)
      | _ -> None)
  in
  let elements =
    let late, first = List.partition_tf elements ~f:(fun (i, _) -> not (is_zero i)) in
    SeqInstantiation.dedup_terms (List.map (late @ first) ~f:snd)
  in
  let seqs =
    Set.to_list (Formula.sort_env_of fact_phi)
    |> List.filter_map ~f:(fun (g, s) ->
        if free g && Stdlib.( = ) s (T_seq.SSeq se) then Some g else None)
    |> List.sort ~compare:Ident.tvar_compare
  in
  List.concat_map elements ~f:(fun e ->
      List.map seqs ~f:(fun g ->
          T_seq.mk_concat se (Term.mk_var g (T_seq.SSeq se)) (T_seq.mk_unit se e)))

(** [subs] ordered, stably, first by how many binders they give a term other
    than a variable (a step's witness extends the previous one, so it is
    built, not named), then by how many facts relate the terms they give two
    different binders: a fact counts once for each pair of binders [x], [y]
    such that it mentions a free variable of the term for [x] that is a
    sequence's or an array's and one of the term for [y]; the most related
    first.  A heuristic only: every substitution is an instance.  Why: the
    witness of a step joins the invariant's chain [fs] and its items [s],
    which the invariant's facts mention together, while the other sequences
    of the same sorts are other copies of the same existential. *)
let rank_by_cooccurrence ~facts subs =
  let fact_vars = List.map facts ~f:Formula.tvs_of in
  let collection_vars t =
    Set.to_list (Term.term_sort_env_of t)
    |> List.filter_map ~f:(fun (y, s) ->
        if Term.is_array_sort s || SeqInstantiation.is_seq_sort s then Some y
        else None)
    |> Set.Poly.of_list
  in
  let score sub =
    let vs = List.map (Map.Poly.data sub) ~f:collection_vars in
    let rec pairs = function
      | [] -> []
      | a :: rest -> List.map rest ~f:(fun b -> (a, b)) @ pairs rest
    in
    List.sum (module Int) (pairs vs) ~f:(fun (a, b) ->
        List.count fact_vars ~f:(fun fv ->
            (not (Set.is_empty (Set.inter a fv)))
            && not (Set.is_empty (Set.inter b fv))))
  in
  let built sub =
    List.count (Map.Poly.data sub) ~f:(function Term.Var _ -> false | _ -> true)
  in
  List.map subs ~f:(fun s -> ((built s, score s), s))
  |> List.stable_sort ~compare:(fun (a, _) (b, _) ->
      Tuple2.compare ~cmp1:Int.compare ~cmp2:Int.compare b a)
  |> List.map ~f:snd

(** the substitutions of all of [senv] tried for the hypothesis
    [forall senv. body], at most [max_instances] *)
(* Whether [prove_one] tries a hypothesis that is an index universal in shape
   (an integer binder reads a sequence, [int_nth_binders]) and has no complete
   instance at a partial instance ([partial_substitutions]) instead of leaving
   it untried.  Set by the coordinator; process-wide, as its siblings. *)
let partial_index_instances = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let partial_index_instances_enabled () =
  Option.value_map (configured_policy ()) ~default:!partial_index_instances
    ~f:(fun p -> p.partial_index_instances)

(* at most this many partial instances are asked per hypothesis *)
let max_partial_instances = 2

(* how many substitutions are searched when the caller asks for more than
   [max_partial_instances] and then keeps those [at] accepts *)
let max_partial_matches_wide = 64

(** the partial substitutions of the hypothesis [forall senv. body] against
    the ground terms of [facts], each with the binders it leaves out: the
    binders some pattern of [body] matches a ground term at
    ([SeqInstantiation.pattern_matches]) are searched as
    [SeqInstantiation.matched_substitutions] searches all of them, the others
    are left bound (possibly none: the expanded ground terms below can give a
    complete substitution the plain matching does not find).  Only when every
    integer binder that reads a sequence ([int_nth_binders]) is among the
    matched ones; [[]] otherwise.  Only substitutions that give every such
    integer binder a term [at] accepts (all, by default); at most [max]
    ([max_partial_instances] by default), in the search's order.
    Contract: each [(sub, rest)] has [dom sub] and [rest] partitioning
    [senv], and [forall rest. body[sub]] follows from the hypothesis, whatever
    terms [sub] gives (an instance of a universal at some of its binders);
    the caller may simplify it by any equivalence (it applies the one-point
    rule, which removes a binder a disjunct [x <> t] fixes).
    Why: a premise over a collection's items, [forall dl i l n s. dl_of dl /    0 <= i < len fs /\ deref fs[i] l /\ l.niche = Some n /\ size_in n dl s ->
    n.offset + s <= l.size], has a binder ([s], the niche's size) that only
    arithmetic and an existential's equalities read, so no ground term
    matches it and no complete substitution exists; the route then left the
    premise untried, and a Rust layout goal whose proof is that premise at the
    goal's field stayed undecided (z3 5.1 proves it in 0.1 s with the size
    left universal). *)
(** [t] with each subterm [u] of a datatype with one constructor [C] (of at
    least one field) that is not itself an application of [C], and that sits
    as an argument of a function application, replaced by [C (sel_1 u, ..,
    sel_n u)], the fields expanded the same way, at most [depth] levels down.
    Contract: equal to [t] in every model (surjective pairing: every value of
    such a datatype is [C] of its selectors), and with the same variables.
    What it is for: preprocessing splits a premise's binder of such a sort
    into one binder per field, so the premise's pattern reads [C (x_1, ..,
    x_n)] where the ground term the goal writes has a variable of that sort;
    the expanded term is matched field by field. *)
let rec cons_expanded ?(depth = 3) t =
  match t with
  | Term.FunApp (T_bool.Formula _, _, _) -> t
  | Term.FunApp (f, args, info) ->
      Term.mk_fsym_app ~info f
        (List.map args ~f:(fun a ->
             if single_cons_dt a then expand_one ~depth a
             else cons_expanded ~depth a))
  | _ -> t

(* whether [a] is of a datatype with one constructor of at least one field
   and is not an application of it *)
and single_cons_dt a =
  match Term.sort_of a with
  | T_dt.SDT dt when not (T_dt.is_cons a) -> (
      match Datatype.conses_of dt with
      | [ cons ] -> not (List.is_empty (Datatype.sels_of_cons cons))
      | _ -> false)
  | _ -> false

(* [a], of such a datatype, as its constructor applied to its selectors, each
   expanded the same way, [depth] levels down *)
and expand_one ~depth a =
  match Term.sort_of a with
  | T_dt.SDT dt when depth > 0 && single_cons_dt a -> (
      match Datatype.conses_of dt with
      | [ cons ] ->
          let name = Datatype.name_of_cons cons in
          T_dt.mk_cons dt name
            (List.mapi (Datatype.sels_of_cons cons) ~f:(fun i _ ->
                 expand_one ~depth:(depth - 1)
                   (T_dt.mk_sel_by_cons dt name i a)))
      | _ -> a)
  | _ -> a

let partial_substitutions ?(max = max_partial_instances) ?(at = fun _ -> true) ~facts senv body =
  let nth = int_nth_binders senv body in
  if List.is_empty nth then []
  else
    let ground = SeqInstantiation.ground_funapps (Formula.and_of facts) in
    (* beside the ground terms, each with (a) every variable [v] the facts
       define as a constructor application ([v = C(..)] or [not (v <> C(..))]
       as a conjunct) replaced by it, and (b) its single-constructor arguments
       expanded ([cons_expanded]): a premise that preprocessing rewrote by
       such an equation, or whose binder it split into fields, reads [C(..)]
       where the goal writes a variable.  More candidate terms change only
       which substitutions are found *)
    let defs =
      List.concat_map facts ~f:Formula.conjuncts_list_of
      |> List.filter_map ~f:(fun c ->
          match c with
          | Formula.UnaryOp
              ( Formula.Not,
                Formula.Atom
                  (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _),
                _ )
          | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
            -> (
            match (t1, t2) with
            | Term.Var (v, _, _), c when T_dt.is_cons c -> Some (v, c)
            | c, Term.Var (v, _, _) when T_dt.is_cons c -> Some (v, c)
            | _ -> None)
          | _ -> None)
      |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) ->
             Ident.tvar_compare a b)
    in
    let defined g =
      if List.is_empty defs then g else Term.subst (Map.Poly.of_alist_exn defs) g
    in
    let ground =
      ground
      @ List.filter_map ground ~f:(fun g ->
          let g' = cons_expanded (defined g) in
          if Stdlib.( = ) g' g then None else Some g')
    in
    let matches = SeqInstantiation.pattern_matches ~ground senv body in
    let covered =
      List.fold matches ~init:Set.Poly.empty ~f:(fun acc (_, ms) ->
          List.fold ms ~init:acc ~f:(fun acc m ->
              Set.union acc (Set.Poly.of_list (Map.Poly.keys m))))
    in
    let matched, rest =
      List.partition_tf senv ~f:(fun (x, _) -> Set.mem covered x)
    in
    if
      List.is_empty matched
      || not (List.for_all nth ~f:(fun (x, _) -> Set.mem covered x))
    then []
    else
      SeqInstantiation.matched_substitutions_of_matches ~open_scalars:false
        ~max:(if max > max_partial_instances then max_partial_matches_wide else max)
        ~matches matched body
      |> List.filter ~f:(fun sub ->
          List.for_all nth ~f:(fun (x, _) ->
              match Map.Poly.find sub x with Some t -> at t | None -> false))
      |> (fun subs -> List.take subs max)
      |> List.map ~f:(fun sub -> (sub, rest))

(** whether the negated piece [nnf (not phi)] has a universal conjunct [forall
    xs. b] an integer binder of which reads a sequence [s] ([int_nth_binders])
    and an existential conjunct -- the negated goal, whose binders the route
    skolemizes -- that reads the same [s] at one of its binders (or at a binder
    nested in it), or a quantifier-free conjunct reading [s] at a variable (a
    goal already skolemized): a goal
    about one item of a collection that a premise describes item by item, the
    shape on which the route, with [partial_index_instances], finds the
    premise's instance at the goal's item.  A test of shape only: it asks
    nothing, and its answer changes only the order in which the route and the
    forms are asked.  Why the existential's read: the test that only asked
    whether some premise had a partial instance held for 70 of a Rust layout
    input's pieces, and the route, asked first on all of them, spent 194 s of
    the run's 300. *)
let partial_index_shape phi =
  let conjuncts = Formula.conjuncts_list_of (Formula.nnf_of (Formula.negate phi)) in
  let indexed =
    List.concat_map conjuncts ~f:(function
      | Formula.Bind (Formula.Forall, senv, body, _) ->
          List.map (int_nth_binders senv body) ~f:snd
      | _ -> [])
  in
  (not (List.is_empty indexed))
  &&
  (* a variable of the existential that is not free in [phi] is one of its
     own binders or of a binder nested in it *)
  let reads_indexed ~ok body =
    not
      (Set.is_empty
         (Formula.filtered_terms_of body ~f:(function
           | Term.FunApp (T_seq.SqNth _, [ s; Term.Var (y, _, _) ], _) ->
               ok y && List.mem indexed s ~equal:Stdlib.( = )
           | _ -> false)))
  in
  let free = Formula.tvs_of phi in
  List.exists conjuncts ~f:(function
    | Formula.Bind (Formula.Exists, _, body, _) ->
        reads_indexed ~ok:(fun y -> not (Set.mem free y)) body
    | Formula.Bind (Formula.Forall, _, _, _) -> false
    | c ->
        (* a goal already skolemized: a quantifier-free conjunct that reads
           the collection at a constant *)
        reads_indexed ~ok:(fun _ -> true) c)

(* Whether [prove_one] reads every read of an extraction in the negated piece
   through it ([read_through_extract]) before it tells facts from hypotheses.
   Set by the coordinator; process-wide, as its siblings. *)
let extract_reads = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let extract_reads_enabled () =
  Option.value_map (configured_policy ()) ~default:!extract_reads ~f:(fun p ->
      p.extract_reads)

(** [phi] with every read [nth (extract s o n) j] replaced by
    [if 0 <= j < len (extract s o n) then nth s (o + j) else nth (extract s o
    n) j], once, under binders too.
    Contract: equal to [phi] in every model, and the same free variables.  In
    the first branch the extraction is nonempty and [j] is inside it, so by
    the SMT-LIB definition of [seq.extract] both [0 <= o] and [o + j < len s]
    hold and its [j]-th element is [s]'s [(o + j)]-th; outside, the kept
    read is the same term.  The unguarded [nth s (o + j)] is not an identity:
    an out-of-range read is underspecified per sequence, so reads of two
    different sequences may differ there.  The traversal is bottom-up and
    does not revisit what it returns, so one application terminates.
    Why: the zero-unknown question of a Rust layout goal reads a prefix
    [order[..end]] of a collection whose items the premises describe by their
    index in [order]; z3 5.1 left three such questions undecided at 30 s and
    proved each in 0.1 s with the one equation this rewrite states. *)
let read_through_extract phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp
        ( T_seq.SqNth se,
          [ (Term.FunApp (T_seq.SqExtract _, [ s; o; _ ], _) as e); j ],
          _ ) as t ->
        T_bool.mk_if_then_else
          (T_bool.of_formula
          @@ Formula.and_of
               [ Formula.leq (T_int.zero ()) j; Formula.lt j (T_seq.mk_len se e) ])
          (T_seq.mk_nth se s (T_int.mk_add o j))
          t
    | t -> t)

let instances ~free ~facts senv body =
  let fact_phi = Formula.and_of facts in
  let ground = SeqInstantiation.ground_funapps fact_phi in
  let fact_reads = nth_select_reads fact_phi in
  let read_maps =
    let memo = ref [] in
    fun sort ->
      match List.Assoc.find !memo sort ~equal:Stdlib.( = ) with
      | Some ts -> ts
      | None ->
          let ts = read_map_candidates ~free ~fact_phi sort in
          memo := (sort, ts) :: !memo;
          ts
  in
  let maps, others =
    List.partition_tf senv ~f:(fun (_, s) -> is_index_map_sort s)
  in
  let firsts =
    if List.is_empty others then [ Map.Poly.empty ]
    else
      let positions =
        if not (index_universals_enabled ()) then []
        else index_positions others body
      in
      let extra =
        positions
        @
        if not (extended_enabled ()) then []
        else
          List.concat_map others ~f:(fun (x, s) ->
              match SeqInstantiation.elem_of_seq s with
              | Some se ->
                  List.map (extension_candidates ~free ~fact_phi x se body)
                    ~f:(fun t -> (x, t))
              | None -> [])
      in
      let index_hyp =
        index_universals_enabled () && List.is_empty maps
        && not (binds_collection senv)
      in
      (* with no extension to offer, the instances and their order are the
         plain route's *)
      if index_hyp && not (List.is_empty positions) then (
        (* the firing census's event: positions offered *)
        Common.PhaseTime.event_here "lemma-index-position";
        (* an index universal with positions is tried at them only: a
           matched scalar there was a guess whose range guard the facts
           neither refute nor contradict, and such questions came back
           undecided and spent the piece's question budget before the
           positions were reached *)
        SeqInstantiation.matched_substitutions ~extra:positions
          ~max:(4 * max_instances) ~open_scalars:false ~ground others body
        |> List.filter ~f:(fun sub ->
            List.exists positions ~f:(fun (x, t) ->
                match Map.Poly.find sub x with
                | Some t' -> Stdlib.( = ) t t'
                | None -> false)))
      else if index_hyp then
        (* without positions: the built terms first (an index the facts
           state, such as [off + len p] of a positional fact gained
           before), at most [max_index_instances] *)
        SeqInstantiation.matched_substitutions ~open_scalars:false ~ground
          others body
        |> rank_by_cooccurrence ~facts
        |> fun subs -> List.take subs max_index_instances
      else if not (List.is_empty extra) then
        SeqInstantiation.matched_substitutions ~extra ~max:(4 * max_instances)
          ~open_scalars:false ~ground others body
        |> rank_by_cooccurrence ~facts
      else
      SeqInstantiation.matched_substitutions ~open_scalars:false ~ground others
        body
  in
  List.concat_map firsts ~f:(fun sub ->
      let body1 = Formula.subst sub body in
      let rec go acc = function
        | [] -> [ acc ]
        | (f, sort) :: rest ->
            let paired =
              List.take (map_candidates ~free ~fact_reads f sort body1) 4
            in
            (* the read maps after the paired ones, those not offered already:
               bounded by the free maps the facts read, one each *)
            let read =
              if not (offer_read_maps_enabled ()) then []
              else
                List.filter (read_maps sort) ~f:(fun t ->
                    not (List.mem paired t ~equal:Stdlib.( = )))
            in
            if not (List.is_empty read) then (
              ignore (Atomic.fetch_and_add read_map_offers (List.length read) : int);
              List.iter read ~f:(fun _ ->
                  Common.PhaseTime.event_here "lemma-read-map-offer"));
            List.concat_map (paired @ read) ~f:(fun t ->
                go (Map.Poly.set acc ~key:f ~data:t) rest)
      in
      go sub maps)
  |> fun subs ->
  let main = List.take subs max_instances in
  (* with [offer_map_lengths], before those: each substitution with one
     integer binder moved to a length of the domain the facts state for one
     of its maps' terms, those not offered already, at most [max_instances].
     First, because the plain route's question budget is shared by every
     hypothesis of the piece: offered after the matched instances, the one a
     Rust-derived collect's postcondition needs was reached only after the
     budget had run out *)
  let ints = List.filter others ~f:(fun (_, s) -> Stdlib.( = ) s T_int.SInt) in
  if
    (not (offer_map_lengths_enabled ()))
    || List.is_empty ints || List.is_empty maps
  then
    main
  else
    let lengths_of =
      let memo = ref [] in
      fun g ->
        match List.Assoc.find !memo g ~equal:Ident.tvar_equal with
        | Some ts -> ts
        | None ->
            let ts = map_length_candidates ~free ~facts g in
            memo := (g, ts) :: !memo;
            ts
    in
    let equal_sub = Map.Poly.equal Stdlib.( = ) in
    (* how many of [sub]'s values are a sequence the facts read one of its
       maps' terms over *)
    let paired_score sub =
      let gs =
        List.filter_map maps ~f:(fun (f, _) ->
            match Map.Poly.find sub f with
            | Some (Term.Var (g, _, _)) -> Some g
            | _ -> None)
      in
      Map.Poly.count sub ~f:(fun t ->
          List.exists fact_reads ~f:(fun (s', g) ->
              Stdlib.( = ) s' t && List.mem gs g ~equal:Ident.tvar_equal))
    in
    let variants =
      List.concat_map subs ~f:(fun sub ->
          let lens =
            SeqInstantiation.dedup_terms
            @@ List.concat_map maps ~f:(fun (f, _) ->
                match Map.Poly.find sub f with
                | Some (Term.Var (g, _, _)) -> lengths_of g
                | _ -> [])
          in
          List.concat_map ints ~f:(fun (n, _) ->
              List.filter_map lens ~f:(fun t ->
                  match Map.Poly.find sub n with
                  | Some t' when Stdlib.( = ) t t' -> None
                  | _ -> Some (Map.Poly.set sub ~key:n ~data:t))))
      |> List.fold ~init:[] ~f:(fun acc s ->
          if List.exists acc ~f:(equal_sub s) || List.exists subs ~f:(equal_sub s)
          then acc
          else s :: acc)
      |> List.rev
      (* those whose sequence binders hold the sequences the facts read
         their maps' terms over ([nth s (select g _)]) first, stably: the
         lemma is about the map's own sequence, and the other sequences of
         its sort only share the instance's length by accident *)
      |> List.stable_sort ~compare:(fun a b ->
          Int.compare (paired_score b) (paired_score a))
      |> fun vs -> List.take vs max_instances
    in
    if not (List.is_empty variants) then (
      ignore (Atomic.fetch_and_add map_length_offers (List.length variants) : int);
      List.iter variants ~f:(fun _ ->
          Common.PhaseTime.event_here "lemma-map-length-offer"));
    variants @ main

(** [conjuncts] with every selector application [sel x] that a conjunct
    [sel x = c(..)] equates to a constructor application replaced, in every
    other conjunct, by [c(..)], and simplified (so [proj_0 (sel x)] becomes the
    field itself). Exact: each rewritten conjunct is equivalent to its original
    wherever the defining conjunct holds, and that conjunct is kept. A binder
    that binds a variable of [sel x] or of [c(..)] is not entered. What it is
    for: a goal written over [proj_0 (final m)] meets the facts over the field
    [x3] that [final m = (x3, x11)] names, and the matching of the instances is
    syntactic. *)
let subst_projection_definitions conjuncts =
  let is_sel_of_var = function
    | Term.FunApp ((T_dt.DTSel _ | T_tuple.TupleSel _), [ Term.Var _ ], _) ->
        true
    | _ -> false
  in
  let is_cons_app = function
    | Term.FunApp ((T_dt.DTCons _ | T_tuple.TupleCons _), _, _) -> true
    | _ -> false
  in
  let defs =
    List.filter_map conjuncts ~f:(function
      | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) as
        c ->
          (* [sel x = c(..)] with [x] not in [c(..)], either way round *)
          let def s t =
            is_sel_of_var s && is_cons_app t
            && Set.is_empty (Set.inter (Term.tvs_of s) (Term.tvs_of t))
          in
          if def t1 t2 then Some (c, t1, t2)
          else if def t2 t1 then Some (c, t2, t1)
          else None
      | _ -> None)
  in
  let replace (s, t) =
    let blocked = Set.union (Term.tvs_of s) (Term.tvs_of t) in
    let rec rt u =
      if Stdlib.( = ) u s then t
      else
        match u with
        | Term.Var _ | Term.LetTerm _ -> u
        | Term.FunApp (T_bool.Formula f, [], info) ->
            Term.mk_fsym_app ~info (T_bool.Formula (rf f)) []
        | Term.FunApp (T_array.ALambda ((y, _), _), _, _) when Set.mem blocked y
          ->
            u
        | Term.FunApp (fsym, args, info) ->
            Term.mk_fsym_app ~info fsym (List.map args ~f:rt)
    and rf f =
      match f with
      | Formula.Atom (Atom.App (pred, args, ainfo), info)
        when not (Predicate.is_fix pred) ->
          Formula.mk_atom ~info
            (Atom.mk_app ~info:ainfo pred (List.map args ~f:rt))
      | Formula.Atom _ -> f
      | Formula.UnaryOp (op, f1, info) -> Formula.mk_unop ~info op (rf f1)
      | Formula.BinaryOp (op, f1, f2, info) ->
          Formula.mk_binop ~info op (rf f1) (rf f2)
      | Formula.Bind (binder, bound, body, info) ->
          if List.exists bound ~f:(fun (y, _) -> Set.mem blocked y) then f
          else Formula.mk_bind ~info binder bound (rf body)
      | Formula.LetRec _ | Formula.LetFormula _ -> f
    in
    rf
  in
  if List.is_empty defs then conjuncts
  else
    List.map conjuncts ~f:(fun c ->
        let c' =
          List.fold defs ~init:c ~f:(fun c (d, s, t) ->
              if phys_equal c d then c else replace (s, t) c)
        in
        if phys_equal c' c then c else Evaluator.simplify c')

(** the pieces of [phi] read as a disjunction [d_1 \/ ... \/ d_n]: the
    first disjunct [d_i = c_1 /\ ... /\ c_k] with [1 < k <= max] one of
    whose conjuncts is an existential binding an array or a sequence (a goal
    that asks for a witness) is split, one piece
    [d_1 \/ .. \/ c_j \/ .. \/ d_n] per conjunct, so that [phi] is valid
    exactly when every piece is (distribution of [\/] over [/\] along one
    disjunct, exact in every model); [[phi]] itself when there is no such
    disjunct.  Only that disjunct is split: a negated premise is often a small
    conjunction too, and splitting it only multiplies the pieces.  What it is
    for: a clause whose conclusion is a conjunction (a loop invariant whose
    conjuncts are a [produces] existential and the adapter's own invariant)
    gives a negation in which the goal's existential is one disjunct of a
    fact, never a hypothesis of its own; split, each conclusion conjunct is
    the negated goal of one piece. *)
(* an existential binding an array or a sequence: a goal asking for a
   witness *)
let is_witness_goal = function
  | Formula.Bind (Formula.Exists, senv, _, _) -> binds_collection senv
  | _ -> false

let goal_pieces ?(max = 16) phi =
  let ds = Formula.disjuncts_list_of phi in
  let split =
    List.find_mapi ds ~f:(fun i d ->
        let c = Formula.conjuncts_list_of d in
        if List.length c > 1 && List.length c <= max
           && List.exists c ~f:is_witness_goal
        then Some (i, c)
        else None)
  in
  match split with
  | Some (i, c) ->
      List.map c ~f:(fun x ->
          Formula.or_of (List.mapi ds ~f:(fun j d -> if j = i then x else d)))
  | None -> [ phi ]

(** the cases of a disjunct [e] of an instance, read as a conjunction to be
    refuted: [e]'s existential integer binders are replaced by fresh free
    variables (exact for refutation, as [skolemize_existential_facts] says),
    and the conjunct of the result with the most disjuncts, [B_1 \/ ... \/
    B_m], is distributed: one case [rest /\ B_i] per disjunct, so that [e]
    with the facts is unsatisfiable exactly when every case is.  [[e]] when
    there is nothing to distribute.  What it is for: the negation of a
    universal goal conjunct (a chain property over every index of a history
    extended by one step) is [exists k. range(k) /\ (B_1 \/ ... \/ B_m)],
    each [B_i] one property violated at [k]; Z3 left that question
    undecided beside the facts' quantified chain properties, and decides the
    cases one at a time. *)
let case_questions e =
  let fresh = ref [] in
  let e =
    match e with
    | Formula.Bind (Formula.Exists, senv, body, _)
      when List.for_all senv ~f:(fun (_, s) -> Stdlib.( = ) s T_int.SInt) ->
        let sub =
          Map.Poly.of_alist_exn
          @@ List.map senv ~f:(fun (x, s) ->
              let y = Ident.mk_fresh_tvar () in
              fresh := y :: !fresh;
              (x, Term.mk_var y s))
        in
        Formula.subst sub body
    | _ -> e
  in
  let fresh = List.rev !fresh in
  let cs = Formula.conjuncts_list_of e in
  let widest =
    List.foldi cs ~init:None ~f:(fun i best c ->
        let n = List.length (Formula.disjuncts_list_of c) in
        match best with
        | Some (_, m) when m >= n -> best
        | _ -> if n > 1 then Some (i, n) else best)
  in
  ( fresh,
    match widest with
    | None -> [ e ]
    | Some (i, _) ->
        let rest = List.filteri cs ~f:(fun j _ -> j <> i) in
        List.map
          (Formula.disjuncts_list_of (List.nth_exn cs i))
          ~f:(fun b -> Formula.and_of (rest @ [ b ])) )

(** [conjuncts] with every top-level existential [exists xs. body] replaced
    by the conjuncts of [body] over fresh free variables, other conjuncts
    kept.  Exact for the question asked of them: a conjunction with
    [exists xs. body] is unsatisfiable exactly when the same conjunction with
    [body] over constants occurring nowhere else is, and the route only ever
    reads unsatisfiability (a proof of validity of the negation) of
    conjunctions of these facts with instances.  What it is for: a call's
    postcondition [produces(a, [v], b)] whose item [v] is existential in the
    negation names the history [x ++ [v]] the goal's witness is built from;
    matching needs that history as a ground term. *)
let skolemize_existential_facts conjuncts =
  let rec go acc = function
    | [] -> List.rev acc
    | Formula.Bind (Formula.Exists, senv, body, _) :: rest ->
        let sub =
          Map.Poly.of_alist_exn
          @@ List.map senv ~f:(fun (x, s) ->
              (x, Term.mk_var (Ident.mk_fresh_tvar ()) s))
        in
        go acc (Formula.conjuncts_list_of (Formula.subst sub body) @ rest)
    | c :: rest -> go (c :: acc) rest
  in
  go [] conjuncts

(** the selections of [facts] a question about [e] is asked with, smallest
    first, each a sub-list of [facts] (so a refutation with any of them is a
    refutation with all): every quantifier-free fact, plus (00) the
    quantified facts that share a variable of [opened] (the facts' opened
    existentials the instance uses: a call's postcondition about the one
    item it produced), then (0) the
    quantified facts that share a variable of [focus] (the instance's own
    sequences and arrays and the facts' opened existentials it uses), then
    (1) the quantified facts that share a free variable of an array or sequence sort
    with [e], then (2) those that share any free variable with [e] other
    than the variables more than half of the quantified facts mention, then
    (3) all of [facts]; a selection equal to a later one is left out.
    What it is for: on a loop step's goal, Z3 left a small question
    undecided beside about twenty quantified facts (other copies of the same
    invariant, the chain properties of other histories) and decided it at
    once beside the two or three that mention its terms. *)
let fact_tiers ?(opened = Set.Poly.empty) ?(focus = Set.Poly.empty) facts e =
  let qf, q = List.partition_tf facts ~f:Formula.is_quantifier_free in
  let collection_vars phi =
    Set.to_list (Formula.sort_env_of phi)
    |> List.filter_map ~f:(fun (y, s) ->
        if Term.is_array_sort s || SeqInstantiation.is_seq_sort s then Some y
        else None)
    |> Set.Poly.of_list
  in
  let e_vars = Formula.tvs_of e and e_coll = collection_vars e in
  let q_vars = List.map q ~f:Formula.tvs_of in
  let n_q = List.length q in
  let common =
    List.fold q_vars ~init:Map.Poly.empty ~f:(fun m vs ->
        Set.fold vs ~init:m ~f:(fun m v ->
            Map.Poly.update m v ~f:(function None -> 1 | Some k -> k + 1)))
    |> Map.Poly.filter ~f:(fun k -> 2 * k > n_q)
    |> Map.Poly.key_set
  in
  let shares vs f = List.zip_exn q q_vars |> List.filter_map ~f:(fun (phi, fv) ->
      if f fv vs then Some phi else None)
  in
  let t1 =
    qf @ shares e_coll (fun fv vs -> not (Set.is_empty (Set.inter fv vs)))
  in
  let t2 =
    qf
    @ shares (Set.diff e_vars common) (fun fv vs ->
        not (Set.is_empty (Set.inter fv vs)))
  in
  let t0 =
    if Set.is_empty focus then t1
    else qf @ shares focus (fun fv vs -> not (Set.is_empty (Set.inter fv vs)))
  in
  let t00 =
    if Set.is_empty opened then t0
    else
      qf @ shares opened (fun fv vs -> not (Set.is_empty (Set.inter fv vs)))
  in
  let tiers = [ t00; t0; t1; t2; facts ] in
  let same t t' = List.equal phys_equal t t' in
  List.filteri tiers ~f:(fun i t ->
      not (List.exists (List.drop tiers (i + 1)) ~f:(same t)))

(** the index cases of [e] for each of at most [max_index_candidates]
    candidates [(t, g)]: [g] a proper prefix of a concatenation that [e]
    reads at the index [t] ([seq.nth (g ++ _) t]) or extracts from [0] for
    the length [t], [t] mentioning a variable of [fresh]; reads at a larger
    constant offset ([k + c]) first, as the read past the end of [g] is the
    one whose boundary separates an invariant's positions from a step's.
    Per candidate the three formulas [e] with [t < len g], with [t = len g]
    and with [t > len g] conjoined, each simplified with the reads' guards
    the case decides ([SeqInstantiation.case_form] on the negation).  [e]
    with the facts is unsatisfiable exactly when each of a candidate's three
    is, as the cases cover every model. *)
let max_index_candidates = 2

let index_cases ~fresh e =
  let mentions_fresh t =
    Set.exists (Term.tvs_of t) ~f:(fun v ->
        List.mem fresh v ~equal:Ident.tvar_equal)
  in
  let offset = function
    | Term.FunApp
        ( T_int.Add,
          ([ _; Term.FunApp (T_int.Int c, [], _) ]
          | [ Term.FunApp (T_int.Int c, [], _); _ ]),
          _ ) ->
        c
    | _ -> Z.zero
  in
  let prefix u =
    match u with
    | Term.FunApp (T_seq.SqConcat se, _, _) -> (
        match List.rev (SeqInstantiation.flatten_concat u) with
        | _ :: (_ :: _ as rev_prefix) ->
            Some (SeqInstantiation.concat_of se (List.rev rev_prefix))
        | _ -> None)
    | _ -> None
  in
  let candidates =
    Set.to_list
      (Formula.filtered_terms_of e ~f:(function
        | Term.FunApp
            (T_seq.SqNth _, [ Term.FunApp (T_seq.SqConcat _, _, _); t ], _) ->
            mentions_fresh t
        | Term.FunApp
            ( T_seq.SqExtract _,
              [ Term.FunApp (T_seq.SqConcat _, _, _); Term.FunApp (T_int.Int z, [], _); t ],
              _ ) ->
            Z.equal z Z.zero && mentions_fresh t
        | _ -> false))
    |> List.filter_map ~f:(function
      | Term.FunApp (T_seq.SqNth _, [ u; t ], _)
      | Term.FunApp (T_seq.SqExtract _, [ u; _; t ], _) ->
          Option.map (prefix u) ~f:(fun g -> (offset t, (t, g)))
      | _ -> None)
    |> List.stable_sort ~compare:(fun (c1, _) (c2, _) -> Z.compare c2 c1)
    |> List.map ~f:snd
    |> List.fold ~init:[] ~f:(fun acc p ->
        if List.mem acc p ~equal:Stdlib.( = ) then acc else acc @ [ p ])
  in
  let neg = lazy (Formula.nnf_of (Formula.negate e)) in
  List.take candidates max_index_candidates
  |> List.map ~f:(fun (t, g) ->
      let lg =
        match Term.sort_of g with
        | T_seq.SSeq se -> T_seq.mk_len se g
        | _ -> assert false
      in
      List.map
        [ Formula.geq t lg; Formula.neq t lg; Formula.leq t lg ]
        ~f:(fun lit ->
          match lit with
          | Formula.Atom (a, _) ->
              Formula.nnf_of
                (Formula.negate (SeqInstantiation.case_form (Lazy.force neg) a))
          | _ -> assert false))

(** [true] only when [phi] is valid, as [prove] (below) states; [goal] is
    the conclusion conjunct [goal_pieces] chose for this piece, or, when it
    split nothing, the piece's last top-level witness-goal disjunct; its
    negation is tried first among the hypotheses.  [goal] changes only that
    order. *)
let prove_one ~trace ~skolemize ~goal ~usable ~valid ~outcome ~law_outcome
    ~memo phi =
  let n = Formula.nnf_of (Formula.negate phi) in
  let conjuncts =
    subst_projection_definitions
    @@ (if skolemize then skolemize_existential_facts else Fn.id)
    @@ (if extract_reads_enabled () then
          List.map ~f:(fun c ->
              let c' = read_through_extract c in
              if not (Stdlib.( = ) c' c) then
                Common.PhaseTime.event_here "lemma-extract-read";
              c')
        else Fn.id)
    @@ Formula.conjuncts_list_of n
  in
  (* the negated goal first: it is [goal]'s own conjunct of the negation, and
     [subst_projection_definitions] may have rewritten it, so it is found by
     its binders *)
  let conjuncts =
    match goal with
    | None -> conjuncts
    | Some g -> (
        match Formula.nnf_of (Formula.negate g) with
        | Formula.Bind (Formula.Forall, gsenv, _, _) ->
            let is_goal = function
              | Formula.Bind (Formula.Forall, senv, _, _) ->
                  Stdlib.( = ) senv gsenv
              | _ -> false
            in
            let gs, rest = List.partition_tf conjuncts ~f:is_goal in
            trace
              (lazy
                (sprintf "lemma application: %d goal hypotheses first"
                   (List.length gs)));
            gs @ rest
        | _ ->
            trace (lazy "lemma application: a goal that is not a witness goal");
            conjuncts)
  in
  trace
    (lazy
      (sprintf "lemma application: %d conjuncts, %d hypotheses"
         (List.length conjuncts)
         (List.count conjuncts ~f:(function
           | Formula.Bind (Formula.Forall, senv, _, _) -> binds_collection senv
           | _ -> false))));
  let is_hyp = function
    | Formula.Bind (Formula.Forall, senv, _, _) -> binds_collection senv
    | _ -> false
  in
  (* the variables the opened existential facts introduced *)
  let skolems =
    Set.diff
      (Set.Poly.union_list (List.map conjuncts ~f:Formula.tvs_of))
      (Formula.tvs_of n)
  in
  let hyps, facts = List.partition_tf conjuncts ~f:is_hyp in
  (* [index_universals]: such universals are hypotheses too, and stay facts *)
  let hyps =
    if index_universals_enabled () then
      (* those with positions first: their few instances state the facts
         (an item's index) that the instances of the others match; those
         without after every other hypothesis *)
      let iu = List.filter facts ~f:is_index_universal in
      let with_pos, without =
        List.partition_tf iu ~f:(function
          | Formula.Bind (_, senv, body, _) ->
              not (List.is_empty (index_positions senv body))
          | _ -> false)
      in
      with_pos @ hyps @ without
    else hyps
  in
  let free_vars = Formula.tvs_of n in
  let free x = Set.mem free_vars x in
  let asked = ref 0 in
  (* [facts /\ e] unsatisfiable, asked as the validity of its negation *)
  let ask ?(o = outcome) ?(law = false) facts e =
    if skip_redundant_enabled () && Formula.is_false e then (
      (* [facts /\ false] is unsatisfiable whatever the facts *)
      Atomic.incr questions_reused;
      Common.PhaseTime.event_here "lemma-question-reused";
      `Valid)
    else if !asked >= question_cap () then `Unknown
    else
      let fs = List.filter facts ~f:usable in
      let q = Formula.negate (Formula.and_of (e :: fs)) in
      let key =
        if skip_redundant_enabled () then Some (question_key ~law q) else None
      in
      match
        Option.bind key ~f:(fun k ->
            List.Assoc.find !memo k ~equal:same_key)
      with
      | Some r ->
          Atomic.incr questions_reused;
          Common.PhaseTime.event_here "lemma-question-reused";
          if trace_disjuncts_enabled () then
            trace
              (lazy
                (sprintf
                   "lemma application: question of size %d answered as before, \
                    %s"
                   (Formula.ast_size e)
                   (match r with
                    | `Valid -> "refuted"
                    | `Invalid -> "satisfiable"
                    | `Unknown -> "open")));
          r
      | None -> (
      incr asked;
      Atomic.incr questions_asked;
      Common.PhaseTime.event_here "lemma-question";
      let r =
        match o with
        | Some o -> o q
        | None -> if valid q then `Valid else `Unknown
      in
      Option.iter key ~f:(fun k -> memo := (k, r) :: !memo);
      if trace_disjuncts_enabled () then
        trace
          (lazy
            (sprintf
               "lemma application: question %d: %d of %d facts usable (%d \
                quantified), size %d,%s %s"
               !asked (List.length fs) (List.length facts)
               (List.count fs ~f:(Fn.non Formula.is_quantifier_free))
               (Formula.ast_size e)
               (* refused unasked by [z3_outcome] for its shape *)
               (if Z3Smt.Z3interface.may_not_return q then " refused," else "")
               (match r with
                | `Valid -> "refuted"
                | `Invalid -> "satisfiable"
                | `Unknown -> "open")));
      r)
  in
  let refuted ?o ?law facts e =
    match ask ?o ?law facts e with `Valid -> true | _ -> false
  in
  (* [`Proved], [`Fact e] (the one disjunct left), or [`Nothing] *)
  (* with the extended route, a disjunct the facts do not refute whole is
     asked again by cases ([case_questions]): refuted when every case is *)
  (* [c] refuted with the selections of [fact_tiers], smallest first *)
  let refuted_tiered ~focus ~skip_all facts c =
    let tiers =
      fact_tiers ~opened:(Set.inter focus skolems) ~focus facts c
    in
    let tiers =
      if skip_all then
        List.filter tiers ~f:(fun t -> not (List.equal phys_equal t facts))
      else tiers
    in
    List.exists tiers ~f:(fun t -> refuted t c)
  in
  let refuted_by_cases ~focus facts e =
    extended_enabled ()
    &&
    let fresh, cases = case_questions e in
    trace
      (lazy
        (sprintf "lemma application: disjunct asked by %d cases"
           (List.length cases)));
    List.for_all cases ~f:(fun c ->
        (* [e] itself was asked with every fact already *)
        let whole = phys_equal c e in
        refuted_tiered ~focus ~skip_all:whole facts c
        ||
        List.exists (index_cases ~fresh c) ~f:(fun ics ->
            trace (lazy "lemma application: case asked by index cases");
            List.for_all ics ~f:(refuted_tiered ~focus ~skip_all:false facts)))
  in
  (* the hypotheses binding exactly one sequence, every other binder of a
     sort that is neither an array nor a sequence: their instance at that
     sequence alone binds no collection, so it is a fact *)
  let laws =
    List.filter_map hyps ~f:(function
      | Formula.Bind (Formula.Forall, senv, body, _) -> (
          let coll, rest =
            List.partition_tf senv ~f:(fun (_, s) ->
                Term.is_array_sort s || SeqInstantiation.is_seq_sort s)
          in
          match coll with
          | [ (x, s) ] when SeqInstantiation.is_seq_sort s -> Some (x, s, rest, body)
          | _ -> None)
      | _ -> None)
  in
  (* [e] refuted beside one partial instance of a law, at a free sequence
     [e] reads ([seq.nth v _]) of the law's binder sort; at most
     [max_law_retries] questions.  Exact: [N] implies the law, so the
     partial instance [forall rest. body[x := v]] too, and a refutation of
     [e] beside it and the facts is one beside [N].  What it is for: a lemma
     instance whose premise needs the definition of a closure's meaning at
     the positions of a sequence the disjunct reads (a filter predicate's
     law [forall s j. j < len s -> pred(s[j]) = (key = class(s[j]))]); the
     law as a hypothesis is only ever instantiated at ground matches, and
     the read is under the disjunct's own existential, so no ground term
     names it, while the solver instantiates the integer quantifier of the
     partial instance itself.  Each question carries one partial instance
     only: on a Rust-derived filter's count lemma, z3 refuted the disjunct
     beside either of two such instances in about a second and left it
     undecided at 20 s beside both. *)
  let refuted_with_laws facts e =
    retry_with_laws_enabled ()
    && (not (List.is_empty laws))
    &&
    (* only reads at an index that mentions a variable [e] binds itself: a
       read at a closed index is one the ground matching of the law as a
       hypothesis can already reach *)
    let e_free = Formula.tvs_of e in
    let seqs =
      Set.to_list
        (Formula.filtered_terms_of e ~f:(function
          | Term.FunApp (T_seq.SqNth _, [ Term.Var _; i ], _) ->
              Set.exists (Term.tvs_of i) ~f:(fun y -> not (Set.mem e_free y))
          | _ -> false))
      |> List.filter_map ~f:(function
        | Term.FunApp (T_seq.SqNth _, [ (Term.Var (_, s, _) as v); _ ], _) ->
            Some (v, s)
        | _ -> None)
      |> List.dedup_and_sort ~compare:Stdlib.compare
    in
    let partials =
      List.concat_map laws ~f:(fun (x, s, rest, body) ->
          List.filter_map seqs ~f:(fun (v, s') ->
              if Stdlib.( = ) s s' then
                Some
                  (Formula.mk_forall_if_bounded rest
                     (Formula.subst (Map.Poly.singleton x v) body))
              else None))
      |> fun ps -> List.take ps max_law_retries
    in
    List.exists partials ~f:(fun p ->
        Atomic.incr law_retries;
        Common.PhaseTime.event_here "lemma-law-retry";
        (* under the law question's own budget when the caller gave one *)
        let r =
          refuted ~law:true
            ~o:(match law_outcome with Some _ -> law_outcome | None -> outcome)
            (p :: facts) e
        in
        trace
          (lazy
            (sprintf "lemma application: disjunct asked beside a law instance, %s"
               (if r then "refuted" else "not refuted")));
        r)
  in
  let apply ?(focus = Set.Poly.empty) facts inst =
    let rec go left = function
      | [] -> (
          match left with [] -> `Proved | [ e ] -> `Fact e | _ -> `Nothing)
      | e :: rest ->
          (* the cases are asked only when the whole question was left
             undecided: a countermodel of [facts /\ e] is one of some case
             and some selection of the facts too *)
          let r =
            match ask facts e with
            | `Valid -> true
            | `Invalid -> false
            | `Unknown ->
                refuted_by_cases ~focus facts e || refuted_with_laws facts e
          in
          trace
            (lazy
              (sprintf "lemma application: disjunct of size %d %s%s"
                 (Formula.ast_size e)
                 (if r then "refuted" else "not refuted")
                 (if r || not (trace_disjuncts_enabled ()) then ""
                  else ": " ^ Formula.str_of e)));
          if r then go left rest
          else if List.length left >= 1 then `Nothing
          else go [ e ] rest
    in
    let ds = Formula.disjuncts_list_of inst in
    if skip_redundant_enabled () && List.exists ds ~f:valid_on_its_face then (
      (* a valid instance follows from anything: it can neither prove the
         piece nor leave a fact other than [true] *)
      Atomic.incr instances_skipped;
      Common.PhaseTime.event_here "lemma-instance-skipped";
      trace (lazy "lemma application: an instance with a valid disjunct, skipped");
      `Nothing)
    else go [] ds
  in
  let tried = ref [] in
  (* an instance's own sequences and arrays, and the opened existentials
     its terms use: what [fact_tiers] selects quantified facts by first *)
  let focus_of sub =
    Set.Poly.union_list
      (List.map (Map.Poly.data sub) ~f:(fun t ->
           Set.to_list (Term.term_sort_env_of t)
           |> List.filter_map ~f:(fun (y, srt) ->
               if
                 Term.is_array_sort srt || SeqInstantiation.is_seq_sort srt
                 || Set.mem skolems y
               then Some y
               else None)
           |> Set.Poly.of_list))
  in
  (* the hypothesis [body] at [sub]; an index map guarded by the range it is
     read in (see [SeqInstantiation.guard_array_witness]) leaves, once its
     reads are beta-reduced, an [ite] on that range under the very premise
     that states it, which the matching below cannot see through, so such
     [ite]s are decided by their context first (an exact rewrite) *)
  let instance_of body sub =
    let phi = Evaluator.simplify @@ Formula.nnf_of (Formula.subst sub body) in
    let phi =
      if
        Map.Poly.exists sub ~f:(fun t ->
            SeqInstantiation.mentions_comprehension t)
      then Evaluator.simplify (Evaluator.decide_contextual_ites phi)
      else phi
    in
    let phi = Evaluator.split_seq_reads_for_validity phi in
    (* the split leaves guards such as [len x < len x] where it read a
       concatenation at the length of its own prefix *)
    if skip_redundant_enabled () then Evaluator.simplify phi else phi
  in
  let rec round k facts hyps =
    if
      k > max_rounds || List.is_empty hyps
      || !asked >= question_cap ()
    then
      false
    else
      let progress = ref false in
      let rec over_hyps facts kept = function
        | [] -> `Facts (facts, List.rev kept)
        | (Formula.Bind (_, senv, body, _) as h) :: rest -> (
            let insts = instances ~free ~facts senv body in
            trace
              (lazy
                (sprintf
                   "lemma application: a hypothesis over %d binders, %d \
                    instances"
                   (List.length senv) (List.length insts)));
            (* [partial_index_instances]: with no complete instance, the
               hypothesis at a partial one, its unmatched binders left
               universal, asked as one question beside the facts; it follows
               from the negated piece, so an unsatisfiable answer proves the
               piece, as any refuted instance does *)
            let partial_proof () =
              partial_index_instances_enabled () && List.is_empty insts
              && List.exists (partial_substitutions ~facts senv body)
                   ~f:(fun (sub, rest) ->
                     Common.PhaseTime.event_here "lemma-partial-instance";
                     (* the one-point rule, an equivalence, removes a
                        binder left out that a disjunct [x <> t] fixes (a
                        second name the premise gives a matched term) *)
                     let inst =
                       Evaluator.elim_onepoint_and_split_binders
                         (Formula.mk_forall_if_bounded rest
                            (Formula.subst sub body))
                     in
                     trace
                       (lazy
                         (sprintf
                            "lemma application: partial instance at %d of %d \
                             binders, left universal: %s"
                            (Map.Poly.length sub) (List.length senv)
                            (String.concat ~sep:" "
                               (List.map rest ~f:(fun (x, s) ->
                                    Ident.name_of_tvar x ^ ":"
                                    ^ Term.str_of_sort s)))));
                     if trace_disjuncts_enabled () then
                       trace
                         (lazy
                           (sprintf
                              "lemma application: partial instance: %s"
                              (Formula.str_of inst)));
                     let ok = refuted facts inst in
                     if ok then
                       Common.PhaseTime.event_here
                         "lemma-partial-instance-proved";
                     ok)
            in
            if partial_proof () then `Proved
            else
            (* with the extended route an instance that leaves a fact ends
               the hypothesis's turn, as in the plain route, but the
               hypothesis is kept for the next round, whose instances are
               computed beside the new fact; an instance tried before (the
               same formula) is not tried again *)
            let rec try_insts_ext facts gained = function
              | [] -> if gained then `Gained facts else `Keep
              | sub :: more -> (
                  let inst = instance_of body sub in
                  if List.mem !tried inst ~equal:Stdlib.( = ) then
                    try_insts_ext facts gained more
                  else (
                    tried := inst :: !tried;
                    trace
                      (lazy
                        (sprintf "lemma application: instance %s"
                           (String.concat ~sep:", "
                           @@ List.map (Map.Poly.to_alist sub) ~f:(fun (x, t) ->
                               Ident.name_of_tvar x ^ " := " ^ Term.str_of t))));
                    if trace_disjuncts_enabled () then
                      trace
                        (lazy
                          (sprintf "lemma application: focus %s"
                             (String.concat ~sep:" "
                                (List.map (Set.to_list (focus_of sub))
                                   ~f:Ident.name_of_tvar))));
                    match apply ~focus:(focus_of sub) facts inst with
                    | `Proved -> `Proved
                    | `Fact e ->
                        trace
                          (lazy
                            "lemma application: one disjunct left, kept as a \
                             fact");
                        let fresh =
                          List.filter (Formula.conjuncts_list_of e) ~f:(fun c ->
                              not (List.mem facts c ~equal:Stdlib.( = )))
                        in
                        (* as the plain route, the next hypothesis is taken
                           after a fact; the hypothesis is kept, and its
                           untried instances are tried in the next round *)
                        if List.is_empty fresh then
                          try_insts_ext facts gained more
                        else `Gained (facts @ fresh)
                    | `Nothing -> try_insts_ext facts gained more))
            in
            let rec try_insts = function
              | [] -> `Keep
              | sub :: more -> (
                  trace
                    (lazy
                      (sprintf "lemma application: instance %s"
                         (String.concat ~sep:", "
                         @@ List.map (Map.Poly.to_alist sub) ~f:(fun (x, t) ->
                             Ident.name_of_tvar x ^ " := " ^ Term.str_of t))));
                  let inst = instance_of body sub in
                  if
                    keep_after_fact_enabled ()
                    && List.mem !tried inst ~equal:Stdlib.( = )
                  then try_insts more
                  else (
                    if keep_after_fact_enabled () then tried := inst :: !tried;
                    match apply facts inst with
                    | `Proved -> `Proved
                    | `Fact e -> `Fact e
                    | `Nothing -> try_insts more))
            in
            match
              if extended_enabled () then try_insts_ext facts false insts
              else try_insts insts
            with
            | `Gained facts ->
                progress := true;
                over_hyps facts (h :: kept) rest
            | `Proved -> `Proved
            | `Fact e ->
                progress := true;
                trace
                  (lazy "lemma application: one disjunct left, kept as a fact");
                (* with [keep_after_fact], the hypothesis stays for the next
                   round, as in the extended route, its instances tried
                   there not asked again *)
                over_hyps
                  (facts @ Formula.conjuncts_list_of e)
                  (if keep_after_fact_enabled () then h :: kept else kept)
                  rest
            | `Keep -> over_hyps facts (h :: kept) rest)
        | h :: rest -> over_hyps facts (h :: kept) rest
      in
      match over_hyps facts [] hyps with
      | `Proved -> true
      | `Facts (facts, hyps) -> !progress && round (k + 1) facts hyps
  in
  (* with the extended route, the facts alone first: a piece of a split
     conclusion is often a consequence of the premises that needs no
     hypothesis at all *)
  let proved =
    (extended_enabled () && refuted facts (Formula.mk_true ()))
    || round 1 facts hyps
  in
  if (not proved) && !asked >= question_cap () then
    Common.PhaseTime.event_here "lemma-question-cap";
  trace
    (lazy
      (sprintf "lemma application: %s after %d questions%s"
         (if proved then "proved" else "not proved")
         !asked
         (if skip_redundant_enabled () then
            sprintf " (process-wide: %d reused, %d instances skipped)"
              (Atomic.get questions_reused) (Atomic.get instances_skipped)
          else "")));
  proved

(** [true] only when [phi] is valid; [valid psi] must be [true] only when [psi]
    is valid. [usable fact] says whether a fact may be put in a question (the
    caller's refusal of a shape it may not return on).  With [skolemize]
    (default [!extended]) the top-level existential facts are opened first
    ([skolemize_existential_facts]).  With [!extended], [phi] is split into
    its conjuncts and each by [goal_pieces], and proved when every piece is
    (exact, as that function says) -- after the plain route has failed on
    [phi] whole, which is tried first (after a short goal-first probe under
    [goal_first_probe]) -- each piece trying its own negated goal first.  [outcome psi], when
    given, is used in place of [valid]: [`Valid] only when [psi] is valid
    (as [valid] promises), [`Invalid] when a countermodel was found, and
    [`Unknown] otherwise; the extended route asks a disjunct again by cases
    only after [`Unknown]. [law_outcome], when given, is used in place of [outcome] for
    the questions asked beside a law instance ([retry_with_laws]), with the
    same promise. *)
let prove ?(trace = fun (_ : string lazy_t) -> ())
    ?(skolemize = extended_enabled ())
    ?outcome ?law_outcome ~usable ~valid phi =
  Atomic.incr pieces_tried;
  (* the answers of this piece's questions ([skip_redundant]), shared by the
     probe, the plain route and the extended route, which ask the same
     question again where their orders meet *)
  let memo = ref [] (* global-ok: local to one [prove] call *) in
  trace
    (lazy
      (sprintf "lemma application: a piece of size %d: %s"
         (Formula.ast_size phi)
         (String.prefix (Formula.str_of phi) 600)));
  let plain () =
    with_extended false (fun () ->
        prove_one ~trace ~skolemize:false ~goal:None ~usable ~valid ~outcome
          ~law_outcome ~memo phi)
  in
  (* the goal pieces of the extended route, each with its goal and whether
     that goal was found by the last-witness-disjunct rule *)
  let goal_pieces_of () =
    let conjuncts = Formula.conjuncts_list_of phi in
    let pieces =
      List.concat_map conjuncts ~f:(fun c ->
          let ds = Formula.disjuncts_list_of c in
          List.map (goal_pieces c) ~f:(fun p -> (ds, p)))
    in
    trace
      (lazy
        (sprintf "lemma application: %d conjuncts, %d goal pieces"
           (List.length conjuncts) (List.length pieces)));
    List.map pieces ~f:(fun (ds, p) ->
        (* the conjunct this piece took: its disjunct not among [ds] *)
        match
          List.find (Formula.disjuncts_list_of p) ~f:(fun d ->
              not (List.mem ds d ~equal:Stdlib.( = )))
        with
        | Some _ as g -> (p, g, false)
        | None ->
            (* nothing was split ([goal_pieces] returned the conjunct
               whole): the piece's last top-level disjunct that is a
               witness goal is its goal.  This is the shape of a piece
               whose conclusion an earlier split already took apart, so
               that the witness existential is a disjunct of its own;
               without it the goal's negation keeps its place among the
               hypotheses and is tried after every law ahead of it, which
               can spend the question budget before the goal is reached.
               The last, not the first: a premise universal over a
               sequence (a law) is, negated, a witness existential too,
               and a clause read as a disjunction puts its negated
               premises before its conclusion.  The disjuncts are read
               off [p]'s negation normal form, so that an implication's
               conclusion is one of them; [prove_one] finds the goal
               among the negation's conjuncts by its binders, which the
               normal form keeps.
               Contract: [goal] decides only the order in which
               [prove_one] tries the hypotheses, never what a proof is
               -- every question asked is still a validity question
               whose [`Valid] only is read -- so [prove] stays [true]
               only when [phi] is valid, whichever disjunct is taken;
               the order changes only which proof (if any) is found
               within the question budget. *)
            let g =
              List.find
                (List.rev (Formula.disjuncts_list_of (Formula.nnf_of p)))
                ~f:is_witness_goal
            in
            (p, g, Option.is_some g))
  in
  (* computed once, so that the probe and the full route see the same pieces
     (physically: a piece the probe proved is recognised by identity) *)
  let goal_pieces_of =
    let gps = lazy (goal_pieces_of ()) in
    fun () -> Lazy.force gps
  in
  (* the pieces the probe proved, skipped by the full extended route (a
     proved piece is valid, whichever pass proved it) *)
  let probe_proved = ref [] in
  let probe () =
    match current_goal_first_probe () with
    | None -> false
    | Some n ->
        let gps = goal_pieces_of () in
        if not (List.exists gps ~f:(fun (_, _, w) -> w)) then false
        else (
          trace
            (lazy
              (sprintf "lemma application: goal-first probe, %d questions per \
                        piece"
                 n));
          let proved =
            with_question_cap_override (Some n) (fun () ->
                List.for_all gps ~f:(fun (p, goal, _) ->
                    let ok =
                      prove_one ~trace ~skolemize ~goal ~usable ~valid
                        ~outcome ~law_outcome ~memo p
                    in
                    if ok then probe_proved := p :: !probe_proved;
                    ok))
          in
          trace
            (lazy
              (sprintf "lemma application: goal-first probe %s"
                 (if proved then "proved the piece" else "left the piece")));
          proved)
  in
  let proved =
    if extended_enabled () && probe () then true
    else if extended_enabled () && plain () then true
    else if extended_enabled () then
      (* the plain route first: it asks at most [max_questions] questions and
         proves what it proves in the same order as without the extension, so
         the extension's larger budget and its case questions are spent only on
         a piece the plain route leaves (asked first on a file whose pieces the
         plain route proved in about 32 s, they ran 45 s on the first piece
         alone and the run lost its answer).  A conjunction is valid exactly when each conjunct is: the ladder
         hands over a coarse piece that is a conjunction of its sub-pieces *)
      List.for_all (goal_pieces_of ()) ~f:(fun (p, goal, _) ->
          List.mem !probe_proved p ~equal:phys_equal
          || prove_one ~trace ~skolemize ~goal ~usable ~valid ~outcome
               ~law_outcome ~memo p)
    else
      prove_one ~trace ~skolemize ~goal:None ~usable ~valid ~outcome
        ~law_outcome ~memo phi
  in
  if proved then Atomic.incr pieces_proved;
  proved

(** The route's question as the zero-unknown verdict asks it: the validity of
    [psi] in a fresh Z3 context under [ms] milliseconds, [`Valid] only from
    Z3's proof (the sequence-axiom fallback's included), [`Invalid] when Z3
    found a countermodel (read only by the extended route, to skip asking by
    cases), [`Unknown] otherwise -- and without asking when Z3 may not return
    on the shape.  Labelled ["lemma"] for [COAR_Z3_RLIMIT_LOG].

    [rlimits = (native, fallback)] bounds the question by Z3's resource count
    instead of by the wall clock: [native] units for the question as asked,
    [fallback] for the sequence-axiom fallback asked after an undecided
    answer, whose wall-clock budget is then [ms] in place of the
    process-wide one, so that [ms] is the kill of both and the count is what
    stops a question that does not decide.  An exhausted count is
    [`Unknown], which the route reads as it reads a timeout.  [None]: the
    wall clock alone, the fallback at its process-wide budget.  The bounds
    change only which questions are decided, never what a decision says. *)
(* With [COAR_DUMP_LEMMA_QUESTIONS=dir] in the environment, every check one
   route question makes (the native one and the sequence-axiom fallback's) is
   written as [dir/lN-PID_k.smt2] before it is asked, with its answer appended
   ([Z3interface.with_query_dump]).  A diagnostic: nothing is written and the
   answer is unchanged without the variable. *)
let lemma_dump_count = Atomic.make 0 (* global-ok: process-wide dump-name allocator *)

let with_lemma_dump f =
  match Sys.getenv "COAR_DUMP_LEMMA_QUESTIONS" with
  | None -> f ()
  | Some dir ->
      Z3Smt.Z3interface.with_query_dump
        (sprintf "%s/l%d-%d" dir
           (Atomic.fetch_and_add lemma_dump_count 1)
           (Common.ForkGuard.self_pid ()))
        f

(* [lemmas.fork_unreturning]: [true] asks a question on which Z3 may ignore
   its own timeout and resource limit ([Z3interface.may_ignore_timeout]: a
   quantifier and a sequence read) in a forked copy killed after twice the
   question's budget and one second more (the native question and the
   sequence-axiom fallback are each given [ms]; the second covers the copy's
   own work), [ForkedQuery.first_in_copy]; the answer comes back as it is,
   since [z3_outcome]'s answers carry no model.  A copy killed, dead or not
   made in time is [`Unknown], which the route reads as it reads a timeout,
   so only proofs Z3 would have given after the kill are lost.  A WORKAROUND
   for Z3 5.1.0: in a context that has been in a scope, its sequence theory
   can loop in propagation (each round building new [seq.at] axioms) without
   reading its [timeout] or its [rlimit]; one route question over an instance
   of a universal at a concatenation's index, with a 2 s budget and a 300,000
   unit count, grew to a 6 GB memory cap in about 90 s in every run, every
   sample of its stack inside [theory_seq::propagate], while the z3 binary
   given the dumped question alone answered [unsat] in 0.03 s.  Remove it
   with the other callers of [may_ignore_timeout] when the reproducer for
   [benchmarks/SMT/simple/z3_seq_pin_scoped_timeout_unsat.smt2] reports the
   defect gone for the z3 that opam installs.  Process-wide, set once by the
   coordinator as its siblings. *)
let fork_unreturning = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let fork_unreturning_enabled () =
  Option.value_map (configured_policy ()) ~default:!fork_unreturning ~f:(fun p ->
      p.fork_unreturning)

let fork_margin_ms = 1000

(* [z3_outcome_with ~refuse_unreturning]: with [true], a question of the
   shape Z3 may not return on ([Z3interface.may_not_return]) is answered
   [`Unknown] unasked, as [z3_outcome] does; with [false] it is asked, in a
   killed copy when [fork_unreturning] is set *)
let rec z3_outcome ~ms ?rlimits psi =
  z3_outcome_with ~refuse_unreturning:true ~ms ?rlimits psi

and z3_outcome_with ~refuse_unreturning ~ms ?rlimits psi =
  if refuse_unreturning && Z3Smt.Z3interface.may_not_return psi then `Unknown
  else
    let ask ~timeout:_ =
      with_lemma_dump @@ fun () ->
      let native, fallback =
        match rlimits with None -> (None, None) | Some (n, f) -> (Some n, Some f)
      in
      let fenv =
        Z3Smt.Z3interface.fenv_reached_by (Ast.LogicOld.get_fenv ()) psi
      in
      match
        Z3Smt.Z3interface.with_rlimit ~label:"lemma" native @@ fun () ->
        Z3Smt.Z3interface.with_seq_axiom_rlimit fallback @@ fun () ->
        Z3Smt.Z3interface.with_seq_axiom_fallback_base
          (Option.map fallback ~f:(fun _ -> ms))
        @@ fun () ->
        Z3Smt.Z3interface.check_valid ~timeout:(Some ms) ~fresh_solver:true
          ~id:None fenv psi
      with
      | `Valid -> `Valid
      | `Invalid _ -> `Invalid
      | _ -> `Unknown
    in
    if fork_unreturning_enabled () && Z3Smt.Z3interface.may_ignore_timeout psi then
      ForkedQuery.first_in_copy ~copy_timeout:(Some ms)
        ~ms:((2 * ms) + fork_margin_ms)
        ~event:"lemma-fork" ~ask
        ~here_for:(fun _ -> false)
        ~label:(function
          | `Valid -> "valid" | `Invalid -> "invalid" | `Unknown -> "unknown")
        ~lost:`Unknown
    else ask ~timeout:None

(* [z3_outcome_remembered ~ms ?rlimits psi]: [z3_outcome ~ms ?rlimits psi],
   answered from memory when the same question was asked before in this
   domain (or, for a forked copy, before its fork).

   The key is [(ms, rlimits, D, psi')]: [psi'] is [psi] with its bound
   variables renamed by position ([Formula.aconv_tvar_norm_scoped]), and [D]
   the definitions of the recursive functions [psi] reaches, as an
   association list, which is what gives the question its meaning besides
   [psi] itself.  Two keys are compared structurally; a key that cannot be
   compared (a lookup that raises) is a miss.

   Contract: every answer returned is one [z3_outcome] gave to a question
   with an equal key, hence about the same formula under the same
   definitions; [`Valid] and [`Invalid] are facts about that formula, and
   [`Unknown] carries nothing, so a caller that reads only those facts
   (the route reads [`Valid] as a proof and [`Invalid] as a countermodel)
   draws no conclusion it could not draw by asking again.  Each question
   is still asked by the caller ([prove_one] counts it against its cap
   as before), so the route's questions and their order are unchanged
   whenever a second asking would get the first answer; this holds when the
   answer is decided by Z3 within its resource counts in a fresh solver, and
   can fail only where the wall clock or a forked copy's kill ended the
   first asking.  On the route's questions that is rare: every undecided
   answer in the run described below came back well inside the 2 s wall clock (a
   resource count exhausted, or the sequence theory or the quantifier
   instantiation incomplete, after at most 1.8 s), so the remembered answer
   is the one Z3's own count gives again.
   Why: on a Rust layout goal's zero-unknown verdict, 689 of 1,116 route
   checks dumped in one 300 s run were repeats of an earlier check's text,
   mostly [`Unknown] answers (560), each of which costs a forked copy's wait;
   the same pieces are handed to the route again by the ladder's later
   stages, and every [prove] call starts its own question memory. *)
let outcome_memory_limit = 20_000

let outcome_memory_key :
    ( int * (int * int) option * (Ident.tvar * _) list * Formula.t,
      [ `Valid | `Invalid | `Unknown ] )
    Hashtbl.t
    Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> Hashtbl.PolyDeep.create ())

let outcomes_remembered = Atomic.make 0 (* global-ok: a process-wide tally, as [questions_asked] *)

(* [lemmas.remember_outcomes]: whether [z3_outcome_remembered] remembers; with
   [false] it is [z3_outcome].  Process-wide, set once by the coordinator as
   its siblings. *)
let remember_outcomes = ref false (* global-ok: a process-wide config switch, set once by the coordinator as its siblings *)

let remember_outcomes_enabled () =
  Option.value_map (configured_policy ()) ~default:!remember_outcomes ~f:(fun p ->
      p.remember_outcomes)

let z3_outcome_remembered ~ms ?rlimits psi =
  if not (remember_outcomes_enabled ()) then z3_outcome ~ms ?rlimits psi
  else
  let key =
    try
      let n = ref 0 (* global-ok: local to one key *) in
      Some
        ( ms,
          rlimits,
          Map.Poly.to_alist
            (Z3Smt.Z3interface.fenv_reached_by (Ast.LogicOld.get_fenv ()) psi),
          Formula.aconv_tvar_norm_scoped
            (fun () ->
              incr n;
              Ident.Tvar (sprintf "#lemma_outcome%d" !n))
            psi )
    with exn_ when not (Common.Timer.is_async exn_) -> None
  in
  let table = Stdlib.Domain.DLS.get outcome_memory_key in
  let found =
    Option.bind key ~f:(fun k ->
        try Hashtbl.find table k
        with exn_ when not (Common.Timer.is_async exn_) -> None)
  in
  match found with
  | Some r ->
      Atomic.incr outcomes_remembered;
      Common.PhaseTime.event_here "lemma-outcome-remembered";
      r
  | None ->
      let r = z3_outcome ~ms ?rlimits psi in
      Option.iter key ~f:(fun k ->
          if Hashtbl.length table < outcome_memory_limit then
            try Hashtbl.set table ~key:k ~data:r
            with exn_ when not (Common.Timer.is_async exn_) -> ());
      r

(** a question whose validity implies [phi]'s, or [None] when it would add
    nothing: the negation [N = nnf (not phi)], its existential conjuncts
    opened over fresh variables ([skolemize_existential_facts]) and selector
    reads of defined values replaced ([subst_projection_definitions], exact
    where the defining conjunct holds, which it keeps), every read of
    an extraction read through it ([read_through_extract]), then, beside the
    conjuncts [usable] keeps, for each universal conjunct an integer binder
    of which reads a sequence, its partial instances against the other
    conjuncts at the items the opened existentials name
    ([partial_substitutions ~at], the one-point rule applied) that
    [usable] keeps too; the question is the negation of their conjunction.
    Contract: if the result is valid, [phi] is valid in every model.  Proof:
    opening an existential conjunct preserves unsatisfiability of [N]; the
    extraction rewrite is an identity; every instance follows from its
    universal, so the conjunction of [N]'s conjuncts and the instances is
    equisatisfiable with [N]; dropping the conjuncts [usable] refuses only
    weakens it, so its unsatisfiability -- the validity of the question --
    implies [N]'s, which is [phi]'s validity.  Nothing is read from an
    invalid answer.
    Why: a Rust layout goal's residual clause is valid by two per-item
    premises at the goal's item and a read of a prefix through its source;
    asked whole with those instances and that equation, z3 5.1 proves each of
    the input's three residual clauses in 0.1 s, while asked as pieces the
    instances are found only after the forms of every piece have spent their
    budgets. *)
(** [phi] with its top run of directly nested universals merged into one
    block ([forall xs. forall ys. b] is [forall (xs @ ys). b]); [phi] itself
    when it is not such a nest or a variable is bound twice along the run.
    Equal to [phi] in every model.  Why: the clause as the ladder holds it
    writes a premise over a collection's items as single-binder universals
    one inside the other, so its outermost block binds no integer that reads
    the collection and no instance was sought (the route's pieces are
    simplified first, which merges the blocks) *)
let merge_universal_nest phi =
  let rec run acc = function
    | Formula.Bind (Formula.Forall, senv, body, _) -> run (acc @ senv) body
    | body -> (acc, body)
  in
  match phi with
  | Formula.Bind (Formula.Forall, _, Formula.Bind (Formula.Forall, _, _, _), _)
    ->
      let senv, body = run [] phi in
      if
        List.contains_dup (List.map senv ~f:fst) ~compare:Ident.tvar_compare
      then phi
      else Formula.mk_forall senv body
  | _ -> phi

let instanced_clause_question ~usable phi =
  let n = Formula.nnf_of (Formula.negate phi) in
  let conjuncts =
    List.map ~f:(fun c -> merge_universal_nest (read_through_extract c))
    @@ subst_projection_definitions
    @@ skolemize_existential_facts
    @@ Formula.conjuncts_list_of n
  in
  let facts =
    List.filter conjuncts ~f:(function
      | Formula.Bind (Formula.Forall, _, _, _) -> false
      | _ -> true)
  in
  (* the variables the opened existentials introduced: the goal's items.  A
     premise is instantiated at an item the goal names, not at whichever item
     the search meets first, since the clause's premises name others *)
  let skolems =
    Set.diff
      (Set.Poly.union_list (List.map conjuncts ~f:Formula.tvs_of))
      (Formula.tvs_of n)
  in
  (* the instances, violation by violation: the negated conclusion is a
     disjunction, each disjunct one requirement violated at one item; for
     each, the premises are matched against the other facts and that
     disjunct's own conjuncts, at the items the disjunct reads, as the lemma
     route matches them in the piece the disjunct would be.  Matching the
     whole clause, or every piece, at every item kept about 140 instances
     per premise, and z3 5.1 left the clause undecided at 120 s *)
  let disjunctive = function
    | Formula.BinaryOp (Formula.Or, _, _, _) -> true
    | _ -> false
  in
  let base_facts = List.filter facts ~f:(Fn.non disjunctive) in
  let reads_items d =
    Formula.filtered_terms_of d ~f:(function
      | Term.FunApp (T_seq.SqNth _, [ _; Term.Var _ ], _) -> true
      | _ -> false)
    |> Set.fold ~init:Set.Poly.empty ~f:(fun acc t ->
        match t with
        | Term.FunApp (T_seq.SqNth _, [ _; Term.Var (y, _, _) ], _) ->
            Set.add acc y
        | _ -> acc)
  in
  let hyps =
    List.filter conjuncts ~f:(function
      | Formula.Bind (Formula.Forall, _, _, _) -> true
      | _ -> false)
  in
  let insts =
    List.concat_map (List.filter facts ~f:disjunctive) ~f:Formula.disjuncts_list_of
    |> List.concat_map ~f:(fun d ->
        let dfacts = base_facts @ Formula.conjuncts_list_of d in
        let items = reads_items d in
        let at = function
          | Term.Var (x, _, _) -> Set.mem items x || Set.mem skolems x
          | _ -> false
        in
        List.concat_map hyps ~f:(function
          | Formula.Bind (_, senv, body, _) ->
              List.map
                (partial_substitutions ~max:2 ~at ~facts:dfacts senv body)
                ~f:(fun (sub, rest) ->
                  Common.PhaseTime.event_here
                    (sprintf "instanced-clause/violation-instance-%d-binders"
                       (List.length senv));
                  Evaluator.elim_onepoint_and_split_binders
                    (Formula.mk_forall_if_bounded rest (Formula.subst sub body)))
          | _ -> []))
    |> List.dedup_and_sort ~compare:Stdlib.compare
    |> List.filter ~f:(fun i ->
        let ok = usable i in
        Common.PhaseTime.event_here
          (if ok then "instanced-clause/instance" else "instanced-clause/instance-unusable");
        ok)
  in
  if List.is_empty insts then None
  else (
    Common.PhaseTime.event_here "instanced-clause-question";
    Some
      (Formula.negate
         (Formula.and_of (List.filter conjuncts ~f:usable @ insts))))

(* [lemmas.instanced_clauses_once]: the instanced-clause questions that came
   back without a proof in this domain (or, for a forked copy, before its
   fork), keyed as [z3_outcome_remembered] keys a question: the formula with
   its bound variables renamed by position, the definitions of the recursive
   functions it reaches, and the budget it was given.
   Contract: [instanced_unproved_before ~ms psi] is [true] only when a
   question with an equal key was asked with [ms] (the stage's resource
   count is fixed by the configuration for the whole process) and was not
   proved ([remember_instanced_unproved] was called on it).  The
   caller skips such a question; since only a proof of it is ever read, a
   skip loses at most a proof that the same solver, asked the same question
   with the same budget, did not give the first time, and no answer can
   become wrong.  A key that cannot be built (a conversion that raises) is
   never remembered, so that question is asked as before.  Bounded by
   [outcome_memory_limit] entries; past it nothing new is remembered. *)
let instanced_unproved_key :
    ( int * (Ident.tvar * _) list * Formula.t, unit ) Hashtbl.t
    Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> Hashtbl.PolyDeep.create ())

let instanced_once_key ~ms psi =
  try
    let n = ref 0 (* global-ok: local to one key *) in
    Some
      ( ms,
        Map.Poly.to_alist
          (Z3Smt.Z3interface.fenv_reached_by (Ast.LogicOld.get_fenv ()) psi),
        Formula.aconv_tvar_norm_scoped
          (fun () ->
            incr n;
            Ident.Tvar (sprintf "#instanced_once%d" !n))
          psi )
  with exn_ when not (Common.Timer.is_async exn_) -> None

let instanced_unproved_before ~ms psi =
  match instanced_once_key ~ms psi with
  | None -> false
  | Some k -> (
      try Hashtbl.mem (Stdlib.Domain.DLS.get instanced_unproved_key) k
      with exn_ when not (Common.Timer.is_async exn_) -> false)

let remember_instanced_unproved ~ms psi =
  Option.iter (instanced_once_key ~ms psi) ~f:(fun k ->
      let table = Stdlib.Domain.DLS.get instanced_unproved_key in
      if Hashtbl.length table < outcome_memory_limit then
        try Hashtbl.set table ~key:k ~data:()
        with exn_ when not (Common.Timer.is_async exn_) -> ())

(* [lemmas.instanced_clauses_total_ms]: the seconds the instanced-clauses
   stage has spent in this domain (or, for a forked copy, before its fork),
   over all ladder calls.  [instanced_spent_s ()] reads it,
   [add_instanced_spent_s dt] adds a question's wall-clock time to it.  Read
   only to decide whether to ask a further question, so it changes which
   questions are asked and never an answer. *)
let instanced_spent_key : float ref Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> ref 0.)

let instanced_spent_s () = !(Stdlib.Domain.DLS.get instanced_spent_key)

let add_instanced_spent_s dt =
  let r = Stdlib.Domain.DLS.get instanced_spent_key in
  r := !r +. dt
