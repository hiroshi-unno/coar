(** Configuration of the Houdini pre-pass: when it runs against the CEGIS loop
    ([schedule]), which candidate atoms it offers ([candidates]) and how many
    ([quotas]), how its fixed point asks its questions ([questions]), and how
    the fixed point's final check is asked ([final_check]). The record is the
    [houdini] member of the validator's configuration; the qualifier generator
    whose atoms the pre-pass is also given stays the validator's
    [houdini_extracted_qualifiers], a configuration file of its own. A library
    of its own, so that the validator's configuration can hold it and the
    pre-pass's library can read it. *)

open Core

(** the copy's budget under [Parallel] *)
type parallel_budget =
  | Unbounded
      (** the copy's pre-pass has no budget of its own: it runs until it ends or
          the process it was forked from ends. The copy watches its parent and
          kills its own process group when the parent dies, so an outer time
          limit (a [timeout] around the run) bounds it, and the solver itself
          knows no overall time limit to size a budget by. The pre-pass only
          shrinks a finite candidate set, so without an outer limit it still
          ends. Costs one core and the copy's memory for as long as it runs. *)
  | Bounded of {
      budget_ms : int option; [@default None]
          (** the copy's pre-pass's budget; [None]: [budget_ms] of the pre-pass
              (and no budget when that is [None]) *)
    }
[@@deriving yojson]

(** When the pre-pass runs against the CEGIS loop. *)
type schedule =
  | Off  (** never *)
  | In_first_validation
      (** before the first candidate is checked, inside the first validation:
          the Houdini-style fixed point of the candidate atoms the input
          declares ([houdini_candidate]) is reported only when it satisfies
          every clause, and otherwise the round goes on as it would have *)
  | Before_synthesis of {
      after_ms : int option; [@default None]
          (** run the pre-pass lazily: [Some t] moves it from before the first
              round to the first round boundary at which at least [t]
              milliseconds of wall-clock time have passed since the
              coordinator's loop started. Contract:
              - [None]: exactly the eager behaviour above (before the first
                synthesis, at most once);
              - [Some t]: nothing is asked before the first round; at a later
                round boundary the coordinator asks
                [houdini_at_round_boundary ~elapsed_s], which runs the pre-pass
                iff [elapsed_s] is at least [t] milliseconds and it has not run
                in this solve, so it runs at most once; its outcome is used as
                the eager one's is (a solution is the answer; otherwise, with
                [feedback_counterexamples], its counterexamples are added and
                processed by the phases after validation before the next
                synthesis; otherwise the round goes on as it would have);
              - a problem answered before [t] never runs the pre-pass;
              - the pre-pass inside the first validation ([in_first_validation])
                is not moved: it still runs there, and once it has run the lazy
                pre-pass does not. The reason: the pre-pass with generated
                candidates spends up to [budget_ms] before CEGIS starts, which a
                problem CEGIS answers quickly pays for nothing; run after [t],
                it is paid only by problems that CEGIS has not answered by then.
          *)
      in_first_validation : bool; [@default false]
          (** also run the pre-pass inside the first validation, as
              [In_first_validation] does; it runs there only when the pre-pass
              has not run before, so beside the eager form it acts only when
              that form did not run *)
    }
      (** run the pre-pass once before the first synthesis: the coordinator asks
          [houdini_before_synthesis] before the first round, answers at once
          when the fixed point satisfies every clause, and otherwise starts the
          loop as it would have -- so a first candidate that the declared atoms
          already give does not wait for a synthesis *)
  | Parallel of {
      budget : parallel_budget;
          [@default
            Common.Util.config_default parallel_budget_of_yojson
              {|["Unbounded"]|}]
    }
      (** run the pre-pass in a forked copy of the process at the point where
          [Before_synthesis] would run it, concurrently with the loop, which
          starts at once as if the pre-pass had found nothing. The first to
          finish wins, and the winner is always a run the sequential mode could
          make:
          - the loop answers first: the copy is killed;
          - the copy's fixed point passes its final check (within [budget]): the
            copy becomes the run, answers [sat] with it, and the process exits
            with the copy's status, printing nothing more;
          - it fails within [budget_ms] (the sequential budget) and
            [feedback_counterexamples] is on: the copy becomes the run with the
            counterexamples added, exactly as the sequential pre-pass would have
            left it, the loop's progress meanwhile discarded (the sequential
            mode would not have had it either);
          - otherwise (it fails later, or spends its budget): the copy leaves
            and the loop goes on. The copy cannot send its result back instead
            of taking over: a solution or an example is a term of the
            extensible-variant term language, which does not survive [Marshal].
            The pre-pass inside the first validation is not run in this mode.
            When the copy cannot be forked (a process with a domain), the copy's
            pre-pass runs in the process before the loop, sequentially. *)
[@@deriving yojson]

(** how a sequence-existential question of the Houdini fixed point is asked
    ([questions.mode]) *)
type question_mode =
  | Plain_first
  | Switch
  | Dovetail of { start_ms : int [@default 500]  (** the first slice *) }
  | Race
[@@deriving yojson]

(** whether an atom's own question of the fixed point is asked in its pinned
    form ([questions.index_pin]) *)
type index_pin =
  | No_index_pin  (** as written *)
  | Pin_after_undecided
      (** as written; when that is undecided, its pinned form *)
  | Pin_first  (** its pinned form wherever one exists, else as written *)
[@@deriving yojson]

(** the inclusion family's second round *)
type second_round =
  | No_second_round  (** one round *)
  | Second_round of {
      budget_ms : int option; [@default None]
          (** round 2's own wall-clock budget; [None]: [budget_ms] of the
              pre-pass (and no budget when that is [None]) *)
    }
      (** on by default, with both inclusion counts at 24, for the reason given
          at [candidates.relation_inclusions]; the second round is what keeps
          the inclusions from costing the inputs the pre-pass answers without
          them. With [true], [candidates.relation_inclusions] positive and
          [quotas.inclusion] positive, the pre-pass runs in up to two rounds
          instead of one ([HoudiniCandidates.rounds]):
          - round 1 is the pre-pass with no inclusion generated: the same
            candidates, in the same order, under the same [budget_ms], as with
            [candidates.relation_inclusions = 0]; a fixed point that passes the
            final check is the outcome and nothing else is asked;
          - only when round 1's fixed point fails the final check (it has
            counterexamples and the budget was not spent), round 2 runs the
            fixed point from the FULL round-1 candidate set (not its survivors)
            plus the inclusions -- the pre-pass this switch off would run --
            under a fresh budget
            ([candidates.inclusions.second_round.budget_ms], else [budget_ms]);
            its outcome replaces round 1's, so round 1's counterexamples are
            dropped and only round 2's are fed back under
            [feedback_counterexamples];
          - when round 1 spends its budget, or has nothing to try, round 2 does
            not run (a superset of the candidates would spend it too). Each
            round's outcome is the ordinary final check of an inductive
            conjunction, so soundness is that of one round. Why: an inclusion,
            once offered, is a hypothesis of every inductive question until a
            pass refutes it, and on inputs answered from the pre-pass alone
            those extra hypotheses turned a few questions into per-question
            timeouts, each dropping an atom of the solution; while an atom
            inductive only relative to an inclusion needs the full candidate set
            beside the inclusion, which a round started from round 1's survivors
            would no longer hold. Cost: up to two budgets on an input both
            rounds fail. With [false] (or either count [0]) the questions asked
            are exactly the one-round pre-pass's. *)
[@@deriving yojson]

type inclusions = {
  skip_constructor_equations : bool; [@default false]
      (** with [true] (and [candidates.frame_equations] positive), an inclusion
          built from a definition whose inlined body is a constructor equation
          over the varied first formal is not offered when the frame family
          offers the equation it is equivalent to
          ([HoudiniCandidates.constructor_equation_body] states the test and the
          equivalence). On a Rust-derived loop such relations ([h2 = mut a h1])
          were 330 of the 336 inclusions offered, each equivalent to an equation
          [t1 = t2] and each one more question per pass of the fixed point. The
          quota [quotas.inclusion] then goes to the remaining inclusions. *)
  second_round : second_round;
      [@default
        Common.Util.config_default second_round_of_yojson
          {|["Second_round", {}]|}]
}
[@@deriving yojson]

type candidates = {
  defined_body_atoms : int; [@default 24]
      (** give the pre-pass the atoms of the input's non-recursive Bool
          definitions (a contract's pre- or postcondition, say) instantiated at
          the terms the unknown's parameters reach, at most this many per
          unknown -- the enumeration the array template's [defined_body_quals]
          makes, called with this limit. [0]: none; the default 24 is the
          measured setting of the generated classes, which are on together (see
          [houdini_extracted_qualifiers]). *)
  rec_fun_apps : int; [@default 24]
      (** give the pre-pass the applications of the input's recursive
          definitions ([define-fun-rec]) at the terms the unknown's parameters
          reach -- [x = f(t1, ..., tn)] for an integer- or real-valued [f],
          [f(t1, ..., tn)] for a Bool-valued one -- at most this many per
          unknown: the enumeration the array template's [rec_fun_app_quals]
          makes, called with this limit. Quantifier-free, so under
          [quotas.candidates]. [0]: none. The default 24 makes a loop whose
          invariant states a counted recursive function's value answer in about
          25 s where it timed out at 120 s without, and costs nothing measurable
          on inputs without such definitions *)
  frame_equations : int; [@default 24]
      (** offer the pre-pass at most this many equations [t1 = t2] between terms
          of one sort that two different parameters of an unknown reach
          ([HoudiniCandidates.frame_equations]); [0]: none *)
  contract_memberships : int; [@default 24]
      (** offer at most this many memberships of reached terms in the Boolean
          relations an unknown carries and in the input's non-recursive Boolean
          definitions ([HoudiniCandidates.memberships]); [0]: none *)
  oriented_inequalities : int; [@default 96]
      (** offer at most this many sign facts, orders and difference bounds over
          the integer terms an unknown reaches
          ([HoudiniCandidates.inequalities]); [0]: none *)
  quantified_facts : int; [@default 24]
      (** offer at most this many of the problem's own quantified subformulas
          instantiated at the terms an unknown reaches
          ([HoudiniCandidates.quantified_facts]); [0]: none *)
  quantified_facts_frame_only : bool; [@default true]
      (** with [candidates.quantified_facts] positive, each input fact the
          family instantiates that has a free variable of an opaque sort (a sort
          variable, an uninterpreted sort, a datatype; not an integer or a
          sequence, whose facts are ranges over a moving counter) some term
          reached from the unknown's frame parameters has (the parameters every
          loop of the unknown passes on unchanged,
          [HoudiniCandidates.frame_positions]) is instantiated with those terms
          only, in place of its instances of before; the facts instantiated are
          the same ([quantified_facts ~frame]). A precondition over a function's
          arguments stays true over a loop that keeps them, while its instances
          at the moving values were each asked, not inductive, and often left
          undecided at the question's whole budget, and the instance at the kept
          values could fall outside the instance limit. Changes only which
          candidates are offered: can lose an answer, never make one wrong. *)
  quantified_facts_alpha_dedup : bool; [@default false]
      (** with [candidates.quantified_facts] positive, the family's atoms are
          deduplicated up to the names of bound variables
          ([HoudiniCandidates.alpha_canonical]) before its window of
          [candidates.quantified_facts] is taken, in place of by printed form.
          Why: [normal] names binders freshly, so one range fact the clauses
          state under several bound names ([forall q145. ...],
          [forall q194. ...]) took several places; on a Rust-derived loop the
          whole window of 24 was such copies. Only which atoms fill the window
          changes: an atom kept is one kept before or one the copies displaced.
          [false]: by printed form *)
  quantified_facts_closed_beside : bool; [@default true]
      (** with [candidates.quantified_facts] positive, an atom of the family
          with no free term variable (a sentence the input states, such as one
          a preprocessing step dropped as valid and the input's record still
          holds) does not count against [candidates.quantified_facts] nor
          [quotas.quantified]: it is offered beside them, together with the
          open atoms it would have displaced from the limit
          ([HoudiniCandidates.quantified_facts_split]). Every atom offered with
          the switch off is still offered; only candidates are added, so this
          cannot make an answer wrong. Why: such a sentence is small, ranked
          ahead of the open facts, and took the last slot from an atom an
          answer needed. [false]: closed atoms compete inside the limit, as
          before. *)
  relation_inclusions : int; [@default 24]
      (** on by default (24), with [quotas.inclusion = 24] and
          [candidates.inclusions.second_round]: together they answered 47 of 105
          Rust-derived inputs where the configuration without them answered 40,
          losing none and contradicting no answer. Offer at most this many
          inclusions [forall x. R(t1, x) => R(t2, x)] between two reached terms
          of a relation's first argument, for the Boolean relations an unknown
          carries and the input's non-recursive Boolean definitions of two or
          more formals ([HoudiniCandidates.inclusions]); being quantified, they
          fall under [quotas.quantified] when that is positive and
          [quotas.inclusion] is [0]; [0]: none *)
  guarded_inclusions : int; [@default 24]
      (** offer at most this many inclusions guarded by a range the input
          states for a bound integer variable
          ([forall x. g(x) /\ R(t1, x) => R(t2, x)], with [g] from
          [HoudiniCandidates.range_guards], at most four ranges, the smallest
          first; [HoudiniCandidates.guarded_inclusions]), as a family of their
          own with this quota, generated wherever [relation_inclusions] is
          (round 2 under [inclusions.second_round]). When every step of a
          loop states the inclusion only inside the range (a frontend that
          guards each quantified machine integer by its type's range), the
          unguarded inclusion is not inductive and the guarded one is. The
          family is empty unless the input bounds an integer variable by
          constants, and the default chains of MuVal and MuStrat turn the
          Houdini pre-pass off, so the quota acts only where such a range
          exists. [0]: none *)
  inclusions : inclusions;
      [@default Common.Util.config_default inclusions_of_yojson "{}"]
      (** how the inclusions are offered *)
  exists_memberships : int; [@default 24]
      (** offer at most this many existential memberships
          [exists t. r[.., t, ..]] and [exists t. r[.., t, ..] /\ len t + x = y]
          for a Boolean relation an unknown carries whose index sorts are all
          reached but one, a sequence sort
          ([HoudiniCandidates.exists_memberships]): the history a loop keeps,
          which no term over the parameters denotes. They have a quota of their
          own of the same size, outside [quotas.candidates], [quotas.quantified]
          and the inclusions' quota, as the inclusions do with
          [quotas.inclusion]: the atoms the other classes keep are exactly those
          they keep with this family off. Their questions bind a sequence
          existentially, which [questions.seq_instantiation] is for. [0]: none
      *)
  exists_membership_pointwise : int; [@default 0]
      (** offer at most this many existential memberships whose history is a
          sequence [t] conjoined with a pointwise fact about its elements,
          [exists t. r[..t..] /\ forall i. 0 <= i < len t => r'[..t[i]..]],
          for each Boolean relation [r'] the unknown carries that has an index
          of the sequence's element sort
          ([HoudiniCandidates.exists_memberships ~pointwise_only:true]): a
          loop's history together with what each step of it established, such
          as a filter's rejection of every item it skipped ([post(f, t[i],
          false)] beside [produces(e, t, s)]). A family of its own,
          ["exists-membership-pointwise"], on its own quota. [0]: none *)
  array_pair_memberships : bool; [@default true]
      (** with [candidates.exists_memberships], the family also takes as the
          history's sort a single-constructor datatype of exactly an
          [Int]-indexed array and an [Int] (the array-plus-length encoding of a
          sequence that Rust-derived inputs over Creusot's [Seq] use):
          [exists a l. r[.., c(a, l), ..]] and
          [exists a l. r[.., c(a, l), ..] /\ l + x = y]. Without it only a
          sequence sort is taken, as before. A candidate atom like any other: it
          is kept only when the fixed point proves it, and the fixed point is
          reported only after the ordinary check against every clause. *)
  guarded_frame_equations : int; [@default 48]
      (** offer at most this many guarded frame equations [x = y => u = v]
          ([HoudiniCandidates.guarded_frame_equations]): a frame equation
          between two parameters' reached terms that holds only until a counter
          reaches its bound ([n = e.1 => s.0 = e.0]: no iteration yet, so the
          inner state is untouched). They have a quota of their own of the same
          size, after the existential memberships', so the atoms the other
          classes keep are those they keep with this family off. [0]: none *)
  empty_guarded_frames : int; [@default 24]
      (** offer at most this many empty-guarded frame equations
          [len s = 0 => u = v] ([HoudiniCandidates.empty_guarded_frames]): a
          frame equation between two parameters' reached terms that holds while
          a reached sequence, the history a loop keeps, is still empty
          ([len sk = 0 => m.0 = s.0]: nothing drained yet, so the inner iterator
          is the one the adapter was built from). They have a quota of their own
          of the same size, after the guarded frame equations', so the atoms the
          other classes keep are those they keep with this family off. Adding
          candidates can only change which fixed point is found, and the fixed
          point is reported only after the ordinary check against every clause.
          [0]: none *)
  last_element_equations : int; [@default 24]
      (** offer at most this many equations [v = s[len t]] between a reached
          term and the entry of a reached sequence at the length of another
          ([HoudiniCandidates.last_element_equations]): the current value a loop
          also keeps as the last entry of a ghost history ([g = fs[len s]], the
          closure state beside the history of produced items), which no other
          family offers. On its own quota, after every other family, so it takes
          no place from them and adds at most this many questions per pass. [0]:
          none *)
  length_sums : int; [@default 24]
      (** offer at most this many equations [len s + x = t] between a reached
          sequence's length, a shift [x] (zero or a reached integer term) and a
          target [t] (a reached integer term or another reached sequence's
          length) -- the count a loop keeps between the items it has collected
          and an iterator's positions ([len out + a.0 = b.0])
          ([HoudiniCandidates.length_sums]). Quantifier-free, so under
          [quotas.candidates]. [0]: none *)
  affine_elements : int; [@default 24]
      (** offer at most this many universals
          [forall i. 0 <= i < len s => s[i] = t + i] for a reached sequence [s]
          of integers and [t] zero or a reached integer term -- the content of a
          sequence collected from a counting range
          ([HoudiniCandidates.affine_elements]). Being quantified, they fall
          under [quotas.quantified] when that is positive and [quotas.affine] is
          [0]; [0]: none *)
  prefix_elements : int; [@default 24]
      (** offer at most this many prefix universals
          [forall i. 0 <= i < x => s[i] = c] for a reached sequence [s] of
          integers, a reached integer term [x] (another reached sequence's
          length included, never [len s]) and [c] one of the four integer
          literals of the input smallest in absolute value
          ([HoudiniCandidates.prefix_elements]): the part of a sequence a loop
          has already overwritten, below its position. They have a quota of
          their own of the same size, after the empty-guarded frame equations',
          so the atoms the other classes keep are those they keep with this
          family off. [0]: none *)
  prefix_difference_elements : int; [@default 0]
      (** offer at most this many prefix universals
          [forall i. 0 <= i < len a - len b => s[i] = c] for a reached sequence
          [s] of integers, two further distinct reached sequences [a] and [b]
          and [c] one of the four integer literals of the input smallest in
          absolute value ([HoudiniCandidates.prefix_difference_elements]): the
          part of a sequence a loop has overwritten while consuming another
          from its front ([fin v[i] = 0] below [len v0 - len rest], the number
          of items an iterator over [v] has handed out), whose bound
          [prefix_elements] cannot state. On its own quota, after every other
          switched family's but the clause conjuncts', so the atoms the other
          classes keep are those they keep with this family off. [0]: none *)
  guarded_orders : int; [@default 24]
      (** offer at most this many orders guarded by a sequence's emptiness,
          [len s = 0 \/ t1 <= t2], for a reached sequence [s] and two distinct
          reached integer terms ([HoudiniCandidates.guarded_orders]) -- the
          bound a loop keeps only once it has produced something
          ([len out = 0 \/ b.0 <= b.1]: an iterator that produced an item was
          not past its end), which an unguarded order cannot state when the
          empty case starts from an arbitrary range. Quantifier-free, so under
          [quotas.candidates] unless [quotas.counting] is positive. [0]: none *)
  three_term_equations : int; [@default 24]
      (** offer at most this many equations [x = y - z] between three distinct
          reached integer terms (sequence lengths included), one of [x = y - z]
          and [z = y - x] for each, the smallest first
          ([HoudiniCandidates.three_term_equations]): an exact count kept
          between a counter and two positions ([n = b.0 - it0.0]).
          Quantifier-free, so under [quotas.candidates]. [0]: none *)
  shifted_elements : int; [@default 24]
      (** offer at most this many universals
          [forall i. 0 <= i < len b => a[len c + i] = b[i]] for three pairwise
          distinct reached sequences of one sort whose element sort is one the
          problem's clauses build a sequence of by concatenation
          ([HoudiniCandidates.shifted_elements]): a sequence [a] that started
          as [c] and has had the items of a history [b] pushed onto it
          ([v[len v0 + i] = pushed[i]], an [extend] loop), which no other
          family states. On its own quota, after every other family (the
          contract memberships' included), so the atoms the other classes keep
          are those they keep with this family off; at most this many
          questions more per (clause, head atom) pair and pass. With [n]
          reached sequences of one sort the family builds [n (n-1) (n-2)]
          atoms before the cut. [0]: none *)
  affix_elements : int; [@default 0]
      (** offer at most this many universals stating that one reached
          sequence [b] is a prefix, [forall i. 0 <= i < len b => a[i] = b[i]],
          or a suffix, [forall i. 0 <= i < len b => a[len a - len b + i] =
          b[i]], of another reached sequence [a] of the same sort
          ([HoudiniCandidates.affix_elements]): the prefix half of
          [*v = *vec ++ produced] that the shifted elements leave out (an
          [extend] loop), and the rest of a sequence a loop consumes from its
          front (a slice iterator). On its own quota, after every other
          switched family's, so the atoms the other classes keep are those
          they keep with this family off. With [n] reached sequences of one sort the
          family builds [2 n (n-1)] atoms before the cut. [0]: none *)
  concat_equations : int; [@default 0]
      (** offer at most this many equations [a = c ++ b] between three
          pairwise distinct reached sequences of one sort whose element sort is
          one the problem's clauses build a sequence of by concatenation
          ([HoudiniCandidates.concat_equations]): the whole of
          [*v = *vec ++ produced] of an [extend] loop, quantifier-free, where
          the shifted and affix families state it pointwise. On its own quota,
          after the affix elements'. With [n] reached sequences of one sort the
          family builds [n (n-1) (n-2)] atoms before the cut. [0]: none *)
  goal_witnesses : int; [@default 0]
      (** offer at most this many goal-witness instances
          ([HoudiniCandidates.goal_witnesses]): each conjunct of an existential
          a clause or the input states over no unknown (a postcondition
          [exists s bs idx. produces(e, s, d) /\ chain(s, bs) /\ kept(s, bs,
          idx, out)]), with its bound and free variables replaced by terms
          the unknown reaches -- the loop invariant whose witness is the
          loop's own ghost state. On its own quota, after the concatenation
          equations', in the generator's order (not ranked by size). Read
          from the input's assertions (their digest keeps the existentials)
          and the preprocessed clauses. Like every family, a set of formulas
          over the unknown's parameters offered to the pre-pass only, so it
          can cost questions and never an answer. [0]: none *)
  constructor_cases : int; [@default 24]
      (** offer atoms inside the cases of a datatype with several constructors
          ([HoudiniCandidates.constructor_cases]), which the other families do
          not reach (their terms stop at such a datatype): for an opened view,
          in which every reached term [t] of the sort is replaced by the fields
          of one constructor [c], the frame, inequality, length-sum,
          affine-element, three-term, guarded-order and empty-guarded-frame
          families over the view, each atom guarded by the testers [is_c(t)] of
          the fields it mentions; and [is_c(t) => is_c(u)], [is_c(t) => e] for a
          frame equation [e] or an emptiness [len s = 0]. What it adds: an
          adapter that keeps its inner iterator in an option
          ([Fuse { iter: Option<I> }]) relates the contents of [s.iter] and
          [o.iter] as the inner [produces] relates its states, and without this
          family its unknown gets no atom about the items produced. Sound: the
          atoms are only candidates, which the pre-pass's questions keep or
          drop, and the tester guard keeps every selector application on a
          value of its own constructor. On its own quota after every other
          family, so the atoms the other families keep are those they keep with
          it off; at most this many atoms from the tester-only part and from
          each family over each view. It builds nothing for an unknown none of
          whose parameters reaches a datatype with several constructors (an
          input without such a datatype, or one whose unknowns carry only
          integers, sequences, arrays and records), so there it costs nothing
          and changes nothing. [0]: none *)
  clause_conjuncts : int; [@default 0]
      (** offer at most this many of the quantified facts a clause states
          whole -- a top-level quantified conjunct of what it concludes (a
          goal's postcondition conjunct, a later loop's invariant conjunct),
          forall-exists included, or a quantified premise -- each moved onto
          the unknown at the clause's own application of it where every free
          variable is an argument there (up to the clause's premise
          equations between variables), and otherwise at the terms of its
          sort the unknown reaches ([HoudiniCandidates.clause_conjuncts]).
          The quantified-facts family looks through a universal whose body
          has a disequation over a bound variable and ranks the rest by size,
          so a loop invariant that must carry such a postcondition conjunct
          was never offered it. On its own quota, after every other family,
          so the atoms the other families keep are those they keep with it
          off; at most this many questions more per (clause, head atom) pair
          and pass. Candidates only: kept when the fixed point proves them,
          reported after the ordinary check against every clause. [0]:
          none *)
  head_premises : int; [@default 0]
      (** with [clause_conjuncts] positive: also offer, with the clause
          conjuncts (so in the same runs and under the same restriction),
          at most this many quantifier-free premises of the clauses that
          derive the unknown, moved onto its parameters through the head's
          arguments, single-constructor records and the clause's premise
          equations ([HoudiniCandidates.head_premises]). Candidates only: kept
          when the fixed point proves them and reported after the ordinary
          check against every clause, so the family can cost questions and
          never make an answer wrong. Why: on a Thrust goal part the goal
          needed [index(pair.0.0) < len(offsets)] about values the deriving
          clause hands on, which that clause states as a premise; with the
          two atoms placed by hand the file answered (sat in 160 s) and
          without them it did not (300 s, 1 run each). [0]: none *)
  single_index_clauses : int; [@default 0]
      (** offer at most this many single-index clauses
          ([HoudiniCandidates.single_index_clauses]): disjunctions of two or
          three literals over the cells of the unknown's arrays at one
          universally quantified integer index [r] and over its scalars,
          [forall r. l1(r) /\ l2 => l3(r)] -- the per-index facts of a
          protocol over a set of processes ([Prepared(r) in msgs =>
          rmState[r] /= working]), whose literals read two different cells at
          one index, which no other family states. Their constants are the
          integer literals of the problem's clauses in a value position (at
          most eight), their datatype indices the constructors the clauses
          apply to an open integer and the closed constructor terms the
          clauses mention. The bound is a count of atoms: generation stops
          there, the smaller shapes first. On its own quota, after every
          other family, so the atoms the other families keep are those they
          keep with it off. Under a two-round pre-pass
          ([inclusions.second_round]) it is offered with the inclusions, in
          round 2 only, so round 1 asks exactly the questions it asks with
          the family off: offered in one round, its 1,024 quantified atoms
          were hypotheses of every question, and inputs answered from the
          declared atoms alone in under a second took 4-200 s. Offered only
          to an unknown the input declares candidate atoms for: the family
          strengthens a declared invariant, and on an undeclared false one
          (an invariance control) its round only delays the refutation. Candidates only: kept when the fixed point proves
          them, reported after the ordinary check against every clause, so
          the family can cost questions and never make an answer wrong. Why:
          two-phase commit's consistency is inductive only with seven such
          facts beside its typing, none of which another family generated.
          [0]: none *)
  parity_atoms : int; [@default 24]
      (** offer at most this many parity atoms [t mod 2 = 0], [t mod 2 = 1]
          for [t] a reached integer term or the sum of two distinct ones
          ([HoudiniCandidates.parity_atoms]), and only when the problem's
          clauses take a remainder or a quotient by 2, so an input that never
          asks about parity is offered nothing: the invariant of a loop that
          moves two counters by even total steps chosen by the parity of their
          sum ([(x + y) mod 2 = 0]), which no linear family states. Single
          terms first, then the pairs in order. On its own quota, after every
          other family, so the atoms the other families keep are those they
          keep with it off. Candidates only, so the family can cost questions
          and never make an answer wrong. [0]: none *)
  drop_premise_atoms : bool; [@default true]
      (** leave out of the pre-pass's candidates a generated atom that every
          clause applying the unknown already has as a premise at each
          application ([HoudiniCandidates.premise_redundant]): a law of a
          universal the unknown carries, which the reader put into each such
          clause. It cannot change whether a clause holds, and cost a question
          per clause and pass and a hypothesis in every other question. *)
}
[@@deriving yojson]
(** the candidate families the pre-pass is offered beside the declared atoms (an
    [int] is the family's quota per unknown, [0]: none) *)

type quotas = {
  candidates : int; [@default 128]
      (** how many candidate atoms an unknown may carry into the pre-pass when
          atoms are generated (the two switches above); the declared atoms are
          always kept, and the generated ones fill the remainder, the smallest
          by [Formula.ast_size] first. The pre-pass asks, per pass, one question
          per remaining atom per (clause, head atom) pair, and makes at most one
          pass more than it has atoms, so the number of questions grows with the
          square of the cap in the worst case and linearly when most atoms go in
          the first pass, which is the common case (a generated atom that is not
          inductive fails there). The default 128 is the setting the generated
          classes were measured with together; it is bounded in time by
          [budget_ms] rather than by the square above, since a spent budget
          drops every atom not yet confirmed. Ignored when no atom is generated.
      *)
  membership : int; [@default 24]
      (** with a positive value, the contract memberships
          ([candidates.contract_memberships]) are taken out of
          [quotas.candidates] and given a quota of their own of this many, after
          every other family, in the generator's order (see
          [HoudiniCandidates.merge]'s [own_quotas]). Why: a membership of a
          three-place relation over a sequence ([r(e.0, sk, s.0)], the loop
          history of an adapter) is larger than the oriented inequalities over
          the same terms, so under one ranking by size the default 96
          inequalities fill the cap before it; an input whose invariant needs
          that membership then lost it, and lowering the inequality quota to
          make room cost another input the two inequalities it needs. Adding a
          family's own quota can only add questions; the fixed point is reported
          only after the ordinary check against every clause. [0]: the
          memberships rank with the other quantifier-free atoms, as before. *)
  quantified : int; [@default 24]
      (** with a positive value, the quantified generated atoms of an unknown
          are kept apart from [quotas.candidates]: at most this many of them,
          the smallest first, beside the cap rather than inside it (see
          [HoudiniCandidates.merge]). [0]: one ranking by size for all generated
          atoms, in which the quantified ones, being the largest, are the first
          a cap drops. *)
  inclusion : int; [@default 24]
      (** on by default (24), with [candidates.relation_inclusions = 24] and
          [candidates.inclusions.second_round], for the reason given at the
          first. With a positive value, the inclusions
          ([candidates.relation_inclusions]) have a quota of their own, outside
          both [quotas.candidates] and [quotas.quantified]: the atoms the other
          classes keep are exactly those they keep with the inclusions off, and
          at most this many inclusions, the smallest first, are added beside
          them ([HoudiniCandidates.merge]). Ranked with the other quantified
          atoms, the inclusions (small universals) took the whole quantified
          quota on Rust-derived loops and displaced the contract's pointwise
          facts that the pre-pass answered those inputs from. Generating them is
          inside [budget_ms] as every class is; but each atom added here is one
          more question per (clause, head atom) pair in each pass of the fixed
          point, so a quota costs fixed-point time in proportion to it, bounded
          only by the same budget. [0]: the inclusions are ranked with the other
          generated atoms. *)
  affine : int; [@default 24]
      (** with a positive value, the affine element universals
          ([candidates.affine_elements]) have a quota of their own outside both
          caps, as [quotas.inclusion] gives the inclusions: the atoms the other
          classes keep are exactly those kept with the family off, and at most
          this many affine universals, the smallest first, are added after them.
          [0]: ranked with the other generated atoms. *)
  counting : int; [@default 72]
      (** with a positive value, the length sums, the three-term equations and
          the guarded orders ([candidates.length_sums],
          [candidates.three_term_equations], [candidates.guarded_orders]) have a
          quota of their own outside both caps, with the contract of
          [quotas.inclusion]: the atoms the other classes keep are exactly those
          kept with these families off, and at most this many of theirs, the
          smallest first, are added after the inclusions and the affine
          universals. Ranked with the quantifier-free atoms under
          [quotas.candidates], they are larger than the sign facts and orders of
          the other families, and a needed three-term equation was cut by the
          cap before a question was asked about it. [0]: ranked with the other
          generated atoms. *)
}
[@@deriving yojson]
(** how many candidate atoms an unknown carries into the pre-pass, and the
    families kept on quotas of their own *)

(** the conjunction question of classic Houdini, asked before the per-atom
    questions *)
type drop_by_model =
  | No_drop_by_model  (** one question per atom *)
  | Drop_by_model of {
      solver_ms : int option; [@default None]
          (** with [questions.drop_by_model], [Some ms]: an atom the
              countermodel leaves undecided after substitution and
              simplification (an application of a recursive function such as a
              datatype's size, a quantifier over the model's arrays, an
              existential over a sequence) is asked of the solver with the
              model's values substituted, in a forked copy killed after [ms]
              (capped by what is left of the pre-pass's budget): unsatisfiable
              makes it false in the model, so it is dropped; its negation
              unsatisfiable makes it true. Why: on an iterator adapter's loop
              the atoms no substitution judged were left to their own clause
              questions, and four of those (existentials over the loop's history
              with a wrong length) took 31 s of a 41 s fixed point. Sound as the
              model drop is: an atom is dropped only when false in the
              countermodel *)
      quantified_aside : bool; [@default false]
          (** with [questions.drop_by_model], an atom that is not
              quantifier-free is never put in the conjunction question, only
              judged against each of its countermodels (dropped when false in
              one) and otherwise left to its own question. Why: with
              [questions.drop_by_model.solver_ms] such atoms (existentials over
              a loop's history) are judged true and stay in the conjunction, and
              a conjunction holding dozens of sequence existentials was a
              question that did not return within the pre-pass's budget, where
              the same conjunction without them was proved or refuted in a
              fraction of a second *)
      batch_ms : int option; [@default None]
          (** with [questions.drop_by_model], [Some ms]: once per countermodel,
              the atoms its substitution leaves undecided (quantified atoms,
              applications of a recursive function such as a datatype's size,
              reads of a relation at elements of an uninterpreted sort) are
              judged all together in one forked copy killed after [ms] (capped
              by the pre-pass's budget), each asked of Z3 with the model's
              values substituted and at most 500 ms: unsatisfiable makes it
              false in the model, its negation unsatisfiable true; an atom the
              copy does not decide, or a killed copy, leaves it to its own
              question. Why: on a fold loop the countermodel left 68-80 of 136
              atoms unjudged, and [questions.drop_by_model.solver_ms] paid a
              fork per atom. Sound as the model drop is: an atom is dropped only
              when false in the countermodel *)
      conjunction_ms : int option; [@default Some 6000]
          (** with [questions.drop_by_model] and [questions.seq_question_ms],
              [Some ms]: a conjunction question's witness-instantiation route is
              capped at [ms] instead of [questions.seq_question_ms]. Why: one
              conjunction question decides many atoms, and cut short it leaves
              every held atom to its own question. On an iterator adapter's loop
              (skip) a conjunction of 51 atoms was proved by the route in about
              2 s, which a 1 s cap cut, and the fixed point then ran past the
              pre-pass's budget; on a generic fold an uncapped conjunction
              question ran 23 s and proved nothing. [None]: the same cap as
              every other question *)
      conjunction_plain_first_ms : int option; [@default None]
          (** with [questions.drop_by_model], [Some ms]: a conjunction
              question's plain question (asked before the witness-instantiation
              route) gets [ms] in place of [questions.seq_plain_first_ms]. Why:
              on a generic fold a conjunction of 11 atoms was left undecided by
              the plain question at its 1 s, then the route's ladder spent 11 s
              building forms without a proof, and the unrewritten question asked
              after it found the countermodel in 0.6 s; a conjunction question
              is mostly refuted, and its model is what drops atoms *)
    }
      (** in each pass of the pre-pass's fixed point, before asking about one
          atom at a time, ask a (clause, head atom) pair once with the
          conjunction of every atom still held as the head (classic Houdini):
          when that question is proved every atom is kept without a question of
          its own; when it is refuted, each atom that the countermodel makes
          [false] (substituted and simplified; an atom the simplifier leaves
          undecided, such as one binding a sequence existentially, is not
          judged) is dropped, and the conjunction of the rest is asked again,
          until a question is proved, undecided, or drops nothing; the atoms
          still held then get the per-atom questions as before. Why: the
          pre-pass asked one question per atom, and with some 250 generated
          atoms over a large clause (an iterator adapter's loop) its 30 s budget
          ran out in the first clause at about 0.8 s a question. An atom false
          in a model of the clause's body under the current candidate is one its
          per-atom question would refute with that same model, so when every
          question decides the fixed point is the one without the switch; an
          unsound countermodel (a weakened question's) can only drop more, and
          the fixed point is reported only after the ordinary check against
          every clause, so the switch can lose an answer and never produce a
          wrong one *)
[@@deriving yojson]

type memo = {
  questions : bool; [@default true]
      (** inside one pre-pass, a question printed exactly as one already decided
          gets the same answer without being asked again (only decided answers
          are kept). Why: in each pass of the fixed point the clauses whose body
          does not apply the unknown, and the step clauses whose hypothesis the
          previous pass left unchanged, ask the same questions again; on a fold
          loop 265 of 365 questions were textual repeats of earlier ones (8 s of
          24 s). The same formula under the same problem has the same validity,
          so the fixed point is the one without the field. *)
  before_simplify : bool; [@default true]
      (** in the pre-pass's fixed point, a question printed exactly as one
          already decided in the same fixed point, before it is simplified, gets
          that answer (and its countermodel) without being simplified or asked.
          The same formula simplifies to the same question, so the answers and
          the fixed point are the ones without the field. Why:
          [questions.memo.questions] looks a question up only after simplifying
          it, which on a fold loop was most of the cost. On by default, being
          exact *)
}
[@@deriving yojson]
(** the in-memory record of answers inside one pre-pass *)

type questions = {
  fork_on_ignore_timeout : bool; [@default false] (* wallclock-ok: a switch adding no budget; the killed copy keeps the question's own *)
      (** inside the pre-pass's window, a question Z3 may ignore its timeout
          on ([Z3interface.may_ignore_timeout]: a quantifier and a sequence
          read anywhere) is asked in a killed copy, as one [may_not_return]
          refuses already is, rather than in this process under Z3's own
          timer. With [fork_forall_exists_min > 0], only such a question whose
          negation has at least that many existential binders inside the
          body of a universal. Answers mean what they meant; a killed
          question is undecided. Why: on a generic [filter]'s diagnostic file
          an in-process question given 5 s (a clause over sequences whose
          negation has 41 integer existentials under 31 universals) stayed in
          Z3 for over 65 s. [false]: as before *)
  fork_forall_exists_min : int; [@default 0]
      (** with [fork_on_ignore_timeout]: [0], every [may_ignore_timeout]
          shape is forked; [n > 0], only one whose negation has at least [n]
          existential binders under a universal (the hang's shape) *)
  weakened_shared_budget : bool; [@default false]
      (** inside the pre-pass's window, the weakened route's successive
          checks ([WeakenedQuery.decide]: the rest, then one killed copy per
          dropped conjunct) share the question's budget instead of taking it
          each, which made [k] dropped conjuncts cost [(k + 1)] budgets
          (30-34 s for a 5 s question). [false]: as before *)
  fallback_remainder : bool; [@default false]
      (** inside the pre-pass's window, the killed copy asked after a
          weakened route that decided nothing, and the sequence-axiom fallback
          after an undecided answer, are given only what is left of the
          question's budget (nothing left: not asked). [false]: each its full
          budget, as before *)
  seq_instantiation : bool; [@default true]
      (** inside the pre-pass (its fixed point and the final check of the fixed
          point), ask a question that binds a sequence existentially -- a
          positive [exists] or a negative [forall] over a variable of sequence
          sort, which an existential candidate atom such as
          [exists t. len t + n = m /\ r(a, t, b)] puts there in a head and in a
          body -- through [SeqInstantiation.decide_clause]: first its
          instantiated forms (each positive sequence existential replaced by a
          term the clause builds, [x0 ++ x1] for a chained pair of applications
          among them, each positive universal skolemised), each of which implies
          the question, so a proof of one ends it as valid; then the pinned
          refuters, whose models are models of the question's own negation; and
          only then the question asked without the switch, whose answer is
          returned as it is. So the switch can only prove valid what was
          otherwise undecided: a question it answers valid is valid, a
          counterexample it returns is one, and it never makes a fixed point
          that is not inductive look like one -- it cannot produce an [unsat],
          since the pre-pass reports only solutions. The witness instantiation
          is the one the zero-unknown verdict uses, with its switches set from
          the coordinator's [zero_unknown] record before the pre-pass (and so
          also for the read-back route afterwards). When off, every question is
          asked as before and those switches are left alone. *)
  mode : question_mode;
      [@default
        Common.Util.config_default question_mode_of_yojson {|["Switch"]|}]
      (** with [questions.seq_instantiation], how a sequence-existential
          question of the pre-pass's fixed point (a conjunction question of
          [questions.drop_by_model] or a per-atom one) is asked, between its two
          searches -- the plain, unrewritten question, which finds a
          countermodel or a proof, and the witness-instantiation route, asked
          for a proof only -- within the question's cap (the pre-pass's
          deadline, narrowed by [questions.seq_question_ms], or by
          [questions.drop_by_model.conjunction_ms] for a conjunction):
          - [Plain_first]: as before this field ([questions.seq_plain_first_ms],
            [questions.drop_by_model.conjunction_plain_first_ms], then the
            route);
          - [Switch]: the plain question for [questions.seq_plain_first_ms] (the
            cap when that is unset), then the route once for the rest of the
            cap;
          - [Dovetail]: the plain question and the route in turn, in slices
            doubling from [questions.mode.start_ms];
          - [Race]: both at once in two forked copies; the first decisive answer
            wins and the other copy is killed. In every mode the first decisive
            answer is taken: a countermodel or a proof from the plain question,
            a proof from the route. The final check is asked as without the
            field. *)
  seq_plain_first_ms : int option; [@default Some 1000]
      (** with [questions.seq_instantiation], a sequence-existential question of
          the pre-pass is first asked as the pre-pass asks every other question
          ([check_clause_nonparam_smt]: the clause's negation, its own forking
          and weakening switches included) under a budget of at most this many
          milliseconds, and goes to the witness instantiation only when that
          answer is neither a proof nor a counterexample. It is the question the
          pre-pass asks without [questions.seq_instantiation], so it decides
          nothing that route would not decide: a proof is an [unsat] of the
          negation and a counterexample a model of it. Why: the instantiation
          builds its forms in OCaml at 0.5-0.9 s a question, so on an input
          whose fixed point asks about a hundred such questions it spends the
          pre-pass's budget before the fixed point is reached, while most of
          those questions are decided by the plain question in milliseconds.
          [None]: the instantiation is asked first, as before *)
  seq_question_ms : int option; [@default Some 2000]
      (** with [questions.seq_instantiation], the witness-instantiation route of
          one sequence-existential question of the pre-pass's fixed point (its
          instantiated forms, its pinned and length-bounded refuters, the
          zero-unknown verdict's ladder, and the unrewritten question asked
          last) is given at most this many milliseconds: the pre-pass's deadline
          is narrowed to that for the question and restored after it, so every
          solver call on the route is given at most what is left, and once it is
          spent no further form is built or asked and the question is answered
          [`Timeout], as a question that ran out of the pre-pass's own budget
          is. A proof found before that is still a proof and a model still a
          counterexample, so the cap can only leave a question undecided, and
          its candidate atom is then dropped; the fixed point is still checked
          against every clause before it is reported. The final check's
          questions are not capped: one cut short there would reject the whole
          fixed point, not one atom, and send the pre-pass into another round.
          Why: the route asks dozens of solver questions of up to 10 s each, and
          on an input whose existential candidates it cannot prove it spent 5-19
          s on each of a handful of questions, so the fixed point ran past the
          pre-pass's budget and nothing was reported, while the questions the
          route did prove were proved within about 2 s. [None]: no cap but the
          pre-pass's own *)
  array_existentials : bool; [@default false]
      (** with [questions.seq_instantiation], a pre-pass question that binds an
          [Int]-indexed array existentially (a positive [exists] or a negative
          [forall]) takes the route a sequence-existential one takes: the plain
          question first under [questions.seq_plain_first_ms], then the witness
          instantiation, whose forms include the pointwise array witnesses. Each
          form implies its question, and a counterexample is still only a model
          of the negation, so the answers mean what the plain route's do. Why:
          the array-plus-length history of an iterator loop is such an
          existential, and the plain question leaves it undecided over arrays.
      *)
  atom_questions_prove_only : bool; [@default true]
      (** with [questions.seq_instantiation], a per-atom question of the
          pre-pass's fixed point that takes the witness-instantiation route
          builds no refuter (neither the pinned nor the length-bounded ones),
          and runs in a forked copy killed at the pre-pass's deadline (narrowed
          by [questions.seq_question_ms] when that is set): its atom is kept
          only when the question is proved, and a refutation drops it exactly as
          an undecided answer does, so a refuter can only cost time, and only
          the proof has to come back. A conjunction question of
          [questions.drop_by_model] and the final check keep their refuters,
          whose models those use. Why: building one length-bounded refuter, or
          the ladder's forms, is not a solver call, so no budget cuts it short,
          and on an iterator adapter's loop two refuter constructions took 6 and
          8.5 s, and one ladder's 10 s, of a fixed point the pre-pass's 30 s
          budget could not then hold *)
  memo : memo; [@default Common.Util.config_default memo_of_yojson "{}"]
  simplify_shared_once : bool; [@default true]
      (** in the pre-pass's fixed point, the disjuncts a clause shares between
          its questions (its pure part and the other atoms, as converted once by
          [questions.shared_conversion]) are simplified once per clause and
          pass, and each question is simplified from those and its own head
          ([Evaluator.simplify_with_leaf_cache]); the question is the one
          simplifying it whole gives, up to bound names. Why: each question is
          the whole clause with the current conjunction substituted, and
          simplifying the shared parts again for every atom was about 29 s of a
          fold loop's pre-pass (a quarter of it in Set.Poly), by a profiler. On
          by default, being exact up to bound names *)
  shared_body_session : bool; [@default true]
      (** in the pre-pass's fixed point, before a clause's question about a
          candidate head is asked, try to decide it against the clause's body
          held in one solver: per clause and pass the body's negation is
          simplified, the conjuncts [Z3interface.may_not_return] refuses are set
          aside, and the rest is converted and asserted once
          ([Z3interface.base_session_set]); each head's negation is then checked
          against it in a scope ([Z3interface.base_session_check]). An [unsat]
          proves the question valid -- the rest is implied by the body's
          negation, so [rest /\ ~head] unsatisfiable makes [body \/ head] valid
          -- and the question is not asked; it is trusted as a proof by the
          goals-only final check, so it stands only past the guards
          [check_sat] applies to its own [unsat] (a question over sequences of
          sequences needs a second procedure's confirmation). A [sat] refutes
          the head only when its model satisfies every conjunct set aside
          ([WeakenedQuery.model_extends]); the atom is then dropped, which can
          cost an answer and never make one wrong. Any other answer leaves the
          question to be asked as before, so the fixed point is the same
          whenever every question decides; what changes is that a valid atom's
          question, which converted and asserted the whole body (tens of
          conjuncts) every time, now converts one head. A head whose negation
          the solver may not return from is never tried here. *)
  shared_body_definitions : bool; [@default true]
      (** [shared_body_session] also under a nonempty defining environment
          ([Z3interface.base_session_create ~definitions:true]): the session
          declares the definitions the body and the head reach, and every
          answer passes the certificate [check_sat]'s native route applies to
          its own. A refutation ([sat]) is accepted only with its background
          model (no value for a defined symbol) and only when, on the WHOLE
          environment and question, either no formula mentions a defined
          symbol and every definition has a solution in every structure (so
          the model extends to all of them), or the known-function certificate
          evaluates the model; that model alone is then handed to the
          set-aside check and to [atom_countermodel_drops]'s judge, and the
          judge drops no atom whose instance mentions a defined symbol. Exact
          relative to the forked question: a refutation accepted here is a
          countermodel of the full question, so it drops only an atom the full
          question refutes. Why: [false] refused every nonempty environment,
          so on a problem with any definition the session
          decided nothing and each atom's question re-asked the shared body in
          a forked copy. Only quantifier-free questions that apply no
          recursive function are asked in such a session; a quantified one
          goes to the ordinary route, where it was decided about 2.6 times
          faster on inputs whose clause bodies are all quantified. *)
  existentials_first : bool; [@default false]
      (** a debug switch: at each clause, ask the questions of the atoms that
          bind a variable existentially (a loop's history, [exists t. r[..t..]
          /\ ..]) before the others' questions, in their order otherwise.
          While an existential's question is asked, every atom after it is
          still in the conjunction, so a frame equation the existential
          needs is in its hypothesis rather than already dropped by an
          earlier question's countermodel or refutation.  The order changes
          which questions are asked, not the fixed point when every question
          is decided.  [false]: the generated order *)
  retry_existential_alone : bool; [@default false]
      (** in the pre-pass's fixed point, an atom that binds a variable
          existentially (a loop's history, [exists t. r[..t..] /\ ..]) whose
          own question at a clause with a single head comes back undecided is
          asked once more with every other such atom left out of the body's
          conjunctions (the atom itself and every atom without an existential
          stay).  Exact: the body occurs only negatively in a single-head
          clause, so a weaker body makes a stronger question, and its proof
          proves the original one; a countermodel of the weaker question
          proves nothing about the original, so a retry that does not prove
          the atom leaves it undecided, as before, with no countermodel kept.
          Why: two existential loop-history atoms in one hypothesis give the
          solver two existential premises and two witness searches, and the
          step question of each was undecided within its budget while the
          same question with the other one absent decided in time; which of
          them was dropped first decided whether the loop invariant was found.
          [false]: no retry *)
  atom_countermodel_drops : bool; [@default true]
      (** in the pre-pass's fixed point, the countermodel that refutes one
          atom's own question is also judged against the atoms of the same
          clause still to be asked in the pass, and every atom it makes false
          ([HoudiniByModel.judge]) is dropped without a question of its own. A
          question answered in a forked copy (with
          [questions.fixed_point_verdict_only] no model comes back) is judged in
          the copy, which sends back only the positions of the refuted atoms; a
          question answered in this process by a plain solver check is judged
          here. Sound for the same reason as [questions.drop_by_model]: within a
          pass the body of a clause's questions is fixed, so a model of
          [body /\ ~a] in which [b] is false is a model of [body /\ ~b], which
          refutes [b]'s own question. The judge is bound to the very formula
          asked (physical identity), so a model of a strengthened or rewritten
          form asked on the way is never read as one of the question. The fixed
          point is unchanged whenever every question decides; what changes is
          how many questions it takes. *)
  reread_after_drops : bool; [@default false]
      (** in the pre-pass's fixed point, when every clause has at most one
          head atom: a clause whose head unknown also occurs in its body
          reads that body again from the atoms still held each time an atom
          of the head unknown has been dropped (by a countermodel of the
          conjunction question, by a countermodel of an atom's question, or
          by an atom's own question), before its next question; and each
          clause reads its body from the atoms held when it starts, not from
          those held when the pass started.  Exact: the body is read from a
          set that contains the largest inductive subset of the candidate
          atoms, which keeps every atom of that subset and lets a
          countermodel drop only atoms outside it, and a pass that drops
          nothing reads one set throughout (the argument written at the
          pass's re-reading after its fact clauses).  Why: a transition
          clause asked 231 atoms one by one, each with the 586 atoms the pass
          started with in its body, after its conjunction questions had
          dropped 354 of them; the pass took 233 s and the next one, reading
          the 232 left, proved them in 7.5 s.  [false]: the body is read at
          the pass's start (and after its fact clauses) only *)
  reread_after_drops_geometric : bool; [@default false]
      (** the re-reading of [reread_after_drops], made only when it has
          halved what the body holds: on (alone or with
          [reread_after_drops]) the pre-pass's fixed point re-reads at the
          same two places, under the same shape condition (every clause has
          at most one head atom), but a clause reads its body again at its
          start only when the held atoms of some unknown of its body have
          fallen to at most half of that unknown's atoms in the set the body
          was last read from, and before a question only when the held atoms
          of its head unknown have fallen to at most half of that count.
          Exact for the reason [reread_after_drops] is: the argument needs
          only that the body is read from some held set containing the
          largest inductive subset of the candidate atoms, and every set this
          reads from is such a set, the last one read as well as a newer one;
          which of them is read changes the questions' cost, never the fixed
          point.  Each re-reading at least halves one unknown's count against
          the set it replaces, so a pass re-reads at most about
          [log2 n + 1] times per unknown of [n] atoms, where
          [reread_after_drops] re-reads once per drop.  Why: re-reading after
          every drop rebuilt a clause's body and restarted the work its
          questions share 34 times in one clause of 114 atoms, taking that
          Houdini run from 6.2 s to 87.4 s, while the one re-reading that
          made a 586-atom body into a 232-atom one is what decided another
          file.  [false]: [reread_after_drops] decides alone *)
  bisect_undecided_conjunction : bool; [@default false]
      (** with [questions.drop_by_model], a conjunction question that comes
          back undecided is split into two halves asked in turn, recursively
          ([HoudiniByModel.run]'s [bisect]), instead of sending every atom it
          held to its own question.  Exact: a proof of a half proves each of
          its atoms' questions, and a countermodel of any half is a model of
          the clause's body that drops only atoms false in it.  At most
          [2n - 1] questions for [n] atoms no countermodel splits.  Why: an
          undecided conjunction of 2956 atoms left its clause to 2956 per-atom
          questions of about 1.2 s each.  [false]: stop at the undecided
          question *)
  drop_by_model : drop_by_model;
      [@default
        Common.Util.config_default drop_by_model_of_yojson
          {|["Drop_by_model", {}]|}]
  merge_universal_heads : bool; [@default true]
      (** with [questions.drop_by_model], the conjunction question's head
          asks the held atoms that are universals over one list of bound
          sorts as one universal ([ByModel.merge_universals]): [forall x. A /\
          forall y. B] is asked as [forall x. (A /\ B[x/y])], skipping an atom
          in which a bound name of the group is free or whose bound names
          repeat.  Exact: the two heads are equivalent over any domains, so a
          proof of one proves the other, and a countermodel of one is a
          countermodel of the other, judged against the original atoms; the
          per-atom questions are unchanged.  Why: the negated conjunction is a
          disjunction of one existential per quantified atom, and the solver
          instantiates every universal of the body with each one's witness;
          with several hundred universal atoms a conjunction question ran out
          of its budget undecided, where a merged head has one existential per
          bound sort list.  [false]: one conjunct per held atom *)
  skip_clause_after_timeout : bool; [@default false]
      (** in each pass of the pre-pass's fixed point, once a question about a
          clause has run out of its budget (a timeout, or a forked copy killed
          at its budget), ask nothing more about that clause in that pass: every
          atom still to be asked there, for any of its head atoms, counts as
          undecided and is dropped, exactly as a spent [budget_ms] drops it, and
          the pass goes on with the next clause. A later pass asks the clause
          again. Dropping atoms can only shrink the fixed point, which is
          reported only after the ordinary check against every clause, so this
          can lose an answer the pre-pass would have found and never produce a
          wrong one; it stops one clause whose questions do not return from
          spending the whole budget *)
  index_pin : index_pin;
      [@default
        Common.Util.config_default index_pin_of_yojson {|["No_index_pin"]|}]
      (** an atom's own question of the pre-pass's fixed point whose
          counterexample question has, as a top-level conjunct, the law
          [forall x. r(x, f(x)) /\ forall i. r(x, i) => i = f(x)] pinning an
          index relation [r] to a function [f], with [r] only ever fully
          applied and neither name bound in it, is equivalent to its pinned
          form, where every [r(a, b)] is [b = f(a)]
          ([Houdini.IndexPin.pinned]); both verdicts of the pinned form are
          read, and its countermodel, which says nothing of [r], judges an
          atom mentioning [r] undecided.  [Pin_after_undecided] asks the
          pinned form only when the question as written is undecided;
          [Pin_first] asks it in place of the question wherever it exists.
          Why: over a free index relation each such question is a model
          search over nested arrays the solver often did not finish in its
          budget: of 393 such questions replayed at 60 s, 43 decided as
          written and 341 in pinned form, each pinned answer within 0.5 s.
          [No_index_pin]: as written *)
  fixed_point_verdict_only : bool; [@default true]
      (** in the pre-pass's fixed point, a question answered satisfiable by a
          forked copy (the questions a solver may not return from are asked in
          one) is not asked again in this process for its model: the fixed point
          reads only whether the clause holds, so the question's answer is the
          copy's, with an empty model. The fixed point and the questions it asks
          are the same whenever the asking again would also have answered
          satisfiable; when it would not have, the atom is dropped either way,
          and only whether the question counts as timed out differs, which
          matters only with [questions.skip_clause_after_timeout]. The final
          check, which builds counterexamples from the models, asks again as
          before. What it saves is that second, in-process question, one per
          atom a forked question refutes. *)
  fork_fresh_context : bool; [@default false]
      (** a question of the pre-pass asked in a killed copy is asked there in a
          Z3 context made for it alone rather than the pooled one. The copy's
          answer is all that comes back, so the pooled context of this process
          is untouched either way. Why: a refutable conjunction question that a
          fresh z3 answers in 0.04-0.1 s, under every replay condition tried,
          was killed at 1 s in the copy *)
  weaken_unreturnable : bool; [@default true]
      (** inside the Houdini pre-pass's window only, ask a question that
          [may_not_return] refuses as [weaken_unreturnable_queries] does (the
          rest first; its [unsat] is the answer, a model of it only when every
          dropped conjunct is shown to hold under it) before it is asked in a
          killed copy. The pre-pass asks one question per (clause, candidate),
          and a loop clause carrying a callee's law as a universal over
          sequences makes each of them such a question: one input lost about
          forty of them, trivial ones such as [len v >= 0] among them, to the
          copy's 5 s kill, and the pre-pass spent its budget before reaching a
          fixed point. The weakened question is implied by the original, so this
          adds answers and never changes one. On by default. *)
  linear_subst : bool; [@default true]
      (** build each question of the pre-pass's fixed point with
          [Logic.Term.subst_rename_on_capture] instead of [Logic.Term.subst],
          and substitute the disjuncts a (clause, head atom) pair shares across
          its candidate atoms once per pass rather than once per atom. The
          question is the same formula up to the names of bound variables
          ([subst_rename_on_capture]'s contract, the clause and the candidate
          lambdas being beta-normal). [subst] reduces an application of an
          n-parameter candidate one argument at a time and renames the whole
          conjunction of candidate atoms at every step, so a question costs
          about n traversals of every candidate it mentions; here it costs one.
          On by default: the questions are the same up to bound names, in the
          same order. It draws fewer fresh names, which moves every later name
          and with it the loop's trajectory, and a pass that finishes sooner can
          ask questions a spent budget would not have; neither changes what is
          sound to report *)
  (* [true], with [questions.linear_subst]: the parts of a pre-pass question
         that every atom asked against one clause shares -- the clause's pure
         part and its other literals, substituted once per pass -- are also
         converted to the first-order form once, and each question's formula is
         assembled from the converted parts and the converted head.  The
         conversion maps a Boolean constant to the same constant and a
         disjunction to the disjunction of the converted disjuncts, so the
         assembled formula is the one converting the whole question gives, and
         it is simplified and asked exactly as before: the same questions in the
         same order.  On by default: converting the whole question again for
         every atom asked against one clause was most of a question's cost
         beside its simplification, and with the shared parts converted once a
         pass reached a given question in a quarter to three fifths of the
         time on the two inputs measured.
         Without [questions.linear_subst], or [false], each question is converted
         whole. *)
  shared_conversion : bool; [@default true]
}
[@@deriving yojson]
(** how the fixed point asks its questions *)

type final_check = {
  goals_only : bool; [@default true]
      (** the final check of the pre-pass's fixed point asks only the clauses
          with no unknown in the head. Why it is sound: the fixed point is
          returned only after a pass that changed nothing, under the very
          candidate it returns, and in such a pass every (clause, head
          application) question was proved valid for every atom held -- an atom
          whose question is refuted, undecided or left unasked is dropped, and a
          drop is a change -- so for every clause with an unknown in its head,
          [body => atom \/ rest] is valid for each atom of the candidate, hence
          for their conjunction, which is the clause. A clause with no head
          application is never asked in the fixed point, so it is still checked.
          A run that keeps an undecided atom ([restricted_keep_undecided],
          [restricted_keep_undecided_forall_exists], [_exists]) breaks the
          premise -- its undecided atom is not dropped -- so after a last pass
          that kept one, every clause is checked, whatever this field says.
          Why: on a generic fold the final check spent 5-16 s re-proving,
          through the instantiation route, a clause the last pass had proved,
          and the pre-pass ran past its budget in one run of three *)
  by_pieces : bool; [@default true]
      (** in the final check of the pre-pass's fixed point, a clause whose
          question came back neither proved nor refuted is asked again by its
          pieces ([PCSatCommon.ClausePieces.of_clause]: the conjuncts of its
          negation normal form, a disjunction distributed within a bound), each
          with the question the check asks of a clause; when every piece is
          proved the clause holds, and otherwise the first answer stands. Exact:
          the clause is the conjunction of its pieces in every model, and only
          proofs are taken from them. Why: the goal clause of an iterator's
          [next] whose head is a conjunction of postconditions is left undecided
          whole while each [body => c] is decided at once; the zero-unknown
          verdict already asks such a clause by its pieces, and the pre-pass's
          fixed point is checked against the clauses before any resolution has
          split them. Asked within what is left of [budget_ms]. *)
  cvc5_arrays_exp_ms : int option; [@default None] (* wallclock-ok: cvc5's budget, as questions.clause_check.cvc5_retry_ms *)
      (** with [by_pieces]: in the final check of the pre-pass's fixed point,
          a piece the native question leaves undecided is asked of cvc5 as a
          validity question within this many milliseconds, with its array
          theory's extended procedure ([--arrays-exp]) whatever the text
          holds, and counts as proved when cvc5 answers [unsat] for its
          negation. Only that [unsat] is read, so the field can only turn an
          undecided piece into a proved one, and the fixed point is still
          reported only when every piece of every checked clause is proved.
          Why: on a Thrust goal part the first piece of the goal clause, a
          sequence index bound, was undecided by Z3 (300 s) and by the
          ordinary cvc5 retry (default options, [unknown] in 1 s), and cvc5
          proved it in 1.6-2.9 s with [--arrays-exp], on both the text that
          retry builds and Z3's own printing. [None]: never asked *)
  cvc5_arrays_exp_first : bool; [@default false]
      (** with [cvc5_arrays_exp_ms]: each piece of the final check is asked of
          cvc5 with [--arrays-exp] first, and of the native question only when
          cvc5 does not prove it. Only cvc5's [unsat] is read, so a piece is
          proved, or not, exactly as before; what changes is the order and
          so the time. Why: on a Thrust goal part whose final check has 40
          pieces, the native question of each piece ran 11-13 s to an
          undecided answer before cvc5 proved it in about 2 s, and the check
          was still open at the 300 s cap after 6 pieces. [false]: native
          first *)
  seq_head_witnesses : bool; [@default false]
      (** in the final check, a clause left undecided because the solver
          answered [unknown] (not one whose question timed out) is asked
          again as up to 16 instances, one question each (and each by its
          pieces under [by_pieces]), until one is proved: in each, one existential over a
          sequence is given one witness -- [t ++ [e]], then [[e]], then [t],
          for the clause's free sequences [t] (a negated premise's universals
          made free) and free terms [e] of the element sort, an [Int]-to-[Int]
          index map bound beside it set to the constant map at the new
          element's position ([seq_head_instances]).  Only a proof is read.
          Why: an iterator's goal [produces(self, [v], ^self)] unfolds to an
          existential over the inner iterator's history whose witness is the
          loop invariant's history extended by [v]; the solver's
          instantiation does not build that term, and a disjunction of all
          the instances in one question stayed undecided.  Sound: each
          instance implies the clause ([phi(w)] implies [exists s. phi(s)], and
          a universal lifted out of a disjunction it does not reach is still
          universal in a validity question).  [false]: no such question *)
  retry_ms : int option; [@default None]
      (** in the final check of the pre-pass's fixed point (the ordinary check
          of the fixed point against every clause), a clause whose question ran
          out of its budget (a timeout, or a forked copy killed at it) is asked
          once more: the same question, the negation of the clause with the
          fixed point substituted, in a forked copy killed after this many
          milliseconds and asked there with no solver timer
          ([PCSatCommon.ForkedQuery.valid_within]). Only its [unsat] is read,
          and the clause then holds; anything else keeps the timeout, so the
          outcome is the one without the field. The retry is not counted against
          [budget_ms], and a clause the check did not reach because that budget
          ran out is not retried. Sound: it can only add a proof that the clause
          is valid, and the fixed point is reported only when every clause was
          so shown. [None]: no retry. Why: on a Rust-derived input the fixed
          point holds the solution's atoms and its final check was decided in 1
          s on one run, while on others one clause's question was killed at the
          5 s cap of a quantified question and the pre-pass reported nothing.
          Off by default *)
  seq_axiom_first : bool; [@default true]
      (** in the pre-pass's final check of its fixed point, ask a clause that
          mentions a sequence first in the sequence-axiom form
          ([Z3interface.with_seq_axiom_fallback], under its process-wide
          budget), and read a proof there as the clause's validity; anything
          else asks the ordinary question as before (with
          [clause_check_seq_axiom_fallback] not asking the axiom form again).
          Why: the fixed point is a large conjunction over sequences, the native
          sequence theory left three of five final questions undecided at their
          whole budget (5-8 s each, killed copies), and the axiom form then
          proved each in about 0.2 s. Sound as the fallback is: an axiom proof
          is a proof. *)
  redo_dropping_kept : bool; [@default true]
      (** when a fixed point whose last pass kept an undecided atom
          ([restricted_keep_undecided], [restricted_keep_undecided_forall_exists],
          [_exists]) fails its final check and its definition check, the same
          round computes the fixed point again, within what is left of its
          budget, with every undecided atom dropped as plain Houdini drops it
          (the clause-conjunct run's questions then asked under their ordinary
          budget, not [clause_conjuncts_question_ms]), and that fixed point's
          final check decides the round.  Sound: the second fixed point is
          Houdini's own -- every atom it keeps was proved inductive relative to
          the others -- so [goals_only] holds of it again.  Why: once the final
          check asks every clause after a pass that kept an atom, the clause
          holding that atom is the very question the pass left undecided, so the
          kept fixed point answered nothing; on a family of Rust iterator inputs
          whose answer had come only from such a run, the run with the undecided
          atoms dropped answered [sat] in 42-269 s.  Acts only where a run keeps
          undecided atoms.  [false]: the round ends with the kept fixed point's
          counterexamples *)
}
[@@deriving yojson]
(** the final check of the fixed point *)

type t = {
  schedule : schedule;
      [@default
        Common.Util.config_default schedule_of_yojson {|["Parallel", {}]|}]
  budget_ms : int option; [@default Some 30000]
      (** a wall-clock budget, in milliseconds, for the whole pre-pass --
          generating its candidates and asking its questions, not the final
          check of its fixed point, which is the ordinary check of a first
          candidate. Each question is given at most what is left of it, and once
          it is spent no further question is asked: every atom not yet confirmed
          counts as undecided and is dropped, which empties the conjunctions, so
          the pre-pass reports that it has nothing to try and the round goes on
          as it would have. A spent budget therefore never changes an answer; it
          only bounds what the pre-pass costs. [None]: no budget beyond each
          question's own. *)
  in_process_budget_ms : int option; [@default None] (* wallclock-ok: the pre-pass has no work budget; it reuses [budget_ms]'s wall-clock reading *)
      (** under [schedule = Parallel _], when the pre-pass's copy is not
          started (the fork does not fit the memory budget, or the process
          cannot fork) and the coordinator runs the copy's pre-pass in the
          process instead: [Some ms] is that run's wall-clock budget, with
          [budget_ms]'s reading (each question gets at most what is left, a
          spent budget drops every atom not yet confirmed).  [None]: the
          copy's own budget ([schedule]'s [budget], so none at all under
          [Unbounded]), as before.
          Contract: the in-process run returns what the copy's pre-pass
          would return under a budget of [ms], so [Some (Sat sol)] only for a
          fixed point that passed the ordinary final check; a spent budget
          gives [None] (the loop goes on as if the pre-pass had found
          nothing) and never changes an answer, only when the loop starts.
          Why: an unbounded copy is bounded by the run's own kill and costs a
          core beside the loop, but the same unbounded pre-pass run in the
          process stops the loop itself; on three Thrust inputs whose copy was
          refused for memory, the in-process fixed point was still open at
          95-185 s of a 300 s run.  Off by default *)
  beside_other_kinds : bool; [@default false]
      (** run the pre-pass also on a problem with an unknown of another kind
          than the ordinary one (a well-founded or a functional unknown), over
          the ordinary unknowns alone, and use its fixed point to strengthen
          the loop's candidates instead of answering with it.  Acts only when
          every clause has at most one head atom and no unknown of another
          kind occurs in a clause body.  Then the fixed point [I] (each
          ordinary unknown's conjunction of the atoms it kept, every one
          proved, none kept undecided) satisfies [body[I] => head[I]] for
          every clause whose head is ordinary, and every later candidate
          [s] is validated as [s /\ I] on the ordinary unknowns ([s] on the
          others).  Sound: what is validated is an ordinary candidate, checked
          against the clauses as they are, so an answer is one the loop could
          give; a counterexample is an instance of a clause, a constraint of
          every solution.  Loses no solution: if [s] is a solution, so is
          [s /\ I] (a body only gains conjuncts; an ordinary head gets [I] from
          [body[I]]; a head of another kind and a goal are as under [s]).
          Under [schedule = Parallel _], the copy that found a non-trivial
          [I] takes the run over (the loop restarts in it with [I]), and in
          the process it is installed before the loop.  [false]: no fixed
          point is computed when any unknown is not ordinary, as before *)
  feedback_counterexamples : bool; [@default false]
      (** when the pre-pass's fixed point is not a solution, add the
          counterexamples of its failed final check to the examples, as the
          counterexamples of a rejected candidate are added. They come from the
          ordinary check ([find_all_counterexamples]) with their derivations
          recorded, so they are sound examples; before the first synthesis they
          go through the phases that follow validation (the labeling and
          resolution) before the synthesizer sees them, and inside the first
          validation they join that round's counterexamples. When off, a fixed
          point that is not a solution leaves nothing behind *)
  declared_first : bool; [@default false]
      (** before the pre-pass proper, run it once over the declared candidate
          atoms alone ([PCSP.Params.candidate_atoms]; nothing generated), and
          answer with that fixed point when it passes its final check; otherwise
          the pre-pass runs as without the switch. The point is an atom set
          already known to be a solution when it is one at all -- the graph
          [PCSP.RecFunGraph] records for each unknown it introduces -- which,
          diluted among the generated atoms, waits behind every question about
          them. Contract: the first run returns only a fixed point that passed
          the ordinary final check, so a [sat] from it is sound exactly as the
          pre-pass's is; when it does not answer, the second run is the pre-pass
          of this configuration as it would have been, with its own budget.
          [false]: one run, generated and declared atoms together *)
  clause_conjuncts_first : bool; [@default false]
      (** with [candidates.clause_conjuncts] positive: the clause-conjunct
          family also offers the quantifier-free top-level conjuncts of a
          clause's conclusion, and every atom of the family only at the
          clause's own application of the unknown, and before the pre-pass proper (and before [declared_first]'s
          run) the pre-pass is run once over the declared atoms and that
          family's atoms alone, answering with that fixed point when it passes
          its final check; otherwise the pre-pass runs as without the switch,
          with its own budget. Why: a loop invariant that is the conjunction of
          the next program point's stated facts, diluted among some 400
          generated atoms, waits behind questions about them that each run to
          their budget. Contract: as [declared_first]. [false]: no such run *)
  goal_witnesses_first : bool; [@default false]
      (** before the pre-pass proper (after [declared_first]'s run, when that
          is on too), run it once over the goal-witness instances alone
          ([candidates.goal_witnesses], at that limit) with the declared atoms,
          no other family, and answer with that fixed point when it passes its
          final check; otherwise the pre-pass runs as without the switch. The
          point is the loop invariant that is the postcondition's existential
          body at the loop's ghost state: offered among several hundred atoms
          of the other families, it waits behind their questions, many of them
          quantified and timing out, and the pre-pass does not reach a fixed
          point. Contract: as [declared_first]'s, the first run returns only a
          fixed point that passed the ordinary final check, so a [sat] from it
          is sound exactly as the pre-pass's is; when it does not answer, the
          second run is the pre-pass of this configuration as it would have
          been, with its own budget. Inert when [candidates.goal_witnesses] is
          [0] or no goal-witness atom is generated. [false]: no such run *)
  goal_witness_run_frame_families : bool; [@default false]
      (** with [goal_witnesses_first]: the restricted run also takes the atoms
          of the [frame], [membership], [exists-membership] and
          [exists-membership-pointwise] families, beside the goal witnesses and
          the declared atoms.  Its contract is unchanged: it answers only with
          a fixed point that passed the final check.  [false]: goal witnesses
          and declared atoms only *)
  clause_conjuncts_run_frame_families : bool; [@default false]
      (** with [clause_conjuncts_first]: the restricted run over the clause
          conjuncts also takes the generated atoms of the [frame] family and
          pointwise existential memberships (those of
          [clause_conjuncts_run_pointwise] when it is positive, otherwise the
          [exists-membership-pointwise] family's), beside the clause
          conjuncts and the declared atoms.  Why: a declared atom always
          enters that run while a generated atom of the same text entered it
          only when it came from the clause-conjunct family, so a loop
          invariant whose missing conjuncts are a final-value equation, a
          closure equation and a pointwise existential was found when those
          three were declared and not when they were generated: generated,
          they were offered only to the goal-witness run, whose questions did
          not decide.  Contract: as [clause_conjuncts_first], the run answers
          only with a fixed point that passed the final check (or the
          definition check), so offering more atoms changes what it can prove,
          never what it accepts; the atoms may also leave more of its
          questions undecided.  Every other run offers what it offers with the
          switch off.  [false]: clause conjuncts and declared atoms only *)
  clause_conjuncts_run_pointwise : int; [@default 0]
      (** with [clause_conjuncts_run_frame_families]: generate at most this
          many pointwise existential memberships per reached sequence and
          element (the limit of [candidates.exists_membership_pointwise]) for
          the clause-conjunct restricted run alone; no other run is offered
          them, so the pre-pass proper and the goal-witness run see what they
          see with this at [0].  [0]: none of its own (the run then takes the
          [exists-membership-pointwise] family, empty at its default limit) *)
  clause_conjuncts_run_reached_history : bool; [@default false]
      (** with [clause_conjuncts_run_pointwise] positive, for an unknown that
          family gives no atom: that run's pointwise existential memberships
          are generated again taking as the history an index of a relation
          every index sort of which the unknown already reaches
          ([HoudiniCandidates.exists_memberships ~reached_history]).  An
          unknown the family already serves is offered what it was: adding
          the reached-history atoms beside its own crowded them out of the
          limit and slowed six fold files from about 10 s to 50-97 s.  Why: an
          unknown that carries a ghost sequence of the items seen so far has a
          term of the history's sort, so the family, which takes as the
          history only the one index sort no reached term has, offered it no
          existential at all, while the same unknown without the ghost
          sequence was offered the existential its loop invariant needs.
          Contract: as [clause_conjuncts_run_frame_families], more atoms
          offered to one run, each kept only when proved; [false]: the family
          as before *)
  clause_conjuncts_run_second_pass : bool; [@default false]
      (** with [clause_conjuncts_run_reached_history], in the raced
          clause-conjunct copy ([clause_conjuncts_raced]): the first run is
          offered exactly what it is with that switch off, and only when it
          ends without a solution and some unknown has reached-history atoms
          is the run made a second time, with them.  Why: offered in the first
          run, those atoms slowed files the run answered without them (a fold
          from about 10 s to 55-84 s), while the file they are for needs
          them.  Contract: as the run's, a solution only from a fixed point
          that passed the final check; the second run has the first one's
          budget again.  [false]: the atoms are offered in the one run *)
  loop_history_one_at_a_time : bool; [@default false]
      (** a debug switch, with [loop_history_first]: make that run once per
          atom of the [exists-membership-pointwise] family, each run holding
          the goal witnesses, the [frame] and [membership] atoms, the declared
          atoms and that one pointwise atom, in the family's order, and answer
          with the first fixed point that passes the final check.  So no
          question's hypothesis holds another pointwise existential.  Each run
          has the pre-pass's budget; [false]: one run over the whole family *)
  loop_history_first : bool; [@default false]
      (** before every other restricted run and the pre-pass proper, run the
          pre-pass once over the declared atoms and the [frame], [membership]
          and [exists-membership-pointwise] families alone, and answer with
          that fixed point when it passes the ordinary final check; otherwise
          go on as without the switch.  A loop invariant that is a frame, an
          invariant of the state the loop holds and its history with what each
          step established is found by such a small set where, offered among
          every family's atoms, the questions about the history come back
          undecided.  Contract as [declared_first]'s: a [sat] from it is sound
          exactly as the pre-pass's is.  [false]: no such run *)
  goal_witnesses_race : bool; [@default false]
      (** with [goal_witnesses_first]: the restricted run is raced in a forked
          copy against the full pre-pass, which starts at once, instead of
          running before it; the first solution answers (the full pre-pass's
          kills the copy; when the full pre-pass ends without one, the copy is
          waited for). Each side answers only with a fixed point that passed
          its checks, so a [sat] is as sound as the pre-pass's. Why: run first,
          the restricted run delayed the full pre-pass by up to several minutes,
          and four files the full pre-pass answers in 67-109 s gave no answer
          at 120 s (one run each). [false]: the restricted run first *)
  definition_check_ms : int option; [@default None] (* wallclock-ok: a whole nested solve, which has no single work budget *)
      (** with [goal_witnesses_first] or [clause_conjuncts_first]: when the restricted run reaches a fixed
          point whose final check comes back undecided (every counterexample
          vacuous: no clause refuted, at least one not decided), check that
          fixed point the way the solver checks a definition -- substitute it
          for every unknown and solve the problem that leaves, which has no
          unknown, through the whole pipeline (preprocessing with its
          resolution and simplification, the zero-unknown verdict and its
          forked validity questions), within this many milliseconds -- and
          answer with the fixed point when that solve answers [sat]. Contract:
          a [sat] of the substituted problem means every constraint holds with
          the fixed point in place of the unknowns, so the fixed point is a
          solution and the answer is as sound as the pipeline's [sat]; any
          other outcome (an [unsat], [unknown], a timeout, an exception) is not
          read, and the run goes on as without the field. Not tried when the
          fixed point leaves an unknown unassigned or when no checker is
          installed (outside the PCSat solver). Why: on a generic [filter]'s
          diagnostic files the restricted fixed point was a solution that the
          pipeline proved in about 10 s, while the pre-pass's final check,
          asking the goal clause unresolved with every atom substituted, left
          it undecided even with a 60 s retry. [None]: never *)
  restricted_question_ms : int option; [@default None] (* wallclock-ok: one question across its routes and solvers, which share no work budget *)
      (** with [goal_witnesses_first]: inside its restricted run, each question
          of the fixed point is given at most this many milliseconds of wall
          clock in all, its routes included (the pre-pass's deadline narrowed
          for the question and restored after it); a question cut short is
          undecided and its atom dropped. Sound as any budget of the pre-pass
          is: the fixed point is checked before it is reported. Why: on a
          generic [filter]'s diagnostic file, questions whose own budget is 5 s
          took 30-34 s each through their successive routes, and one did not
          return in 400 s, so the restricted run reached its fixed point at
          343 s in one run and not at all in another. [None]: each question's
          own budgets only *)
  clause_conjuncts_question_ms : int option; [@default None] (* wallclock-ok: one question across its routes and solvers, which share no work budget *)
      (** with [restricted_keep_undecided]: inside the clause-conjunct
          restricted run, each question of the fixed point is given at most
          this many milliseconds of wall clock in all, its routes included,
          through the pre-pass's deadline narrowed for the question (set for it
          when the run has none) and restored after it; the killed copy asked
          after a weakened route gets only what that route left, and the routes
          that can only prove the question (the sequence-axiom fallback, the
          witness-instantiation route of an atom question) are not taken. In
          that run a proved atom and an undecided one are both kept, so only a
          refutation changes the fixed point, and a question cut short is
          undecided. Contract: the fixed point is reported only through its
          final check (or [definition_check_ms]'s check), which asks every
          clause after a pass that kept an undecided atom rather than only the
          goal clauses of [final_check.goals_only], so the field can cost
          an answer -- a refutation slower than the cap is lost, the atom is
          kept and the final check fails -- and never make one wrong. Why: in
          that run, on Thrust's univariant_biased goal parts, undecided
          quantified questions took 6-15 s each and most of the run's time,
          while its refutations took a median of 0.1-1.1 s; with the cap alone
          the routes run one after another each on its own budget, so a 3 s
          cap still cost about 5 s a question. [None]: each question's own
          budgets only *)
  clause_conjuncts_last : bool; [@default false]
      (** with [clause_conjuncts_first]: the restricted run over the clause
          conjuncts is made after the other runs (the declared-first, the
          goal-witnesses-first and the pre-pass proper) instead of before
          them, and only when they did not answer; its outcome replaces theirs
          only when it is a solution. Why: before them, its budget delayed
          the pre-pass proper on inputs that pre-pass answers near the time
          limit. Contract: as [clause_conjuncts_first]. [false]: before *)
  clause_conjuncts_raced : bool; [@default false]
      (** with [clause_conjuncts_first] under the [Parallel] schedule: the
          restricted run over the clause conjuncts is made in a forked copy of
          its own, raced beside the pre-pass copy (and the loop), instead of
          before the pre-pass proper inside the pre-pass copy; the pre-pass
          copy then runs as without [clause_conjuncts_first]. The restricted
          copy answers only with a fixed point that passed the final check (or
          [definition_check_ms]'s check) and otherwise ends without effect.
          Why: run before the pre-pass proper, it delayed answers that pre-pass
          gives near the time limit (about nine Thrust inputs at 120 s), and
          run after it, it was never reached where that pre-pass does not end.
          Costs one more core while it runs. [false]: in the pre-pass copy *)
  clause_conjuncts_restricted_only : bool; [@default false]
      (** with [candidates.clause_conjuncts] positive: the family's atoms are
          offered only in the restricted run of [clause_conjuncts_first], not
          in the pre-pass proper, which then offers exactly the atoms it offers
          with the family off. [false]: in both *)
  restricted_cvc5_retry_ms : int option; [@default None] (* wallclock-ok: cvc5's budget, as questions.clause_check.cvc5_retry_ms *)
      (** in a restricted run ([clause_conjuncts_first], [goal_witnesses_first])
          only: a per-atom question the native solver leaves undecided is asked
          of cvc5 as a validity question within this many milliseconds, and the
          atom is kept when cvc5 proves it. Only a proof is read, so a decided
          answer never changes and an unproved atom is dropped as before. Why:
          the restricted run's atom questions over nested sequences and
          uninterpreted index relations came back undecided at the quantified
          budget and each drop lost a conjunct of the solution. [None]: never *)
  restricted_keep_undecided : bool; [@default false]
      (** in the restricted run of [clause_conjuncts_first] only (not in
          [goal_witnesses_first]'s, where kept atoms cost an answer): an atom whose question is left undecided
          stays in the conjunction (provisionally) instead of being dropped; a
          refuted atom is dropped as always. The fixed point is then reported
          only through the ordinary final check or, when that is undecided,
          [definition_check_ms]'s check of the substituted problem, so an atom
          kept unproved can cost the run its answer but never make one wrong.
          Checks resting on the premise this field breaks ("the last pass
          proved every head question for every atom held"): the final check's
          shortcut [final_check.goals_only], which asks only the goal clauses
          on that premise; the pass records that it kept an undecided atom and
          the final check then asks every clause. Without that record the
          shortcut accepted a non-inductive fixed point and a run answered
          [sat] on unsatisfiable inputs. A new reader that skips work because
          the fixed point "was proved" must check the same record.
          [false]: an undecided atom is dropped *)
  restricted_keep_undecided_exists : bool; [@default false]
      (** as [restricted_keep_undecided_forall_exists], for an atom with an
          existential binder anywhere, at its top included (a loop's history
          [exists t. produces(e, t, s) /\ forall i. q(t[i])]).  As there, a
          kept atom can cost the run its answer and never make one wrong,
          through the same record that turns off [final_check.goals_only]'s
          shortcut after a pass that kept one, as for
          [restricted_keep_undecided].  [false]: only the
          universal-existential shape is kept *)
  restricted_keep_undecided_forall_exists : bool; [@default false]
      (** in the restricted run of [goal_witnesses_first] only: an atom whose
          own question is left undecided stays in the conjunction
          (provisionally) when the atom has an existential under a universal
          (a completeness conjunct such as [forall k. bs[k] -> exists j.
          idx[j] = k]); any other undecided atom is dropped as without the
          field, and a refuted atom always is. The fixed point is reported
          only through the ordinary final check or [definition_check_ms]'s
          check of the substituted problem, so a kept atom can cost the run
          its answer but never make one wrong; that holds only because a pass
          that kept one turns off [final_check.goals_only]'s shortcut, whose
          premise (every head question proved) the kept atom breaks, as for
          [restricted_keep_undecided]. When the ordinary final check
          does not pass and some atom was kept undecided, the definition check
          is asked first of the fixed point without those atoms and then, if
          that is not proved, of the whole fixed point: a definition that
          holds a completeness conjunct the solver could not decide can be
          beyond that check where the same definition without it is proved in
          seconds (on the filter given_but_produces diagnostic file, the known
          solution was proved in 10-11 s and the solution plus the two
          completeness conjuncts not in 120 s, two runs each). Why: the inductive step of such
          a conjunct needs the hypothesis instantiated at the existential's
          witness, which the solver does not find within the quantified
          budget, so the atom is dropped and the fixed point misses a conjunct
          of the solution; keeping every undecided atom there instead kept
          wrong ones too and cost another input its answer. [false]: dropped *)
  candidates : candidates;
      [@default Common.Util.config_default candidates_of_yojson "{}"]
  quotas : quotas; [@default Common.Util.config_default quotas_of_yojson "{}"]
  questions : questions;
      [@default Common.Util.config_default questions_of_yojson "{}"]
  final_check : final_check;
      [@default Common.Util.config_default final_check_of_yojson "{}"]
}
[@@deriving yojson]

(** The value each of the pre-pass's former flat switches takes under a
    configuration. A variant above folds a switch and the parameters read only
    under it into one choice; the pre-pass reads booleans and options, and these
    functions unfold the choice. Contract: under every choice each function
    returns the value the code reads, and where the choice makes a parameter
    inert (its mechanism is off) it returns that parameter's default, which no
    reader looks at: its readers are reached only under the constructor that
    carries it. *)
module Switch = struct
  (* the pre-pass runs before the first synthesis, eagerly, lazily or in a
     forked copy *)
  let before_synthesis h =
    match h.schedule with
    | Before_synthesis _ | Parallel _ -> true
    | Off | In_first_validation -> false

  (* the pre-pass runs inside the first validation (when it has not run
     before); never under [Parallel] *)
  let declared_atoms h =
    match h.schedule with
    | In_first_validation -> true
    | Before_synthesis { in_first_validation; _ } -> in_first_validation
    | Off | Parallel _ -> false

  (* the old switch, read only with [before_synthesis]: its default [true]
     where the schedule does not run the pre-pass before synthesis *)
  let in_parallel h =
    match h.schedule with
    | Parallel _ -> true
    | Before_synthesis _ -> false
    | Off | In_first_validation -> true

  let after_ms h =
    match h.schedule with
    | Before_synthesis { after_ms; _ } -> after_ms
    | _ -> None

  (* the copy's budget: [None] with [parallel_unbounded] *)
  let parallel_unbounded h =
    match h.schedule with
    | Parallel { budget = Unbounded } -> true
    | Parallel { budget = Bounded _ } -> false
    | Off | In_first_validation | Before_synthesis _ -> true

  let parallel_budget_ms h =
    match h.schedule with
    | Parallel { budget = Bounded { budget_ms } } -> budget_ms
    | _ -> None

  let drop_by_model h =
    match h.questions.drop_by_model with
    | Drop_by_model _ -> true
    | No_drop_by_model -> false

  let drop_by_model_solver_ms h =
    match h.questions.drop_by_model with
    | Drop_by_model r -> r.solver_ms
    | No_drop_by_model -> None

  let drop_by_model_quantified_aside h =
    match h.questions.drop_by_model with
    | Drop_by_model r -> r.quantified_aside
    | No_drop_by_model -> false

  let drop_by_model_batch_ms h =
    match h.questions.drop_by_model with
    | Drop_by_model r -> r.batch_ms
    | No_drop_by_model -> None

  let drop_by_model_conjunction_ms h =
    match h.questions.drop_by_model with
    | Drop_by_model r -> r.conjunction_ms
    | No_drop_by_model -> Some 6000

  let conjunction_plain_first_ms h =
    match h.questions.drop_by_model with
    | Drop_by_model r -> r.conjunction_plain_first_ms
    | No_drop_by_model -> None

  let inclusions_second_round h =
    match h.candidates.inclusions.second_round with
    | Second_round _ -> true
    | No_second_round -> false

  let inclusion_round_budget_ms h =
    match h.candidates.inclusions.second_round with
    | Second_round { budget_ms } -> budget_ms
    | No_second_round -> None

  (* the constructors from the former flat values (the legacy translation's
     mapping, for a caller that states the switches one by one): each gives
     the choice the old fields denote, dropping the values the old code did
     not read under the others *)
  let schedule_of ~before_synthesis ~in_parallel ~declared_atoms ~after_ms
      ~parallel_unbounded ~parallel_budget_ms =
    if not before_synthesis then
      if declared_atoms then In_first_validation else Off
    else if in_parallel then
      Parallel
        {
          budget =
            (if parallel_unbounded then Unbounded
             else Bounded { budget_ms = parallel_budget_ms });
        }
    else Before_synthesis { after_ms; in_first_validation = declared_atoms }

  let drop_by_model_of ~on ~solver_ms ~quantified_aside ~batch_ms
      ~conjunction_ms ~conjunction_plain_first_ms =
    if on then
      Drop_by_model
        {
          solver_ms;
          quantified_aside;
          batch_ms;
          conjunction_ms;
          conjunction_plain_first_ms;
        }
    else No_drop_by_model

  let second_round_of ~on ~budget_ms =
    if on then Second_round { budget_ms } else No_second_round
end
