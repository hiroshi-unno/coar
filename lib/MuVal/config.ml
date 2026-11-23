open Core
open Common.Util

type mode =
  | Auto
  | Prove
  | Disprove
  | Parallel of { number_of_pairs : int; [@default 1] }
      (** [number_of_pairs] primal/dual pairs run in parallel domains, no
          information exchanged *)
  | ParallelExc
      (** one primal and one dual run, exchanging learned partial solutions *)
[@@deriving yojson]

(* [dual_witness_refutation]: with [Witness_refutation], in the primal-dual
   exchange every candidate solution the dual sends is read for the values of
   its witness unknowns: an [FN] unknown of the dual whose candidate is a
   constant gives that constant to the binder it skolemises.  The primal
   problem then has every universally read binder replaced by the
   conjunction of its body over a finite value list -- the candidate's
   constant alone for a binder of the query or of a nullary predicate (the
   program's inputs), the constant (if any) and [choice_values] for any
   other integer binder, both truth values for a Boolean one -- and that
   weakened problem is decided by the ground solve with [atom_budget] atoms
   and at most [max_combos] value combinations per binder.  A false
   weakened query refutes the primal: each replacement is implied by the
   binder it replaces and the fixpoints are monotone in their bodies, so
   the answer is [invalid] whatever values were chosen; anything else says
   nothing and the run goes on.  One attempt per distinct set of constants.
   Off by default: it changes which inputs are answered, not what an answer
   means.

   With [Seed_primal_labeling] nothing is decided here: the same constants
   are sent to the primal's constraint solver as seeds (one message per
   distinct set of constants), which holds as examples the ground instances
   of its own clauses that a seeded unfolding from its fact clauses reaches
   -- a variable named after a seeded binder at the binder's constants, every
   other integer variable no premise equation fixes at [choice_values], at
   most [atom_budget] atoms and [max_combos] valuations per matching.  An
   answer, if any, is that solver's own [unsat] from its examples; the seeds
   only choose which instances it holds, so the answer means what any
   primal [invalid] means.  Off by default, and when off no seed is computed,
   sent or read.  [seed_scope] says which of the receiver's phases read the
   instances, [seed_keep] which instances it holds (see both). *)

(* Which phases of the primal's constraint solver read the instances the
   seeds chose.  [Labeling_and_synthesis]: they are ordinary examples, read
   by every phase, template synthesis included.  [Labeling_only]: they, and
   every example derived from them, are held in the example set that
   resolution and labeling read -- so the labeling's refutation, which is
   the only way the seeds can lead to an answer, is unchanged -- but are not
   among the examples template synthesis must satisfy.  Both are sound for
   the same reason: every instance is an instance of one of the receiver's
   own clauses, so a refuted example set refutes the clause set whichever
   phase reads it, and a candidate synthesised without them is still checked
   against the clauses by validation.  [Labeling_only] exists because a few
   thousand consistent instances along a seeded chain constrain every
   synthesis question without helping it. *)
type seed_scope = Labeling_and_synthesis | Labeling_only
[@@deriving yojson]

(* Which of the instances a seed message chose the primal's constraint solver
   holds.  [All_instances]: every one.  [Refutation_cone]: only those a
   labeling refutation of the message's own instances can use -- an instance
   with an atom that occurs with one polarity only and can take that polarity
   freely (an ordinary unknown's atom; a well-founded or parity unknown's atom
   asserted false, or asserted true on an edge no cycle of its family's ground
   graph passes through) is dropped, repeatedly.  The kept set is refuted
   exactly when the message's whole set is: a termination lasso keeps its cycle
   and the stem that forces it, and a chain that closes no cycle is dropped
   whole.  Sound either way, since dropping examples can only lose
   refutations; a refutation that also needs examples held from elsewhere can
   be lost.  It exists because thousands of seeded chain instances that close
   no cycle cost the labeling's propagation and resolution without being able
   to refute anything. *)
type seed_keep = All_instances | Refutation_cone [@@deriving yojson]

type dual_witness_refutation =
  | No_witness_refutation
  | Witness_refutation of {
      atom_budget : int; [@default 20000]
      max_combos : int; [@default 64]
      choice_values : int list; [@default [ 0 ]]
    }
  | Seed_primal_labeling of {
      atom_budget : int; [@default 20000]
      max_combos : int; [@default 64]
      choice_values : int list; [@default [ 0 ]]
      seed_scope : seed_scope; [@default Labeling_and_synthesis]
      seed_keep : seed_keep; [@default All_instances]
      stop_after_fruitless : int option; [@default None]
          (** [Some k]: once [k] consecutive seed messages of one solve kept
              no instance (their unfolding stopped at its budget and was
              declined, or [seed_keep] dropped every instance), the receiver
              unfolds no later message of that solve; a message that keeps
              an instance resets the count.  Sound for any [k]: it only
              holds fewer instances.  Why: on inputs whose seeded chains
              never close (a counter loop), every message ran its unfolding
              to the instance budget and was then declined, 0.5-3.6 s each,
              and the primal's validation spent nearly the whole run on them
              (a valid answer in 0.5 s without seeds took 39-47 s).  [None]:
              every message is unfolded *)
    }
[@@deriving yojson]

(* Vocabulary refinement of a safety problem (see [VarRefine]).  With
   [Shared_and_main_first] the problem is first solved restricted to the
   variables that belong to no thread other than main (by the concurrent
   encodings' naming, [t<k>_*] with [k >= 1] are thread [k]'s); a YES of a
   restricted problem is a YES; a NO is checked along its counterexample's
   shape on the full problem, and either answered (a replayed path) or
   answered by adding the variables of the check's unsat core and solving
   again.  When the check cannot decide, the full problem is solved.  A
   problem that is not a safety problem, or has no parameter of a thread
   other than main, is solved exactly as with [No_var_refinement]: nothing
   runs before it.
   [Nothing_first] is the same loop started from no variable at all: the
   invariant may then read only what the predicate names carry (in the
   partial encodings, main's position and every thread's status). *)
type var_refinement = No_var_refinement | Shared_and_main_first | Nothing_first
[@@deriving yojson]

(* What a caller's template tier table (a tier per argument position of a
   predicate, lower to be read first; see [TemplateTiers]) does.
   [Ignore_template_tiers]: nothing, the run is the one without a table.
   [Received_template_tiers]: the table is carried to the constraint solver,
   whose first candidate solutions for a predicate read only its arguments of
   the lowest tier, one more tier becoming readable at every failed or
   unproductive synthesis round, until every argument is.
   [Thread_name_template_tiers]: the same, and when no table is received one
   is made from the parameter names of the problem by the rule of the LLVM
   frontend's concurrent encodings (tier 0 the shared variables and main's,
   1 another thread's position [t<k>_pc], 2 that thread's other locals
   [t<k>_*], [k >= 1]); a measurement aid for inputs read from files. *)
type template_tiers =
  | Ignore_template_tiers
  | Received_template_tiers
  | Thread_name_template_tiers
[@@deriving yojson]

(* A bounded search for a violation path before anything else is run.  With
   [Path_search_first], a safety problem (greatest fixpoints and universal
   binders only) is first unfolded from its query, deeper and deeper, and each
   unfolding asked for a violation: as a path when no body needs two
   applications false at once (the question is then linear in the depth), as
   a tree otherwise (a callee's summary is a second application).  A path
   found is replayed by ground evaluation and answered as a NO, which is
   therefore exact.  Nothing found, or any other problem: the problem is
   solved as it would have been.  The search is stopped after [budget_s]
   seconds (it runs in a forked copy, killed then), and one depth's question
   gets [question_s] seconds.
   Why: a violation a few dozen steps long is a satisfiable formula, found in
   seconds, while the dual's proof of the same violation needs a constraint
   solution that describes every state on the way, and on many programs none
   is found (of 31 small no-overflow violations the solver had not found in
   60 s, the search answered 7, in 1 to 29 s). *)
type path_search =
  | No_path_search
  | Path_search_first of { budget_s : int; question_s : int [@default 10] }
[@@deriving yojson]

(* A search for a lasso raced beside the primal and the dual (mode
   [ParallelExc]) on a termination problem (least fixpoints, universal
   binders only).  [Lasso_path_race]: one more task runs the linear
   (bounded-model-checking) lasso search of the certificate step, from the
   query, at depths 1, 2, 4, ... up to its largest question; a lasso it
   finds is replayed by ground evaluation on the problem the race solves and
   then answers NO, so the answer is exact, and the race ends as when the
   dual decides.  A search that ends without a lasso leaves the run to the
   other tasks.  It has no time budget: it ends at its last depth or at its
   largest question, or with the race.
   Why: a non-terminating program whose infinite run repeats a state after a
   short stem (a flag set once, after which a loop adds and subtracts zero)
   has a lasso a satisfiable query of a few dozen steps finds, while the
   dual's proof needs a recurrent set its templates can state; over
   wrapping bit-vector words [count > 0] alone takes two template atoms,
   and the dual's synthesis of such a set may not finish within a run.
   [Lasso_path_first]: the same search, but run once before the race and
   not beside it, asking only the depths up to [max_depth] (a fixed bound
   on the question's size, not a time budget); a lasso answers NO, and
   otherwise the race runs as without it, on no extra core. *)
type lasso_race =
  | No_lasso_race
  | Lasso_path_race
  | Lasso_path_first of { max_depth : int [@default 16] }
[@@deriving yojson]

(* Which unfolding depths the searches behind a witness ask: the violation
   path of a refutation or a ground or dual answer, the lasso of a
   non-termination answer, and the stem of a recurrent set.  Each search asks
   depths 1, 2, ..., 8, then doubles, and stops at the first depth whose
   unfolding is too large.  [Doubling_depths]: exactly that.
   [Skipped_depths_too]: a too-large depth reached by a doubling does not end
   the search; the depths the doubling skipped are asked one at a time until
   one of them is too large as well.
   Why: a path just past a power of two is otherwise never asked for -- a
   refutation tree at depth 9 of a heap program whose depth-16 unfolding is
   too large -- and a witness whose path is lost is no witness.  The verdict
   is never changed: these searches run only after it is decided. *)
type witness_depths = Doubling_depths | Skipped_depths_too
[@@deriving yojson]

(* Partial solutions sent between the primal and the dual run (mode
   [ParallelExc]).  With [Random_examples], the search for partial solutions of
   each predicate of nonzero arity is also given [size] random positive
   examples of it, whose arguments are random terms bounded by [bound]. *)
type extra_partial_sols =
  | No_extra
  | Random_examples of { bound : int; [@default 200] size : int; [@default 0] }
[@@deriving yojson]

(** which variables a fresh unknown of [name_multiplied_parts] takes *)
type name_args =
  | All_free_args
      (** every free variable of the named disjunct and every Boolean
          universal of its clause *)
  | Shared_args
      (** only those the disjunct shares with the other disjuncts of its
          clause: a variable free in it alone is quantified inside the
          definition, which keeps satisfiability both ways
          ([forall y. (A \/ c)] is [A \/ forall y. c] when [y] is not free in
          [A]).  Why: in a transition system's path-composed clauses every
          deeper step's choice variables are free in each enclosing step's
          disjunct, and passing them all gave fresh unknowns of thousands of
          arguments *)
[@@deriving yojson]

(** which disjuncts [name_multiplied_parts] names *)
type name_rule =
  | Fewest_to_bound
      (** the disjuncts of a disjunction over the bound, largest first, until
          the product of the rest is within it *)
  | Gaining_parts
      (** the same, but a disjunct only where naming it shortens the clausal
          form: beside other disjuncts giving [p] clauses, a disjunct of [c]
          clauses is named only when [(p - 1) * (c - 1) > 1]; where no naming
          does, the largest disjunct is distributed over the others as the
          plain clausal form does, and a clause in which nothing is named is
          left as reduced.  One rule for both sides.  Why: on the proving
          side a clause [U(xs) => /\_i (guard_i => successor_i)] has one
          clause beside the conjunction, so naming it saves nothing, and the
          fresh unknown it made stood between the invariant and every
          obligation, turning a two-round refutation into one that did not
          converge *)
[@@deriving yojson]

(** which sides' reductions [name_multiplied_parts] applies to *)
type name_sides =
  | Both_sides
  | Dual_only
      (** only the dual's: the query's negation, whose reduction turns a
          transition system's branching into a disjunction of conjunctions *)
  | Primal_only  (** only the primal's (both primals, with an AD primal) *)
[@@deriving yojson]

(** how a reduction's disjunctions of guarded conjunctions are left *)
type guarded_disjunctions =
  | As_reduced  (** as the reduction writes them *)
  | Factor_exclusive_guards
      (** each group of disjuncts [P_i /\ Y_i] whose pure parts [P_i] are
          pairwise exclusive (a literal of one is syntactically the negation
          of a literal of another, after simplification and normalisation)
          becomes [(P_1 \/ ... \/ P_k) /\ (not P_1 \/ Y_1) /\ ... /\
          (not P_k \/ Y_k)]: equivalent at every valuation, in every model,
          over the same atoms and with no fresh unknown, and its clausal form
          is the sum of the branches' instead of their product.  Why: the
          dual of a transition system's muCLP is at each location a
          disjunction over its outgoing transitions of [guard /\ successor],
          and its distributed clausal form ran to about 2 x 10^10 clauses on
          one 425-location system *)
  | Merge_witnesses_and_factor
      (** before [Factor_exclusive_guards], the copies of one functional
          unknown's witness in a clause, each bound by its own variable, are
          given one variable where the unknown occurs only negatively in the
          problem: equisatisfiable (a functional unknown applied only
          negatively may be read single-valued, and then the copies denote one
          value), but not the same problem.  Why: a transition system's dual
          gives each path through a choice its own copy of the choice's
          witness, so the branches testing it ([x >= 0] on one path, [x' < 0]
          on another) test independent variables, no guard excludes another,
          and the clausal form is their product; with the witnesses shared
          ([qelim.share_witnesses]) and one variable, the guards exclude one
          another and the factoring makes it a sum *)
[@@deriving yojson]

(* Whether the certificate behind a verdict is written after the verdict line
   (the format is [Certificate]'s): never, written as read off the solution,
   or written after Z3 has checked that the invariants form an inductive
   assignment of the problem received (a failed or undecided check withholds
   every invariant and says why).  Writing one makes the side that answers
   keep its solution and the ranking certificates of its well-founded
   unknowns; the verdict, and the questions asked before it, are the same. *)
type print_certificates =
  | No_certificates
  | Unchecked_certificates
  | Checked_certificates
[@@deriving yojson]

(* Where a violation path of an invalid verdict may come from, when
   [print_certificates] asks for the certificate.  Every path is replayed on
   the received problem by ground evaluation before it is written, whatever
   its source, so the choice is about how often a path is found, never about
   whether a written one is right.  [Refutation_only]: only a verdict the
   primal's refutation decided gets a path (the refutation guides the
   search).  [Refutation_and_ground]: also a verdict the ground decision
   ([ground_query_solve]) gave, by the same search without guidance.
   [Refutation_ground_and_dual]: also a verdict the dual (the negated query)
   decided, whose solution says that an error is reached but not how, by the
   same unguided search on the received problem. *)
type violation_sources =
  | Refutation_only
  | Refutation_and_ground
  | Refutation_ground_and_dual
[@@deriving yojson]

(* Whether the certificate of an invalid verdict names the error event
   reached, when [print_certificates] asks for the certificate and the
   received problem has error-event predicates (nullary, named
   [Error_event_<label>__<n>], body [false]: a front end's encoding of one
   occurrence of one kind of error).  [No_error_reached]: nothing is added.
   [Error_reached_read]: one line names the event, with where it was read
   from: the last step of the replayed path (exact), the refutation tree of
   the ground decision (exact), or the atoms the primal's refutation mentions
   (a hint, not checked); nothing when none of them names one.  The verdict
   is the same either way. *)
type error_reached = No_error_reached | Error_reached_read
[@@deriving yojson]

type t = {
  frontend : Common.FrontendConfig.t; [@default Common.FrontendConfig.default]
      (** how the input is read before this backend solves it (T2 blocks,
          C nondeterministic values, the [?Omega], [ltsrel], BTOR2 witness
          and LLVM IR frontends); the driver reads it, the solver does not *)
  verbose : bool; [@default false]
  output_iteration : bool; [@default true]
  output_yes_no : bool; [@default false]
  output_reduction_stats : bool; [@default false]
      (** print to stderr, for every reduction of a muCLP to a pfwCSP, one line
          counting the parity families, parity relations, ranked predicates,
          ranking functions (a ranked predicate holds one per component of its
          family, each a template that may grow pieces and lexicographic levels)
          and those ranking functions' arguments, summed, and the strongly
          connected components and alternation depth of the problem reduced;
          with [ParallelExc], also one line naming the task whose result ends
          the run *)
  wp_share_choice : bool; [@default true]
      (** when a transition system is converted to a muCLP, whether a choice
          whose postcondition is large keeps that postcondition shared between
          its branches (an equivalent, not identical, muCLP whose size no longer
          doubles per choice) instead of copying it into each branch; the
          environment variable [COAR_WP_SHARE_CHOICE] overrides it for
          debugging ([0] off, any other value on) *)
  wp_share_choice_min_size : int; [@default 256]
      (** the size above which a choice is shared: a choice is shared only
          when its postcondition has more than this many formula nodes; read
          only when [wp_share_choice] is on *)
  lts_cut_point_choice : LTS.Problem.cut_point_choice;
      [@default LTS.Problem.Graph_order]
      (** which of the location sets that meet every cycle of a transition
          system's control-flow graph its termination encoding takes as the
          least-fixpoint (ranked) locations: [Graph_order] breaks the ties of
          the greedy choice by the graph's hash order (so by the location
          names), [Loop_heads] by the loop structure (the back-edge targets of
          a depth-first search from the start, independent of the names).
          Every such set gives an encoding with the same solution, so this
          moves which ranking functions are searched for, never a verdict *)
  lts_finite_control : bool; [@default true]
      (** with [-p ltsterm] and [-p ltsnterm], move each integer variable
          that only ever holds constants (assigned only numerals and such
          variables) and that a guard depends on into the control location
          before the termination encoding ([LTS.Problem.finite_control_split]):
          a loop whose control cycles through finitely many values then
          becomes a cycle of locations, and a ranking argument over the period
          becomes one over a single passage.  The split automaton has the same
          runs, so this moves what is searched for, never a verdict.  It fires
          only where a guard reads such a variable.  Its known cost: a split
          that leaves an outer loop no cycle of its own (every outer pass then
          crosses the inner loop's head), so that the outer ranking must be
          found there, lexicographically with the inner one *)
  lts_scc_precheck : bool; [@default true]
      (** with [-p ltsterm] on a transition system that names no error
          location, first decide the nontrivial strongly connected
          components of its control graph on their own, from every location
          of a component and every state ([LTS.Problem.scc_restriction]), in
          a forked copy limited to [lts_scc_precheck_limit] seconds; if they
          terminate, answer [YES] (every infinite run ends up inside one
          component), and otherwise solve the whole system as without this
          option.  It can only add [YES] answers, at the cost of
          up to the limit on the inputs where it does not answer *)
  lts_scc_precheck_limit : float; [@default 10.]
      (** the wall-clock limit, in seconds, of [lts_scc_precheck]'s copy;
          read only when that is on *)
  lts_explicit_states : int; [@default 1_000_000]
      (** with [-p ltsterm] on a transition system whose data is only ever
          compared with constants (assignments of numerals, copies and
          nondeterministic values, unsized or of a C type's range; guards of
          equalities of a variable with a numeral; no error location), decide
          termination first by a
          depth-first search over its configurations with every value read
          as one of the system's numerals or one value outside them
          ([LTS.ExplicitSearch.decide]): exact on that shape, so it answers
          [YES] or [NO] as the system is; past this many configurations it
          answers nothing and the system is solved as without it.  0 turns
          it off.  Not asked when a certificate is to be printed *)
  automaton : LTS.Problem.automaton; [@default LTS.Problem.default_automaton]
      (** how [-p ltsmucal] reduces a linear-time property ([(ltl ...)],
          or [(automaton ... accepts)] with a nondeterministic automaton) to
          a product with an automaton: [route = Existential_negation] (the
          default) takes a nondeterministic Buechi automaton of the negation
          and decides that no run of the product is accepted,
          [Universal_deterministic] a deterministic parity automaton of the
          property and decides that every run is; both are exact
          ([LTS.Problem.automaton_route]), and an LTL formula Spot gives no
          deterministic complete automaton of takes the existential route,
          with a line on standard error *)
  t2_integers : Ast.IntegerReading.t; [@default Ast.IntegerReading.Mathematical]
      (** how a T2 file's integer variables and arithmetic are read
          ([-p ltssafe], [ltsnsafe], [ltsterm], [ltsnterm], [ltsbuchi],
          [ltsexbuchi], [ltsterminter]): [Mathematical] as integers with no
          wrap-around, [Bit_vector d] as bit-vectors of the width a [TYPE]
          line states and of [d.default_width] (signedness
          [d.default_signed]) where it states none; in JSON [["Bit_vector",
          {}]] for 32 bits, signed.  Read by the reader, before any solving *)
  t2_division : LTS.Problem.division; [@default LTS.Problem.Exact]
      (** how a T2 file with a [BUCHI] line (the dialect of LTL-VerP,
          Chatterjee et al., FM 2024) reads [/]: [Exact] as exact division by
          a constant over integer variables (guards scaled by the
          denominators, an assignment of a non-integer value has no
          successor), [Truncate] as T2's truncating integer division,
          [Refuse] refuses such a file when it divides.  A T2 file without a
          [BUCHI] line always truncates.  Read by the reader, before any
          solving *)
  temporal_semantics : LTS.TemporalSemantics.t;
      [@default LTS.TemporalSemantics.default]
      (** the reading of a temporal property of a program, one field per
          semantic question ([LTS.TemporalSemantics] defines each field and
          its values): read by the C frontend with [-p cltl] and [-p cctl] and
          by [-p ltsbuchi], [-p ltsexbuchi] and [-p ltsmucal], before any
          solving; a value a mode cannot state is refused *)
  (* validity checking for muCLP *)
  optimizer : MuCLP.Optimizer.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/muclp/optimizer/enable.json"]
  optimizer_shared_simplify : bool; [@default true]
      (** the simplifications of [preprocess] (the problem's first
          simplification and every one the optimizer makes) run inside one
          scope that remembers, by physical identity, the simplified image of
          every formula and term node, when computing it drew no fresh name
          ([Evaluator.with_shared_simplify_scope] with
          [Evaluator.share_simplify_terms]); the simplifier's equality tests
          on terms stop at physically equal nodes; and the inlining of
          [let]s ([elim_let]) remembers each node's result in the same way
          ([LogicOld.with_let_pass_scope] with [LogicOld.share_elim_let]).  The same problem, value for
          value and draw for draw; only its sharing differs.  Why: a frontend
          that inlines helper functions places one argument term physically
          at every use, so the problem is a DAG whose tree is exponentially
          larger, and the simplifier walked it as the tree.  [false]: each
          formula simplified on its own, the image a tree.  On by default (an
          exact speedup; no verdict changed where it acts).  Process-wide once
          set (the term memo) *)
  dual_definitional_forall : bool; [@default false]
      (** the dual problem's existentials [exists x. g /\ psi] whose conjunct
          [g] holds for exactly one value of [x] ([x = t], or
          [(c /\ x = a) \/ (not c /\ x = b)] with [c], [a], [b] free of [x])
          are read as universals [forall x. not g \/ psi]
          ([MuCLP.Util.definitional_exists_as_forall]), an equivalence.  Why:
          a frontend that names a conditional value by a universal over its
          defining guard gives a dual with one existential per name, and
          eliminating them rebuilt the rest of the formula under each.
          [false] (default): the dual is the negation as it is *)
  branch_conjunctive : bool; [@default false]
      (** [true]: the primal problem after [preprocess] and the dual after
          its negation have every two-way branch written as a disjunction,
          [(G /\ E1) \/ (x /\ E2)] with [G] the simplified negation of a
          pure conjunct [x], rewritten as the conjunction
          [(G \/ E2) /\ (x \/ E1)] ([MuCLP.Util.branch_conjunctive]), an
          equivalence, so no answer can become wrong; one stderr line per
          side counts the rewritten branches.  Why it exists: negating a
          problem turns each branch written as a conjunction into one
          written as a disjunction, and the clausal form of a chain of n
          branches is then about 2^n clauses instead of n, so one side of
          the pair could not be brought to clauses (an event-condition-action
          program's chain of 114 guards).  [false] (default): each side as
          written and as negated.  Why it is off although exact: an
          equivalent problem is not the same run.  On a C program with two
          recursive calls checked for signed overflow, the rewrite left the
          primal as it was and rewrote 52 branches of the dual; with the
          primal and the dual solved side by side in one process, the proof
          that the unrewritten pair found in most runs (in 260-300 s, within
          a 900 s and 15 GB budget) was found in none, every run ending with
          no answer, its memory at or near the cap *)
  definitional_binders_subst : bool; [@default false]
      (** before the problem is solved (after [path_search], before the
          [var_refinement] rounds, the optimizer, the ground solve and the
          primal and dual), every quantified variable that a guard of its
          binder defines -- [forall x. g => psi] or [exists x. g /\ psi] with
          [g] holding exactly when [x = v]: [x = t], or
          [(c /\ x = a) \/ (not c /\ x = b)] with value [ite(c, a, b)] -- is
          replaced by its value [v]
          ([MuCLP.Util.definitional_binders_as_values]), an equivalence.
          Why: a frontend that names a conditional value by such a universal
          (one copy of the rest instead of two) gives a problem the bounded
          path search reads well, but the ground solve declines its
          quantifiers over non-Boolean variables and the clausal forms of
          the primal and the dual multiply the guards out; substituted, the
          problem is the one written with the conditional term itself.
          [false] (default): the problem is solved as received *)
  havoc_summaries : bool; [@default false]
      (** with [task = ParallelExc]: also run, in a domain of its own, the
          primal of the problem whose return summaries are [false]
          ([MuCLP.Util.havoc_summaries]: every call's effect havocked), and
          answer YES as soon as it proves that problem valid; its other
          answers are ignored and it exchanges nothing.  Sound for YES only,
          by monotonicity, which is all it is read for.  Why: a frontend that
          encodes a call as [forall r. T(x, r) \/ k(r)] gives the primal one
          unknown per summary point, and on a loop whose ranking needs nothing
          of what the calls return the constraint solver spent every round
          fitting those unknowns to the exact complement of each callee's
          input-output relation, which no candidate of its templates
          expresses, while the ranking was found in the third round.  With
          [print_certificates], its YES's certificate is read off and checked
          over the havocked problem, every summary's invariant [false]; an
          assignment that passes there passes over the received problem too
          (the obligations outside the summaries are the same, and a
          summary's is [false => body]).  [false] (default): not run *)
  second_round_growth_limit : float option; [@default None]
      (** [ParallelExc] optimizes the problem a second time before splitting
          it into the primal and the dual; with [Some f] the second round's
          result is kept only when its formula nodes are at most [f] times its
          input's, and otherwise its input is used.  The round's inlining can
          compose large bodies whose clausal forms are products: one transition
          system grew from 13 predicates to 8 and 8.6 times in size, and its
          primal then could not build its clause set within the memory cap,
          where the once-optimized problem's took a fraction of a second.
          [None] keeps the round's result always (default). *)
  task : mode; [@default ParallelExc]
      (** what is proved: the query, its negation, both in parallel, or both
          exchanging partial solutions *)
  fixpoint_reduction : MuCLP.Reducer.Config.fixpoint_reduction; [@default MuCLP.Reducer.Config.Wf_reduction { restrict_ranking_to_cycles = true; record_on_head = true; one_relation_per_block = false }]
      (** how the least fixpoints become well-foundedness constraints; the
          alternation depth and the packing of rank components exist only in the
          parity progress measure.  The default keeps a least fixpoint's
          ranking record on the predicate itself whenever it alone cuts the
          cycles of its component ([record_on_head]): the flagged encoding
          lets predicate elimination keep a record-carrying member instead,
          whose invariant must then also describe the dummy records of entries
          that bypassed the predicate, and a rotation in the real plane was
          answered only with the record on the head *)
  guarded_disjunctions : guarded_disjunctions; [@default As_reduced]
      (** see [guarded_disjunctions]; applied to both sides' reductions,
          before [name_multiplied_parts] *)
  name_multiplied_parts : int option; [@default None]
      (** [Some n]: in the constraint problem a reduction produces, every
          clause whose clausal form is predicted to have more than [n] clauses
          has the conjunctions its disjunctions multiply named by fresh
          ordinary unknowns ([D(xs)] in place of [C], and [D(xs) => C] beside
          it), which preprocessing never eliminates.  Sound both ways in every
          model: the problem with the fresh unknowns is satisfiable iff the
          original is, and its solutions restricted to the original unknowns
          are the original's, so verdicts and the partial solutions exchanged
          between the two sides keep their meaning; the solver has the fresh
          unknowns to find besides.  Why: the dual of a transition system's
          muCLP is a disjunction over branches of conjunctions, whose clausal
          form is the product of theirs (one dual clause of 22,835 nodes had
          about 2 x 10^10 clauses), and every pass that builds the clausal
          form never finished.  [None]: the clauses are left as reduced *)
  name_args : name_args; [@default All_free_args]
      (** with [name_multiplied_parts]: the fresh unknowns' arguments *)
  name_rule : name_rule; [@default Fewest_to_bound]
      (** with [name_multiplied_parts]: which disjuncts are named *)
  name_sides : name_sides; [@default Both_sides]
      (** with [name_multiplied_parts]: the sides whose reductions name; a
          side left out is reduced as with [None].  Sound in every choice,
          since each side's problem alone is equisatisfiable with its
          unnamed form and its solutions restricted to the original unknowns
          are that form's, so the exchanged partial solutions keep their
          meaning *)
  alternation_depth_primal : bool; [@default false]
      (** with [task = ParallelExc] and a parity-progress-measure reduction
          that holds [alternation_depth] and [loop_levels], also run a second
          primal, in a third domain, whose every parity family keeps
          alternation depth's priorities for the whole search (Kura and Unno,
          Def. 7.7-7.8), beside the primal reduced with the loop-hierarchy
          priorities.  The loop levels give a nested loop a ranking component
          per level from the start, which the search otherwise grows one
          failure at a time; alternation depth's single component can be
          refuted in fewer rounds where the query is invalid, and a refutation
          found under either reduction refutes the other (on a component with
          no greatest fixpoint a cycle is rejected under one priority function
          exactly when under the other).  The second primal takes part in the
          exchange like the first: the dual's partial solutions are sent to
          both, and its own to the dual.  It answers at once, and is ignored,
          when no family's two priority functions differ; any answer of it but
          valid or invalid is ignored too, so the run then waits for the other
          two.  Ignored with any other task or reduction.  Costs a third
          solving domain on the inputs where the priorities differ. *)
  qelim : MuCLP.Qelim.Config.t; [@default Common.Util.config_default MuCLP.Qelim.Config.of_yojson "{}"]
  output_certificates : string option; [@default None]
      (** a file to which each solved side writes the solution of every
          predicate named [U_state_<location>_], C-style, one per line: the
          transition-system route's old exit, kept for its users *)
  print_certificates : print_certificates; [@default No_certificates]
      (** write the certificate of the side that decided the verdict after
          the verdict line (see [print_certificates]) *)
  violation_sources : violation_sources; [@default Refutation_only]
      (** which invalid verdicts get a violation path (see
          [violation_sources]); read only with [print_certificates] *)
  error_reached : error_reached; [@default No_error_reached]
      (** whether an invalid verdict's certificate names the error event
          reached (see [error_reached]); read only with [print_certificates] *)
  certificate_budget_s : int option; [@default None]
      (** with [print_certificates] other than [No_certificates]: [Some s],
          [s > 0], gives the certificate of a verdict (its invariants, their
          inductiveness check, the rankings, a violation path) at most [s]
          seconds of wall clock, armed only when no other budget is armed in the
          process; past it the verdict is written without a certificate. The
          verdict is the same either way, since the certificate is computed
          after the verdict is decided. Why: the verdict line is written after
          the certificate, and on some termination inputs the primal decided in
          1.5 s while the check of its invariants (converting them for Z3 and a
          dozen queries) had not finished 40 s later, so a run stopped from
          outside wrote no verdict at all. [None], or [Some s] with [s <= 0]: no
          budget *)
  certificate_cpu_deadline_s : int option; [@default None]
      (** with [certificate_budget_s]: [Some d], [d > 0], also ends the
          certificate when the run has used [d] seconds of processor time, so
          the budget is at most what is left of [d].  The run's time is the
          count of the cgroup holding the process when that cgroup is the
          run's (every process of the run, as a harness limiting the run
          through it counts), else the process's own (all its domains) and
          its children's already waited for; the larger of the two.  At
          or past [d] no search starts.  A termination NO with one reachable
          cut point then still gets its cycle-head witness (it needs no
          search), and anything else is written without a certificate.  Why:
          the certificate is written before the verdict line, and a verdict
          decided near a competition's processor-time limit (a NO at 785 s
          of a 900 s limit) could otherwise be lost to its own certificate's
          budget.  [None]: no deadline *)
  extra_partial_sols : extra_partial_sols; [@default No_extra]
  ground_query_solve : MuCLP.GroundSolve.Config.t;
      [@default MuCLP.GroundSolve.Config.default]
      (** whether a ground query is decided before the reduction
          ([MuCLP.GroundSolve.run], which states the class, the budget and
          what an answer guarantees); the default is every muCLP engine's,
          on.  It decides answers without the reduction and without
          constraint solving, so a configuration that is to run a paper's
          reduction method states [No_ground_solve]. *)
  dual_witness_refutation : dual_witness_refutation;
      [@default No_witness_refutation]
      (** whether each candidate the dual's constraint solver sends fixes the
          primal's universally read binders to the values it gives, and the
          rest is decided by a ground solve, refuting the primal when the
          instance is false (see [dual_witness_refutation]) *)
  send_lower_bounds : bool; [@default false]
  var_refinement : var_refinement; [@default No_var_refinement]
      (** whether a safety problem with threads other than main is solved by
          vocabulary refinement (see [var_refinement]); the default runs no
          loop, and under the other values a problem of any other shape is still
          solved as received *)
  template_tiers : template_tiers; [@default Ignore_template_tiers]
      (** what a caller's template tier table does (see [template_tiers]);
          the default ignores it, so a run with a table is the run without *)
  path_search : path_search; [@default No_path_search]
      (** whether a bounded search for a violation path runs first (see
          [path_search]); the default runs none *)
  lasso_race : lasso_race; [@default No_lasso_race]
      (** whether a lasso search runs beside or before the primal and the
          dual (see [lasso_race]); the default runs none *)
  witness_depths : witness_depths; [@default Doubling_depths]
      (** which depths the path, lasso and stem searches of a witness ask
          (see [witness_depths]); the default asks the doubling ones only.
          Read only with [print_certificates] *)
  certificate_repair_rounds : int; [@default 0]
      (** with [Checked_certificates]: how many times an assignment the check
          refuted is weakened, each invariant joined with its body under the
          assignment, and checked again (one round recovers an assignment the
          optimizer read off a solved problem whose query reaches a predicate
          at fewer states than the received query does); [0] writes the
          check's first result.  The verdict is the same either way, and an
          assignment is written only once the check passes on it *)
  certificate_ranking_repair : bool; [@default false]
      (** with [Checked_certificates]: a ranking of one piece whose decrease
          the check refutes on a direct return is checked again with its
          discriminator replaced by [true], and written so when that passes.
          Why: the optimizer may let the solved problem reach a loop head
          only after the first visit the received problem makes (it replaces
          the query's [P(0, ..)] by one step of [P]'s body, [P(1, ..)]), and
          the constraint solver's discriminator then states [x > 0], false
          at that first visit, although the ranking itself decreases there.
          The relation without a discriminator is the template's relation
          for the same ranking with a trivial discriminator: transitive and
          well founded alike.  [false] (default): the check's first result *)
  pcsp_solver_primal : PCSPSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/pcsat_muval.json"]
  pcsp_solver_dual : PCSPSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/pcsat_muval.json"]
  qfl : QflConfig.t; [@default Common.Util.config_default QflConfig.of_yojson "{}"]
      (** the quantitative solver's own fields (validity checking for
          Quantitative Fixpoint Logic); the muCLP solver reads none of them *)
  hold_z3_objects : bool; [@default false]
      (** hold every Z3 object an OCaml handle refers to until its context is
          deleted, rather than release it when the collector finalizes the
          handle, so that the identifiers Z3 gives terms, which order its
          search, do not depend on when the collector runs; see
          [Z3interface.hold_objects].  Process-wide, read only from the
          top-level configuration or the solver an Athena configuration names
          (a PCSat configuration nested in this one is not read).  [false] (default): the bindings' release by the
          collector *)
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  Or_error.(
    PCSPSolver.Config.load_ext_file cfg.pcsp_solver_primal
    >>= fun pcsp_solver_primal ->
    PCSPSolver.Config.load_ext_file cfg.pcsp_solver_dual
    >>= fun pcsp_solver_dual ->
    MuCLP.Optimizer.Config.load_ext_file cfg.optimizer >>= fun optimizer ->
    MuCLP.Qelim.Config.instantiate_ext_files cfg.qelim >>= fun qelim ->
    Ok { cfg with pcsp_solver_primal; pcsp_solver_dual; optimizer; qelim })

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "MuVal"
  let instantiate = instantiate_ext_files
end)
