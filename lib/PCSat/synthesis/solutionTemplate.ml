(* Three mechanisms in this subsystem are switched off in the default
   configuration -- the index/value cells, the QSAT clause-constraint route
   and the quantifier-prefix synthesis -- and some definitions have no caller
   at all.  The cells are not off everywhere: an entry configuration whose
   synthesizer sets [celled_examples] runs them (the TLA+ MuVal configuration
   does), so code marked for them below runs in shipped configurations.
   Three markers
   say which code is which, and every one of them carries the reason it is
   where it is:

     REACHABLE ON THE DEFAULT PATH -- executes in an ordinary run; the comment
       states what it evaluates to there, which in every case is "no change".
     UNREACHABLE BY DEFAULT (<mechanism>) -- runs only when that mechanism's
       field is set.
     PORTED, UNCALLED -- no caller at all.

   DUBIOUS marks code that is kept without being endorsed: a defect preserved
   deliberately so that unexercised code is not quietly "repaired", a
   heuristic whose constants nothing explains, a printer used as a
   serialiser.  Those are the ones to argue about first. *)

open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld
open PCSatCommon
open Template.Function

type candidate =
  | Cands of Logic.cand_map * (Logic.cand_map * Ident.tvar) list
  | OutSpace of Ident.tvar list
  | Yield
      (** the phase gave up on this round without proposing anything, so that
          the rest of the loop runs on what is already known.  Its only exits
          otherwise are a candidate and a shape bound that is unset by default,
          so a synthesis that cannot fit the examples never returns and the
          phases after it -- including the resolution that derives new examples
          without needing a candidate -- are never reached again. *)
  | Refuted
      (** the examples have no solution whatever the templates: the unsat
          witness is recorded in the version space ([adm_bottom_refutation]) *)

(* Exact equality for the argument-sort lists used to decide whether class-row
   owned positions align.  [Sort.SPoly] contains a [Set.Poly] comparator closure,
   so polymorphic equality is partial here. *)
let equal_sort_lists_exact left right =
  let equal_sort left right =
    phys_equal left right
    ||
    try
      Sexp.equal (Datatype.structural_sort_key left)
        (Datatype.structural_sort_key right)
    with exn when not (Common.Timer.is_async exn) -> false
  in
  List.equal equal_sort left right

type candidate_or_unsat_core =
  | Candidate of Logic.cand_map * (Ident.tvar * KindCert.t) list
  | UnsatCore of
      ExClauseSet.t * (Ident.tvar, parameter_update_type Set.Poly.t) Map.Poly.t

(* An example constraint asked through instances of its open terms
   ([Config.open_term_instances]): the universally bound open terms [ou_vars],
   the body [ou_body] over them and the template parameters (the constraint is
   [forall ou_vars. ou_body]), and how many refining instances have been added
   to the solver for it. *)
type open_universal = {
  ou_vars : sort_env_list;
  ou_body : Formula.t;
  mutable ou_added : int;
}

type smt_solver_instance = {
  mutable ctx : Z3.context;
  mutable solver : Z3.Solver.solver;
  mutable z3dtenv : (Datatype.t * Z3.Sort.sort) Set.Poly.t;
  mutable z3fenv : (Ident.tvar, Z3.FuncDecl.func_decl) Map.Poly.t;
  mutable smt_timeout : int option;
  mutable has_param_bounds : bool;
      (** whether the template-parameter bounds have been asserted into this
          solver since it was created or renewed. They constrain the parameters
          that a solver's accumulated queries share, so they belong in it once
          per solver -- which is a fact about the solver and not about the
          iteration count, as a module-level counter had it: only the default
          instance ever saw that counter at zero, so the per-target ones ran
          unconstrained and Z3 answered with selector values outside their
          range. *)
  mutable core_tracking : Z3Smt.Z3interface.core_tracking_state;
  tracked_labels : Z3.Expr.expr list ref;
      (** every label tracked in [solver] since it was created or renewed,
          kept for the fresh-solver modes of [synthesis_solver], which ask the
          question of a fresh solver under these labels as assumptions *)
  open_universals : (string, open_universal) Hashtbl.t;
      (** the tracked constraints of [solver], by key, that were asserted as
          instances of a universal over open terms rather than as the
          universal ([Config.open_term_instances]); a model of [solver] is
          checked against each of them before it is used.  Emptied with the
          solver. *)
  pin_values : (Ident.tvar, Term.t * string) Hashtbl.t;
      (** with [synthesis_pin_substitution]: each template parameter that a
          tracked constraint of [solver] pins to a numeral, with that numeral
          and the constraint's key; the first pin of a parameter wins.
          Emptied with the solver, whose tracked constraints the pins are. *)
  pin_users : (string, string list) Hashtbl.t;
      (** with [synthesis_pin_substitution]: for each key of a tracked
          constraint of [solver] asked with pinned parameters replaced, the
          keys of the pins it used, which an unsat core holding the key must
          hold as well.  Emptied with the solver. *)
  mutable relevancy : int option;
      (** Z3's [smt.relevancy] for every check of [solver], chosen when the
          solver is created or renewed and never changed while it lives: the
          solver internalizes its assertions under the level in force at a
          check, so one solver must be asked at one level. *)
  mutable arith_solver : int option;
      (** Z3's [smt.arith.solver] for every check of [solver], set when the
          solver is created ([synthesis_arith_solver]) or renewed
          ([synthesis_arith_solver_after_timeout]) and never changed while it
          lives: Z3 picks the arithmetic theory when a solver's core is first
          set up, so a solver asked under another setting afterwards would
          keep the first one. *)
  mutable timed_out_since_renew : bool;
      (** whether a check of [solver] has ended in its own budget
          ([`Timeout]) since the solver was created or last renewed; read
          when the solver is renewed ([synthesis_relevancy_after_timeout],
          [synthesis_arith_solver_after_timeout]) and cleared there. *)
}

module Config = struct
  type pex_strategy = Quantify | InstDefault | InstRand of int
  [@@deriving yojson]

  (* How the one-point rule ([fn_one_point_open_heads]) reads a head on
     another unknown that takes a witness's result [r] as an argument -- the
     example the validator's [examples.fn_results_open_heads] leaves open.
     [OpenHeadsOff]: such a clause is declined, as before.
     [OpenHeadsSymbolic]: the head is read with its holes' qualifiers left
     symbolic in [r].  [OpenHeadsCells]: the head is read by the cells of
     its qualifiers on the integer line where that is exact, and
     symbolically elsewhere. *)
  type fn_open_heads = OpenHeadsOff | OpenHeadsSymbolic | OpenHeadsCells
  [@@deriving yojson]

  (* How the synthesis query states a goal clause whose body is functional
     predicate applications alone, each to a single variable (the clauses an
     existential becomes once skolemised).  Each application's variable is
     replaced by the predicate's function template; what is left of the
     clause's variables is free in the formula, and a free variable of the
     query is existential to the solver.
     - [Existential]: as it always was, those variables left free.  The query
       then asks only that the clause hold at SOME value of them, a necessary
       condition of the clause (so no solution is excluded), and the solver
       searches values for them alongside the template parameters.
     - [Universal]: those variables bound universally, which is the clause
       itself: the condition is exact.
     - [Omit]: the constraint is not asserted; the clause is still checked by
       validation like every other one, and enters the loop as examples. *)
  type fn_goal_constraint = Existential | Universal | Omit
  [@@deriving yojson]

  (* How a part of that constraint carries each application's result.
     - [Substitute]: the result variable [r] of an application is replaced by
       the predicate's function template [t] wherever the part mentions it,
       and the part is then simplified.
     - [Bind]: [r] is renamed to a variable [r'] private to the part, and the
       part states [r' = t] beside the rest instead of substituting; under
       [Existential] [r'] is left free (so existential), under [Universal] it
       is bound by [forall r'. r' = t => ...] inside the clause's closure.
     Exactness of [Bind]: by the one-point rule, [exists r'. r' = t /\ c(r')]
     and [forall r'. r' = t => c(r')] are both [c(t)] for a term [t] in which
     [r'] does not occur, and a variable private to one part is shared with no
     other part, so each part states what [Substitute] states, in every model.
     Why it exists: a function template is a conditional over its qualifiers,
     and simplifying a part with that conditional substituted at every
     occurrence of [r] lifts it out of each atom and application around it; on
     one goal clause a substituted part of 1,565 nodes simplified to 35
     million nodes in 80 s.  With [Bind] the conditional occurs once, in its
     own equation. *)
  type fn_goal_result = Substitute | Bind [@@deriving yojson]

  (* See the [quantified_away_components] field. *)
  type quantified_away_components = Keep | Avoid_unguarded | Avoid_self_guarded
  [@@deriving yojson]

  type predicate_template =
    | DNF of Template.PredicateDNF.Config.t ext_file
    | Flex of Template.PredicateFlex.Config.t ext_file
    | Arrays of Template.PredicateArrays.Config.t ext_file
  [@@deriving yojson]

  type tuple_table_settings = {
    verbose : bool; [@default false]
        (** print the table's tuples at each generation *)
    shared_shape : bool; [@default false]
        (** [true]: the rows keep one shape, every label of a failure
            growing every row and a new row starting at the shape the others
            have; [false]: a row grows only on the labels of its own tuple's
            examples, and a new row starts at the configured shape *)
    positive_rows : bool; [@default false]
        (** [true]: a row is made for a tuple only once a decided positive
            example holds it, so a tuple reached only by negative or
            undecided atoms is false until the labeling decides a positive
            there (the candidate then spreads along the transitions, one step
            per round, as the positive examples do); [false]: a row for every
            tuple an atom of any example holds *)
  }
  [@@deriving yojson]

  (** The lookup table over finite-domain arguments
      ([Template.PredicateTable]) for an ordinary predicate some of whose
      integer arguments every clause only tests against and sets to literals
      ([PCSatCommon.FiniteDomainArgs] infers which).  [Lazy_tuples] gives such
      a predicate one instance of [predicate_template] per tuple of those
      arguments seen in the examples, the candidate being the disjunction
      over the tuples of [arguments = tuple /\ instance]; [Off] gives it
      [predicate_template] itself.  A predicate with no such argument is not
      affected.  Sound either way: the table is a template, and every
      candidate is checked against the clauses. *)
  type tuple_table_pairs =
    | Never
    | After_failures of { failures : int; max_pairs : int }
        (** after every [failures] failures of the template (synthesis
            queries whose unsat core grew it), add at most [max_pairs] pair
            groups over the positions the failure blamed *)
  [@@deriving yojson]

  type tuple_table_indicators =
    | No_indicators
    | Per_value
        (** the term [ite(k = d, 1, 0)] for each position [k] and each
            literal [d] the clauses give it *)
    | Counting
        (** for each class of at least two positions that the clauses give
            the same set of literals (threads running one function) and
            each literal [d] of it, the term [sum over k in the class.
            ite(k = d, 1, 0)]: how many of those threads are at [d]; the
            number of terms does not grow with the class *)
  [@@deriving yojson]

  type per_position_settings = {
    verbose : bool; [@default false]
        (** print the table's groups and rows at each generation *)
    shared : bool; [@default true]
        (** add the keyless conjunct, one row for every control tuple *)
    star_pairs : bool; [@default false]
        (** also start with the pair groups [(p0, p)] of the first
            finite-domain position [p0] (the main thread's control
            position in an interleaving encoding) with each other one: a
            star of main-thread pairs, which states facts such as "main
            before the k-th create implies thread k not started" in one
            row; linear in the number of positions *)
    unseen_true : bool; [@default false]
        (** a position's conjunct at a value no example holds there:
            [true] if set; [false] otherwise, as for a value no reachable
            state was seen to take *)
    pairs : tuple_table_pairs; [@default Never]
    indicators : tuple_table_indicators; [@default No_indicators]
    key_qualifiers : bool; [@default false]
        (** offer a position's rows the qualifiers [k = d] for the other
            positions [k] and their literals [d]: where the other threads
            are, a relation between control positions *)
    indicator_qualifiers : int; [@default 0]
        (** [n > 0]: also offer the qualifiers [x = i_1 + ... + i_m],
            [m <= n], over the indicator terms [i_j] and the integer
            arguments [x] at no finite-domain position; [0]: none *)
    indicators_in_all_rows : bool; [@default false]
        (** offer the indicator terms to every row, not only to the keyless
            one *)
    shared_shape : bool; [@default false]  (** as for [Lazy_tuples] *)
    class_rows : bool; [@default false]
        (** the positions of one Counting class (equal literal sets: threads
            running one function) share one row per value, instantiated at
            each of them by swapping it, and the arguments it owns, with the
            class's first position: the coefficients and rows to learn do not
            grow with the number of such threads; [false]: a row per position
            and value *)
    class_role : bool; [@default false]
        (** with [class_rows]: the shared row also gets the member's position
            index as an integer parameter, for facts that differ between the
            threads only by a constant in their index *)
  }
  [@@deriving yojson]

  (** [Per_position] is the conjunction over the finite-domain positions of
      a lookup table keyed by that position alone (one row per position and
      value instead of one per tuple), with an optional keyless conjunct,
      pair groups added on failure and indicator terms that let a row count
      positions at a value.  Sound for the same reason as [Lazy_tuples]. *)
  type tuple_table =
    | Off
    | Lazy_tuples of tuple_table_settings
    | Per_position of per_position_settings
  [@@deriving yojson]

  type wf_predicate_template =
    | WF of Template.WFPredicate.Config.t ext_file
    | WF_Flex of Template.WFPredicateFlex.Config.t ext_file
  [@@deriving yojson]

  (** The template an unknown of the disjunctively well-founded kind ([DWF])
      is given.  Either is sound: a [DWF] solution must be contained in a
      finite union of well-founded relations, and each is such a union by
      construction. *)
  type dwf_predicate_template =
    | Same_as_wf
        (** the [wf_predicate_template] itself: one (piecewise
            lexicographic) ranking, so every solution is in fact
            well-founded, and a relation holding a cycle is never found *)
    | Union_of_wf of int
        (** the union of that many independent instances of the [WF]
            template, each with parameters and qualifier holes of its own and
            all at one shape, which grows for all of them together; its
            certificate is the list of the members' rankings.  It reaches
            relations no single ranking contains, such as
            [x > y /\ x >= 0 \/ x < y /\ x <= 0], and contains every
            relation the single template has at the same shape when the
            ranking coefficients may all be zero.  Requires
            [wf_predicate_template = WF] and at least one member *)
  [@@deriving yojson]

  type fn_predicate_template =
    | FN of Template.FNPredicate.Config.t ext_file
    | FN_Flex of Template.FNPredicateFlex.Config.t ext_file
  [@@deriving yojson]

  type int_function_template =
    | IntFun of Template.IntFunction.Config.t ext_file
    | IntFun_Flex of Template.IntFunctionFlex.Config.t ext_file
  [@@deriving yojson]

  (*type real_function_template =
    | RealFun of Template.RealFunction.Config.t ext_file
    | RealFun_Flex of Template.RealFunctionFlex.Config.t ext_file
  [@@deriving yojson]*)

  (** Which solver each check of the incremental synthesis query is asked
      of.  A fresh solver holds the incremental solver's assertions and is
      asked under the tracked labels as assumptions
      ([Z3interface.incr_check_sat_unsat_core ~fresh_labels]): the question,
      its models and its unsat cores are those of the incremental check, and
      what changes is that no state of the earlier checks is carried into it. *)
  (* what the candidate search does with a question it has already been
     asked and answered unsat in this run, up to the names of the template
     parameters (see [question_digest]) *)
  type unsat_memo =
    | Memo_off  (** asks it again *)
    | Memo_verify
        (** asks it again and records whether the answer and the core equal
            the remembered ones (phase events [synthesis/memo-verify/...]) *)
    | Memo_on  (** answers it with the remembered unsat answer and core *)
  [@@deriving yojson]

  type synthesis_solver =
    | Incremental  (** every check of the incremental solver alone *)
    | Fresh_per_check
        (** every check of a fresh solver.  On quantified synthesis
            constraints the incremental solver was seen to come back
            undecided ([unknown], or out of its budget, and then re-asked at
            doubled budgets) on questions a fresh solver answers in 1-2 s,
            while every check pays the internalisation of the whole query *)
    | Fresh_after_undecided
        (** the incremental solver first, and only a question it leaves
            undecided ([unknown], a timeout) of a fresh solver, once, at the
            same budget.  A decided answer is the incremental one; the fresh
            one is the same question *)
  [@@deriving yojson]

  (** Whether a check of the synthesis query is asked as independent parts:
      the tracked constraints and the solver's other assertions grouped so
      that no two groups share a template parameter (or any other symbol a
      model chooses), asked smallest first, each of a fresh solver
      ([Z3interface.incr_check_sat_unsat_core ~split_components], where the
      contract is).  Exact: an unsat part's core is a core of the question,
      and the union of the parts' models is a model of it. *)
  type synthesis_split =
    | Split_off  (** every check as [synthesis_solver] says *)
    | Split_after_undecided
        (** a question the configured check leaves undecided ([unknown], a
            timeout) is asked again as its parts, once, at the same budget *)
    | Split_first
        (** a question of two or more parts is asked as its parts instead of
            as configured *)
  [@@deriving yojson]

  (** The search for an unsatisfiable relaxation of a synthesis query the
      configured check left undecided: relaxations keeping every constraint
      that is not an example's and at most [max_examples] of the example
      constraints, fewest first, each asked of a fresh solver at most
      [each_ms], all within [total_ms]
      ([Z3interface.incr_check_sat_unsat_core ~relaxed_core], where the
      contract is); the examples of the last relaxation found unsatisfiable
      are asked first when the query holds them all.  Exact: a subset of a question's constraints that has no
      model means the question has none, and its core is a core of the
      question; a relaxation's [sat] is never read. *)
  type synthesis_relaxed_core = {
    total_ms : int; [@default 0]
        (** the whole search's budget, capped by the query's own budget (so
            the search adds at most that much to an undecided query); 0 never
            searches *)
    each_ms : int; [@default 2000]
        (** the budget of one relaxation's check *)
    max_examples : int; [@default 2]
        (** the most example constraints a relaxation keeps (always fewer
            than all of them) *)
  }
  [@@deriving yojson]

  (** Which consistent candidate a decided synthesis question returns.  A
      qualifier is {e specific} when it bounds one coordinate by a constant or
      excludes one point: it mentions at most one coordinate (a maximal
      subterm not built by integer or real arithmetic -- a variable, a
      selector chain, a sequence length, an element) and carries a constant,
      an integer literal of absolute value above 1 outside a product or a
      ground constructor term with arguments ([seq.len v < 3],
      [x <> tuple(tuple(0, 10), 2)]).  The other qualifiers relate two or more
      coordinates, or compare one with 0 or 1 or a nullary constructor.  The
      first model of the query takes specific qualifiers as freely as the
      others, and over examples they are the cheapest witness separating one
      negative example from the positives, so a candidate memorises the
      example points instead of using the relational atoms the vocabulary
      also offers. *)
  type literal_preference =
    | Any_literal  (** the solver's first model *)
    | General_first
        (** once the question is decided satisfiable, it is asked again with
            every specific qualifier's key fixed to 0, and if that has no
            model, with the key of every specific qualifier mentioning an
            integer literal the problem does not mention fixed to 0; the first
            model found is returned, the first model of the plain question if
            neither has one.  A rung is not asked when the first model already
            satisfies it.  Every model returned is a model of the plain
            question, so the candidate is one it could have returned, and
            whether the question has a model is decided by the plain question
            alone: the ladder changes which candidate a round proposes, never
            whether it proposes one.  At most two extra questions per decided
            round, each bounded by [general_first_timeout]. *)
  [@@deriving yojson]

  (** The well-founded LP candidate route.  At the start of each synthesis
      round, every well-founded unknown whose parameters are numeric states
      and whose unit positive examples are linear gets a candidate built by
      linear programming from those examples, each parametric example read
      exactly as its region ([PCSatCommon.WfLp]); the round then asks the
      templates of the other unknowns with those candidates fixed, over every
      example, on a solver instance of its own.  A model's candidate is
      proposed; otherwise the round is the ordinary one, the well-founded
      unknowns' templates included.  Sound whatever the linear programs
      answer: every such candidate is a well-founded order of the ranking
      template's shape, and it is validated as any candidate is. *)
  type wf_lp = {
    depth : int; [@default 3]
        (** the most lexicographic components the construction builds *)
    offers : bool; [@default true]
        (** also ask the candidate to contain the pairs the unknown's
            positive atoms offer in examples beside other unknowns' atoms,
            and fall back to the unit examples alone when no construction
            ranks them all *)
    unit_first : bool; [@default true]
        (** ask first for components with integer coefficients in [-1, 1],
            which prefers a lexicographic order over few positions to one
            function whose coefficients grow with the examples *)
    rational : bool; [@default true]
        (** ask the unbounded questions as linear programs over the
            rationals and scale each component to integers, rather than as
            integer programs *)
    timeout_ms : int; [@default 1000]  (** each linear question's budget *)
    max_slides : int; [@default 3]
        (** the route stops for an unknown, for the rest of the solve, once
            this many of its candidates have repeated coefficients an earlier
            one had: ground examples along one direction make the linear
            program answer the same coefficients with a constant one step
            larger each round (or alternate between two such vectors), a
            sequence the template's own bounds and growth leave *)
    const_ladder : bool; [@default false]
        (** ask each question of the unbounded pass first with the
            component's constant within [-1, 1], then within [-M, M] for the
            problem's largest absolute integer literal [M], and with the
            constant free only when neither has an answer.  The questions
            decided are the same, so whether a candidate is found is
            unchanged; only which components are returned changes: a free
            constant is the solver's choice and can follow the ground
            examples (a constant one larger each round) where a constant
            within the problem's literals cannot pass the largest of them. *)
  }
  [@@deriving yojson]

  type wf_lp_candidate = Off | Lp of wf_lp [@@deriving yojson]

  type regex_template = RegEx of Template.RegEx.Config.t ext_file
  [@@deriving yojson]

  (** where the extracted constants of a predicate are read from:
      [Its_qualifiers], the qualifiers extracted for it;
      [Clauses_mentioning_it], every clause of the problem that applies it;
      [All_clauses], every clause of the problem.  String constants are read
      from every clause under all three. *)
  type constants_source = Its_qualifiers | Clauses_mentioning_it | All_clauses
  [@@deriving yojson]

  (** the vocabulary the unsat-core qualifier learning is given: what is
      extracted from the clauses and the qualifiers *)
  type extract = {
    qualifiers : bool; [@default true]
    terms : bool; [@default false]
        (** supply the unsat-core qualifier learning with the terms it fits its
            five restricted templates over.  It is the ONLY consumer of those
            terms -- the synthesis template is built with none -- so with this
            off the learning has no material and reports "qualifiers not
            learned" at every round, its qualifier count never moving.  Turning
            it on restores the mechanism and is measured to cost more than it
            buys, because each learning round builds five templates over the
            term set: on a tracked pair the side that answered under the default
            stops answering at 300 s.  The default is therefore the measured
            choice and not an oversight.  When setting it for a measurement,
            set it in the [dbg_] chain as well, since those are copies rather
            than views and a field absent from both leaves nothing to
            notice. *)
    constants : bool; [@default true]
    constants_from : constants_source; [@default Its_qualifiers]
        (** the formulas [constants] reads a predicate's constants from; the
            default keeps them to the ones near the predicate, as the
            extraction has always run *)
    terms_mention_a_param : bool; [@default true]
        (** keep an extracted term only when it mentions one of the predicate's
            own parameters.

            A term that mentions none of them is CLOSED, and the qualifiers the
            generator builds over a closed term are closed too -- so each takes
            the same value at every example of that predicate and separates no
            two of them, while still enlarging the space and the synthesis
            query.  The ground facts a solution does need are extracted from the
            clauses directly and are present either way.

            Measured on a four-clause datatype problem whose solution is
            [P(x) := (tl nil = nil) /\ x in 0..3]: with the extraction on and
            this filter off, two closed terms take the space from 9 qualifiers
            to 14 and the run never answers at 45 s, widening the shape to 85
            disjuncts; with the filter on it is 9 qualifiers again and [sat,2]
            in under a second, three runs of three.  The qualifier the solution
            needs is among the nine in both cases.

            [true] by default, and it can only bite where [learning.extract.terms] is on,
            which is not the shipped default -- so this changes no shipped
            configuration and exists because it may be what makes that flag
            affordable.  A sort test was tried first and is WORSE for the same
            benefit: it drops every datatype term, and a predicate over a
            datatype wants the testers and equalities built from one.  What this
            keeps that a sort test would not is a datatype term involving a
            parameter, [is_cons (tl x)] and the like. *)
    max_terms : int option; [@default None]
        (** at most this many terms in the qualifier learning's vocabulary, per
            predicate, smallest first.

            The vocabulary is every compound non-Boolean top-level term of every
            qualifier the predicate has, and it was unbounded.  Measured over ten
            predicates it is 4, 6, 8, 8, 8, 12, 14, 15, 44 and 100 terms -- a
            factor of twenty-five -- which is why the bound is per predicate and
            not global.

            [None] by default, which is the vocabulary as it was.  What it does
            and does not buy is measured, over 37 files, three settings and three
            builds of one logic that differ only in where the fresh-name counter
            starts, one run per cell with the address layout pinned.  There are
            two regimes and this field addresses one of them.  Where it bites
            (18 files with more than twenty terms) switching the vocabulary on
            costs 1.73x wall and a bound of twenty costs 1.21x, so it recovers
            about seventy per cent of the cost and loses no answer.  Where it is
            inert (19 files with twenty or fewer) the vocabulary costs 3.81x and
            the bound necessarily costs the same -- and every answer lost in the
            whole sweep, four of 57 runs, is in that half.

            So the bound is worth having for cost and is NOT the remedy for the
            lost answers: on the file that loses its answer outright, a bound of
            ONE loses it too.  Size is not what is expensive there; having any
            vocabulary at all is, because these terms reach the hypothesis space
            and not only the learning.  See the comment at the extraction itself.

            Smallest first because a term's size is the only ordering available
            without asking what the failure was about, and a smaller term is
            cheaper for the affine templates the learning fits.  It is
            deterministic, which matters: the set's own order is by the names
            inside the terms, and those move whenever a fresh variable is drawn.
        *)
  }
  [@@deriving yojson]

  (** which blame reaches the structure growth when the qualifier learning
      fails *)
  type blame = {
    (* ACTS ON LEVEL 3 of the failure policy -- what the structure growth is
       told to grow, when the qualifier learning of level 2 has failed.

       After this many consecutive unsat cores whose labels blame neither the
       coefficients nor the constants, blame them anyway.  The shape search
       reacts only to the labels the core carries, so a bound that no core
       mentions is never raised however long the search runs.  0 is off, and
       the constants are relaxed 500 times more rarely than the coefficients,
       a ratio taken from the work this comes from rather than measured here.
       "The coefficients" of an unknown are what its own template names so
       ([Template.Function.Type.coeff_labels], likewise constants): every
       template kind is relaxed, each with its own labels, and only for a
       bound the template in use (the latest candidate search's query) states
       no constraint for -- where the bound was a labelled constraint that
       search's core could have named and did not, the core is believed and
       the bound stays ([Template.Function.relax_starved]).

       A LAST RESORT, and measured not to be aimed at the cause.  Probing
       where those two labels are *produced* rather than where they arrive:
       the main synthesis call emits neither, ever, because the array
       template's ordinary arm asks for zero affine atoms with no bounds, so
       no such constraint exists for a core to name; the only producer is the
       last of the five unsat-core attempts, which does carry them, rarely --
       once in one benchmark's whole run, four times in 157 in another.  So
       the labels are scarce rather than missing, and forcing one in makes
       the search raise a bound the template it will next generate does not
       use.  Before reaching for this, ask instead whether that arm should
       have affine atoms at all: without them an array predicate can only say
       disjunctions of the qualifiers it is handed. *)
    force_after : int; [@default 0]
    (* ACTS ON THE HANDOVER FROM LEVEL 2 TO LEVEL 3: when no qualifier-learning
       attempt succeeds, which of their blame maps reaches the structure
       growth.

       When no unsat-core attempt teaches a qualifier, which attempt's blame
       drives the template widening.  [false], the default, uses the **last**
       attempt's map and discards the other five -- including the one from the
       template actually in use, which is what the [ToDo] in the loop below
       names.  [true] unions them all per predicate.

       It is off because it is measurably *inert*, not because it costs
       anything.  Instrumented, the union was compared with the last attempt's
       map at every firing -- 66 firings over fifteen CHC files -- and they were
       **identical every time**.  Two reasons, and both are worth knowing before
       changing this: the five variant templates are built over the same
       hypothesis space and the same examples, so their cores blame the same
       predicates with the same labels; and the primary template's extra blame
       is [Qual], which the label-to-action table in the array template maps to
       **no action at all**.  Consistent with the corpus differential, which
       found 0 verdict disagreements and no answer gained or lost over 120 files.
       (That run also reported 1.13x wall.  With the maps identical the merge
       cannot be its cause, and no same-binary control was taken for it, so that
       number says nothing and is not a reason for anything.)

       So the [ToDo] this answers describes a real gap in principle -- the map
       from the template actually in use is among the discarded -- and an
       unobservable one in practice.  Whoever makes [Qual] act should measure
       this again, because that is what would make the primary map carry
       something the variants do not. *)
    every_attempt : bool; [@default false]
  }
  [@@deriving yojson]

  (** when the shape grows beside the qualifier learning *)
  type widen = {
    from_core_after_timeout : bool; [@default false]
        (** when every qualifier-learning attempt of a failed round came back
            without a qualifier and the last one's labels are [TimeOut] alone
            (that attempt's query timed out), grow the shape from the latest
            earlier core that blamed something -- an earlier attempt's, or the
            candidate search's own -- instead of from the timeout, which no
            template module acts on, so the shape would never grow.  Off,
            nothing changes. *)
    shape_with_learning : bool; [@default false]
        (** grow the structural parameters in an iteration where the qualifier
            learning DID learn something, as well as in one where it did not.

            The synthesizer has two moves when it cannot fit its examples --
            enlarge the vocabulary a candidate may use, and enlarge the shape it
            may take -- and they are not symmetric.  Learning reports whether it
            changed anything; growing the shape is unconditional and its only
            failure is a template leaving a bound that is unset in every shipped
            configuration.  So "try the other one first" names no program, and
            the shipped policy -- spend the whole vocabulary budget, then take
            one structural step -- is the only order the asymmetry admits.

            This is the alternative that is well defined: take both moves on
            every failure, so that neither budget is spent before the other.  It
            matters because the ratio is otherwise a consequence rather than a
            choice: measured over four files of one corpus, learning fires 21
            times against 4 failures on one and 5 against 86 on another, so a
            policy that ties the structural budget to learning's failures hands
            those two wildly different budgets.

            [false] by default, which is the behaviour this phase has always
            had.  Which policy is better is a question about a corpus and not
            about this code, and nothing here answers it. *)
  }
  [@@deriving yojson]

  (** qualifier learning from unsat cores (whether cores are computed and
      learnt from, [compute_ucores] and [learn_quals_from_ucores], and the
      [update_strategy], stay at the top level, where batch drivers locate
      this record by them) *)
  type learning = {
    extract : extract; [@default Common.Util.config_default extract_of_yojson "{}"]
    reduce_quals_terms : bool; [@default false]
    (* Keep, of the qualifiers learned from an unsat core, only those whose
       free variables are the predicate's parameters.  The learned solution of
       a celled template comes back read as [forall j. phi(x, j, a[j])], and
       taking its atoms strips the quantifier, leaving [j] free under a name
       drawn afresh at every round.  Such an atom can enter no hole -- the
       template generators keep only the qualifiers over the parameters they
       build a template on -- so it adds nothing to the space; but being renamed each round it is never
       equal to one already held, the "nothing new was learned" test never
       fires, and the round never reaches the step that widens the template's
       shape.  A celled run was measured spending a whole 30 s budget in one
       round this way, the qualifier count of one predicate climbing from 82
       to 322 with no growth.  Dropping them changes when the shape grows and
       nothing the template can say, so it cannot bear on the soundness of a
       verdict.  Where the learned solution binds no variable of its own --
       a template with neither cells nor quantified index variables -- no atom
       has such a variable and the switch changes nothing.  On by default:
       over 162 Rust-derived inputs at 120 s it gained answers and lost none. *)
    ucore_params_only : bool; [@default true]
    blame : blame; [@default Common.Util.config_default blame_of_yojson "{}"]
    widen : widen; [@default Common.Util.config_default widen_of_yojson "{}"]
    yield_after_failures : int option; [@default None]
        (** return [Yield] after this many consecutive rounds in which the
            examples could not be fitted and the templates were grown instead.
            [None], the default, never yields, which is the behaviour this phase
            has always had: its only other exits are a candidate and a shape
            bound that is itself unset by default, so a synthesis that cannot fit
            the examples spins inside the phase and the later phases stop running
            -- measured at 706 candidate searches against 9 completed rounds on
            one input.  Yielding hands the round on so that validation, labeling
            and resolution run on what is already known; resolution derives new
            examples without needing a candidate, and it is reached only when
            this phase returns. *)
    separate_examples : bool; [@default false]
        (** when no qualifier-learning attempt of a failed round learned
            anything, and the round's unsat core holds a ground positive and a
            ground negative example of one predicate on which every qualifier
            of that predicate agrees, add the atoms that tell the two apart
            ([SeparatingQuals.atoms]) and search again, instead of growing the
            shape.  A Boolean combination of qualifiers that agree on two tuples
            agrees on them too, so growing the shape cannot fit such a pair; the
            measured shape of the failure is a predicate over a record whose
            integer fields no qualifier reads, the template widened one disjunct
            a round to about a hundred while the refutation waited behind it.
            Only the hypothesis space changes.  [false], the default, grows the
            shape as before. *)
    canonical_bool_quals : bool; [@default true]
        (** a qualifier learned WHOLE from an unsat core (the boolean
            strategy, [learn_whole_formula]) whose free variables are at most
            eight booleans is replaced by the canonical disjunctive form of
            the same function ([BoolCanon.canonical_formula]).  Each such qualifier
            is a disjunction of conjunctions of boolean qualifiers, earlier
            learned ones among them, and is otherwise never reduced, so
            learned qualifiers nest: on a relational product whose four
            boolean arguments the template must separate, candidates grew to
            fifteen thousand boolean literals over those four variables, which
            every validation question and synthesis query then carried.  The
            replacement states the same function, so the qualifier's meaning
            and the hypothesis space are unchanged; a learned qualifier
            equivalent to a known one is now recognised as known.  [true] is
            the default (an exact rewrite: on every input where it acted the
            answer stayed the same, and validation and synthesis got faster);
            [false] keeps the learned formula as it is. *)
    qual_novelty_modulo_equiv : bool; [@default false]
        (** decide whether a qualifier learned from an unsat core is new up
            to equivalence ([qual_novelty_key]) rather than structurally: its
            boolean quantifiers expanded into their two instances, simplified,
            normalised and its bound variables renamed canonically, and a
            qualifier that is then constant or closed is not new at all.  A
            structural test counts every renaming of a bound variable and
            every absorption variant as new, so the learning step can succeed
            at every round with a qualifier equivalent to one already held,
            and the round never reaches the step that grows the template's
            shape: measured on one input, about 680 learned qualifiers, all
            equivalent to [false], in one CEGIS iteration with the number of
            disjuncts stuck at one.  The qualifiers it rejects are equivalent
            to held ones or constant, so the hypothesis space -- Boolean
            combinations of the qualifiers -- is unchanged; what changes is
            when the shape grows.  [false], the default, keeps the structural
            test. *)
  }
  [@@deriving yojson]

  (** how a substitution into a constraint names bound variables *)
  type rename_on_capture = {
    (* [true]: a hole whose body reads the hole's parameters (a qualifier kept
       symbolic -- route (a), the sort-variable, exact-head, exact-step and
       shared-parameter readings) is substituted into an atom's constraint by
       [Logic.Term.subst_rename_on_capture], one traversal that reduces an
       application by all its arguments at once and renames a binder only
       where it could capture, instead of [Logic.Term.subst], which renames
       every binder it passes and reduces one argument at a time.  The two
       results are alpha-equivalent (the stated contract of both), so the
       constraint is the same up to the names of bound variables; fewer fresh
       names are drawn, which moves later names and so individual CEGIS runs.
       [false], the default, substitutes as before. *)
    holes : bool; [@default false]
    (* [true]: the other substitutions of constraint generation -- the
       predicates' templates into an example atom, a clause's grounding
       substitution into its disjunction (whole, or per atom share), and the
       shared-parameter reading's renaming and grounding -- are done by
       [Logic.Term.subst_rename_on_capture] instead of [Logic.Term.subst].
       Each of these terms and maps is beta-normal (templates are lambdas over
       hole applications, groundings map variables to closed terms), which is
       the precondition under which the two are alpha-equivalent; so every
       constraint is the same up to the names of bound variables.  [subst]
       renames every binder it passes with a traversal of its body and
       reduces a template applied to n arguments one argument at a time;
       this does one traversal and draws a fresh name only where a binder
       could capture.  [false], the default, substitutes as before. *)
    cgen : bool; [@default false]
  }
  [@@deriving yojson]

  (** how parametric example atoms and example clauses become synthesis
      constraints (the strategy, [pex_strategy], stays at the top level,
      where batch drivers locate this record by it) *)
  type parametric = {
    fn_goal_constraint : fn_goal_constraint; [@default Existential]
    fn_goal_result : fn_goal_result; [@default Substitute]
    (* [true]: for a *parametric* example atom, do not decide the qualifier
       holes from the truth table on an instantiated copy of the atom; keep the
       qualifiers themselves, applied to the atom's symbolic arguments, so that
       the solver decides them together with the template parameters.  Use with
       [pex_strategy = Quantify], which then binds the parameters that the
       qualifiers mention.  The default [false] keeps the behaviour of forcing
       the holes through the ground truth table, which is provably relatively
       incomplete: there are satisfiable problems it cannot solve and this
       route can.  Ground atoms are
       unaffected either way. *)
    symbolic_holes : bool; [@default false]
    (* [true]: in an example clause, an atom that shares a parameter of a sort
       variable or of a sequence with another atom of the clause is read
       EXACTLY -- its qualifiers kept symbolic, as for the parametric atoms
       above -- with each such parameter one universally bound variable across
       the clause, instead of through that atom's own truth-table row.  The
       row grounds the atom's parameters apart from the other atoms', so a
       candidate that satisfies the clause only through the implication (the
       body atom forces what makes the head true) is rejected at every shape.
       The constraint this builds lies between the per-atom reading and the
       clause, and it is used only when it quantifies no sequence after the
       lengths and literal-index reads of each sequence are abstracted;
       otherwise the per-atom reading is kept ([SharedParams]).  On the cell
       route an atom's celled copies count as that one atom, and only one copy
       of it is read exactly; a read of a literal sequence past its length is
       bound universally, since the theory leaves its value open.  On by
       default: on the CHC and Rust-derived inputs it answered a few more
       files than the per-atom reading (205 against 204 of 232, and 58
       against 56 of 85 cell and sequence inputs); of the files it answered
       less often, four are ones on which it provably does nothing (draws)
       and one answers only at the edge of its budget.  On inputs with no such
       parameter its only effect is allocation. *)
    symbolic_shared_params : bool; [@default true]
    (* [> 0]: in each example clause's synthesis constraint, a positive
       existential (negative universal) that binds a sequence is replaced by
       the disjunction (conjunction) of its instances at the sequence and
       integer literals of its body, their prefixes and suffixes, one literal
       equal to none of them, and the enclosing binders of each other sort, when
       there are at most this many instances ([Ast.SeqExistInst]).  The
       constraint becomes stronger, never weaker: a candidate it yields
       satisfies the examples, and a candidate it excludes may be lost.  It is
       for a guard quantifying over sequences, whose existentials under the
       example's universals left one synthesis query undecided at 100 s where
       the rewritten query answered in half a second.  [0], the default,
       leaves every constraint as it is. *)
    seq_exist_instances : int; [@default 0]
    rename_on_capture : rename_on_capture;
        [@default Common.Util.config_default rename_on_capture_of_yojson "{}"]
    (* [true]: sets [Logic.Term.freshness_by_index] for the whole process
       when this synthesizer is built (never back to [false]): every
       substitution decides that a drawn bound name is new by the largest
       generated number spelled in its input and map, remembered per term,
       and builds the set of every spelled name only for a draw that number
       cannot decide.  Exact: the names drawn, and so every term built, are
       the same as with [false] (the argument is at
       [Logic.Term.substitution_freshness]); only the work differs.  Why:
       constraint generation substitutes the same hole and template lambdas
       into every atom, and each substitution re-read those lambdas and put
       every name met into a balanced set.  [false] censuses as before.  On
       by default (an exact speedup; no verdict changed where it acts). *)
    freshness_by_index : bool; [@default true]
    (* Build a clause's constraint by keeping its quantifier structure and
       handing it to a solver for quantified formulas, instead of evaluating
       each hole against the truth table.  Off by default; see
       [replace_concrete_clause_with_QSAT], which is unfinished work preserved
       from an abandoned branch. *)
    qsat_clause_constraints : bool; [@default false]
    (* Let the solver choose each template's quantifier prefix -- which of its
       index variables are universal and in what order -- instead of taking
       the [forall i_1..i_n] the template generated.  It needs a template that
       binds indices ([number_of_quantifiers_per_array]) and the clause
       constraints to carry the marker ([parametric.qsat_clause_constraints]); with
       neither it has nothing to choose and nothing changes. *)
    quantifier_prefix : bool; [@default false]
    (* [true]: an example clause with two or more parameters of one sort
       variable also asserts that the sort's carrier has that many distinct
       elements ([exists q_1..q_k. distinct q_1..q_k], one per sort variable).
       Without it the synthesis query may be satisfied in a model whose
       carrier has one element, where every parameter of that sort is equal
       and an example such as [u <> 0 \/ $1 = $2] -- a clause whose
       distinctness sits in its own body, not in an atom's condition, so the
       condition witness below does not see it -- imposes nothing: the same
       refuted candidate is proposed for ever.  Sound in both directions: a
       genuine solution holds in every carrier, in particular in one with k
       elements, so the conjunct excludes none; it only rules out the
       carriers on which the example is vacuous.  Off by default. *)
    svar_carrier_witness : bool; [@default false]
  }
  [@@deriving yojson]

  (** how the cell expansion reads an example clause's BODY atom whose
      sequence argument is open (its elements not stated by the term, such
      as a parameter or a dummy constant concatenated with literals):
      [Sentinel_only] offers the sentinel cell alone, which demands the
      candidate false at the sentinel for every value of the open part and
      so is stronger than the example; [Ground_instance] grounds the open
      part at the empty sequence throughout the clause, an instance of the
      example whose cells cover every position, and drops the clause from
      the celled query when no such instance exists *)
  type open_body_sequences = Sentinel_only | Ground_instance
  [@@deriving yojson]

  (** the cell route's settings of the solution template *)
  type cells = {
    (* The same for the HEAD atoms, and it is sound for the opposite reason.
       A head atom asserts [forall j. phi], so phi at every candidate cell is a
       conjunction of consequences -- each implied by what the example says --
       and it is strictly the better approximation, where on the body side
       exhausting was about not being *wrong*.  Left sampled, a head atom
       constrains the candidate at one cell out of six, which is most of why a
       celled run can find a candidate every round and never converge: the
       demand it satisfies is far weaker than the example it came from, so the
       validator refutes it and the loop pays a round for one more cell.

       A conjunction over head atoms is separate CLAUSES, not more atoms in
       one, because several positive atoms of one clause read as a
       disjunction. *)
    positive_exhaustive : bool; [@default false]
    (* Offer, as candidate cells, the integer ARGUMENTS of the example atom
       itself and their two neighbours, beside the indices read off the array.

       The candidates otherwise come from the array a counterexample carries --
       every index it stores, the neighbours of each, and 0..5 -- and a
       constant array stores nothing, so an invariant quantified over a range
       that does not start near zero has no candidate that can be its witness.
       Measured: on [forall j. 10 <= j <= i -> a[j] <= bound] the negative
       example is [I(const 0, 10, -1)], whose only witness is j = 10, the
       candidates are 0..5, and the body side then asks for falsity at six
       cells where the intended invariant holds -- so the examples reject the
       answer and no amount of vocabulary or shape can recover it.

       The predicate's own arguments are where a loop bound is: the invariant
       takes the index it is quantified up to.  This is the cheap half of
       reading the indices off the clause, which is what the design asks for
       and what an example cannot do, since it records the predicate's
       arguments and not the terms its clause read the array at. *)
    candidates_from_args : bool; [@default false]
    (* ... and whether that widening applies to the HEAD side as well as the
       body side.

       The candidate set decides two things at once and they pull in opposite
       directions.  On the body side it is a disjunction -- false at one of
       these -- so a wider set is a WEAKER demand and is what lets a witness in.
       On the head side it is a conjunction -- true at all of these -- so a
       wider set is a STRONGER demand and a heavier query.  Widening it is
       therefore not an improvement but a trade, and it was measured as a clean
       one: taking the atom's own integer arguments as candidates, five runs a
       side, a prefix-bound invariant answers 5 of 5 without it and 0 of 5 with
       it, while one quantified over a range starting at 10 answers 0 of 5
       without and 5 of 5 with.

       Off, the widening is confined to the body side: the head keeps the
       narrow set it had, which is sound because every cell it asks about is
       still one the example's universal implies, and the body gets the wide
       one, which is sound because a disjunction over more cells is weaker.
       There is no reason the two must agree, and a swap is the evidence that
       they should not. *)
    (* Leave a HEAD atom's cell columns as PARAMETERS instead of sampling
       values for them.  Under the concretization a head atom says
       [forall j. P#(j, a[j], x..)], and every choice of sampled j is a
       consequence of that rather than the thing itself, so a candidate that
       holds at the sampled cells and fails elsewhere satisfies every
       constraint the synthesizer was given, is refuted by the validator, and
       comes back as the SAME example: on a two-array input 767 of 801
       counterexamples in one run were one example, while the candidate space
       was nowhere near exhausted.  With the columns left as parameters the
       constraint IS the universal statement -- exact rather than a better
       heuristic -- and the value column is not free either, it is the read
       [select a j] against the counterexample's own array, so nothing is
       invented.  The BODY side must stay ground: its demand is existential
       (some cell falsifies the atom), and a parameter there would read as
       "false at every cell", which is stronger than the example says and
       rejects correct solutions. *)
    (* Offer, as candidate cells, the indices at which the validator's own
       model found a celled candidate to fail.  The abstraction otherwise
       guesses its indices from the array -- stored indices, their neighbours,
       a small prefix -- and an input whose witness is outside that set can
       never be pinned, however many rounds run.  The index is computed one
       phase away and discarded there; [Validator.Config.examples.record.cell_witnesses]
       is what stops discarding it, and both switches are needed for either to
       do anything. *)
    (* Instantiate an array-sorted parameter of a parametric example at an
       array that VARIES, instead of at the dummy.

       An example with parameters means "for every instantiation satisfying the
       condition", so making it ground is a free choice among the values the
       condition admits -- and the dummy for an array sort is a CONSTANT array,
       [const d], which is the one value a learner that reads what the array
       holds can learn nothing from: it holds the same thing at every index, so
       no example over it distinguishes one index from another, and an invariant
       whose content is a relation between indices is unreachable from such
       data. Measured on an input written for exactly that kind of invariant,
       the dominant example is parametric in both arrays and 159 of 337 head
       expansions read [const 0] twice.

       The substitution is applied only to a parameter the example's condition
       does not mention, so the condition's truth at the instance is unchanged
       and the example stays usable; and each parameter gets a different array,
       since giving two of them the same one makes any equation between them
       hold for the wrong reason. *)
    (* How many ground instances one parametric example yields when the
       grounding above is on.  One is a CONSEQUENCE of the example, not the
       example, so a learner may fit the array it was shown and fail on the
       next one -- a hazard the dummy has too and which is merely invisible
       there, since a candidate fitted to a constant array is fitted to
       something that says nothing.  Every instantiation the condition admits
       is sound, so k of them cost nothing in soundness and leave the learner
       constrained by what they have in common, which is the statement.  The
       instance index is applied UNIFORMLY across a clause, because a clause's
       parameters are its atoms' union by name and mixing two instances in one
       clause yields a clause the original does not imply. *)
    array_instances : int; [@default 1]
    varying_array_instances : bool; [@default false]
    (* How many leading indices a varying array actually varies at.  It is a
       number rather than a constant because it is the one place the example
       side and the candidate side can disagree without saying so: the cells a
       candidate is examined at are every stored index with its two neighbours
       and a fixed prefix, so storing at three indices leaves the offered cells
       beyond them reading the array's default -- constant, at exactly the
       indices the abstraction will look. Three is what this did before and is
       kept as the default so the field changes nothing until it is set. *)
    varying_array_width : int; [@default 3]
    (* The sequence counterpart of [cells.varying_array_instances]: ground an
       example clause's parametric SEQUENCE parameters, before the cells are
       read, at a short non-empty literal whose elements differ, instead of
       leaving them to the dummy.  The dummy of a sequence parameter is a
       symbolic constant, whose elements the cell reader cannot state, so the
       atom offers no cell; and where a clause fixes nothing about a sequence
       the cheapest value is the empty one, which offers none either.  The
       literal has [cells.varying_array_width] positions (more to cover the
       clause's integer arguments under [cells.varying_array_at_args]) and at
       most as many as the cell reader offers, so no cell is past its length.
       Sound for the same reason as the array side: any instantiation of a
       parameter no condition mentions is an instance, hence a consequence.
       Uses [cells.array_instances] instances, as the array side does.  Off by
       default. *)
    varying_sequence_instances : bool; [@default false]
    candidates_from_arg_sums : bool; [@default false]
    (* Where [cells.candidates_from_args] offers each integer argument and its
       two neighbours as a candidate cell, also offer the pairwise SUMS of the
       integer arguments.  An invariant [a[k] = b[i+k]] is checked at [k] and at
       [i+k]; the arguments give [k], and without the sums [i+k] is offered only
       if it happens to be stored or in the short prefix -- which on the input
       that asks for it, whose counterexamples carry indices in the thousands,
       it never is.  Only acts where [cells.candidates_from_args] does.
       Measured over 43 cell-route inputs at 30 s: it fires (a cell at [i+k]
       on about a quarter of the celled atoms of the input that asks for it),
       and costs answers -- 21 answered against 23, where the arguments alone
       give 20 -- because every extra candidate multiplies the two-array
       product and heavier synthesis rounds are what that input is short of. *)
    varying_array_growing : bool; [@default false]
    (* Whether the values a varying array stores are drawn from a range that
       grows with the CEGIS round.  Off, they are [seed + n] -- small, and the
       same on every round -- so a candidate that bounds an array's contents by
       a constant fits every grounded instance it is shown and is refuted only
       by the validator, one constant at a time.  On, the [n]-th stored value
       at round [r] is [(seed + n) * (r + 1)], negated at odd [n], so the
       contents spread in both directions as the loop proceeds; and the
       default, read at every index not stored, is nonzero and grows too, with
       its sign alternating between the instances [cells.array_instances]
       asks for, so that a bound of the contents by zero does not fit both
       instances at an index neither stores.  Every third instance gives all the array
       parameters of a clause the SAME array: an atom that must hold for every
       pair of arrays must hold for a pair of equal ones, and without such an
       instance a disequality between two arrays' cells fits every grounded
       head, since arrays seeded by different names differ everywhere.  Every
       instantiation of a parametric example is a consequence of it, so the
       choice of values is sound whatever it is; it decides only what a value
       bound must survive.  With [cells.expansion_cache] on, an expansion
       stored at one round keeps that round's values. *)
    varying_array_at_args : bool; [@default false]
    (* WHERE a varying array varies.  Off, it is the leading indices
       [0 .. width-1], whatever the example is about.  On, it is the integer
       argument values of the clause's atoms and their pairwise sums -- the
       indices an invariant relating two positions, [a[k] = b[i+k]], reads at
       -- falling back to the leading indices where the clause has no integer
       argument.  A dummy that varies at 0-2 while the relation is about
       [k] and [i+k] gives the learner varying arrays that still say nothing
       about the relation.  The indices are the clause's, so every atom of a
       clause grounds a parameter with one array, as soundness requires.
       Measured over 43 cell-route inputs at 30 s: one answer gained and one
       lost, no disagreement.  Where the parametric example the dummy serves is
       a base fact with its counter at 0 -- the common case -- the only integer
       argument is 0, so this varies the array at a single index and cannot
       inform an invariant about index relations there. *)
    candidates_below_zero : int; [@default 0]
    (* How many negative indices, [-1] down to [-m], an integer level offers
       beside what the array offers.  The array's offer is every stored index,
       its two neighbours and the prefix [0 .. 5], so over a constant array --
       which is what a solver returns for an array it is free to choose -- no
       cell is below zero.  A head atom is then demanded true at non-negative
       cells only, a candidate that is false at every negative index satisfies
       it, and the validator refutes that candidate at [-1], one example at a
       time.  Two negative indices, rather than one, give a pair of cells over
       two arrays both orders below zero, which is what a relation between two
       indices ([k = j + i] at [i = 0]) distinguishes.  Sound in both
       directions: an offered cell is an instance of the atom's own universal
       on the head side and one more disjunct on the body side. *)
    candidates_from_cell_values : int; [@default 0]
    (* How many integer VALUES held by an example atom's OTHER celled arrays and
       sequences -- the values at the cells those offer, for a sequence its
       elements at the in-range positions it offers -- an integer index level
       of each array also offers, deduplicated, at most this many; [0] offers
       none.  An invariant that reads one array at a value another holds,
       [q(c, v[k])] with [v] a sequence, is checked at the cell [(c, v[k])],
       and the default offer (stored indices, neighbours, [0..5], integer
       arguments) holds [v[k]] only by luck: where it is missing, a reachable
       state differing from the example only at that cell agrees with it on
       every offered cell, and the goal example then excludes every solution.
       Applies to the exhaustive expansion (body and head) and to the default
       cells of the goal-read expansion, not to the sampled path.

       It changes only WHICH instances an example offers, i.e. which cells the
       synthesis query sees, so it cannot make a verdict unsound: every cell is
       a true index and value of the counterexample's array, an offered cell is
       an instance of the atom's universal on the head side and one more
       disjunct on the body side, and a candidate is still validated against
       the concrete counterexample.  The trade: a weaker demand on the body
       side and a stronger one on the head side, and more instances -- with two
       arrays the product grows by up to this many per level -- so larger
       synthesis queries and more atoms past [cells.product_bound]. *)
    witness_indices : bool; [@default false]
    head_parametric : bool; [@default false]
    (* Which form the parametric head takes.  [true] writes the value column as
       the read against the counterexample's own array, which is the statement
       itself and is measured UNUSABLE -- the synthesis query becomes
       [exists holes. forall j. phi] and the two inputs that answered 4 of 4 and
       5 of 5 give no verdict at 90 s.  [false] splits the domain instead: the
       array is a constant plus finitely many stores, so the stored indices are
       covered by the ground expansion and only the complement needs a
       quantifier, where the value column is the array's DEFAULT and no longer a
       term in [j] at all.  For one cell column the split is exact; for several
       it covers the tuples whose components are all outside the stored set and
       is a weakening on the mixed ones, which is still stronger than sampling.
       Kept as a switch rather than deleted because the two forms answer the
       same question and only a measurement separates them. *)
    head_parametric_full : bool; [@default false]
    (* Neither form above states its head exactly, whatever [pex_strategy]
       says, and for one reason: a template hole is replaced by the truth
       table's value of each qualifier at the atom's ROW, and the row of a
       parametric atom is taken after [ExAtom.instantiate] has put every
       parameter -- each cell index among them -- at its default point.  The
       universal [Quantify] wraps round the clause then binds variables no hole
       mentions, and a head [forall j. P#(j, a[j], x..)] is asked only at
       [j = 0].  On top of that the example's own array parameters are grounded
       before the cells are read.  A candidate true at index 0 and false at 1
       satisfies such a constraint, the validator returns the same parametric
       example, and the loop repeats it round after round.

       With this on, the head of a clause that has one parametric head atom and
       no body keeps the example's parameters as variables, reads each cell
       against the atom's own array argument ([CellArray.exact_parametric_cells])
       and evaluates every hole at that atom SYMBOLICALLY -- the qualifier is
       left as a formula over the parameters, not looked up in the table -- so
       under [Quantify] the constraint is [forall p j. phi(t(p), j, t(p)[j])],
       which a candidate satisfies exactly when its read-back satisfies the
       example.  Under any other [pex_strategy] the parameters are substituted
       by their defaults again and this buys nothing.  A clause of any other
       shape, or an atom whose array is a sequence, keeps the paths above. *)
    head_exact : bool; [@default false]
    (* Keep the guard of an example atom whose every parameter the default
       instance turned into a dummy constant.  The instance [cond => P(t)] at
       those constants still has [cond] over them, and a dummy constant stands
       for any element, so [cond] is not decided there: [$1 <> $2] becomes
       [dummy_$1 <> dummy_$2].  With this off the cell expansion reads such an
       atom as the bare [P(t)], which demands [P] also where the constants are
       equal -- more than the example says, so a true solution can violate the
       synthesis constraint.  The candidates are still validated, so this
       costs solutions and never soundness.  On, such an atom is expanded from
       its parametric form, with the parameters and the guard it had. *)
    keep_instance_guards : bool; [@default true]
    (* The exact form of a STEP example, [N(u1) => P(u2)] with one celled
       atom on each side, where [N] and [P] are read back as
       [forall j. phi(x.., j, a[j])].  Its meaning is
         (forall k. phi_N(x1, k, t1[k]))  =>  forall j. phi_P(x2, j, t2[j]).
       The head is a universal demand, so its cell indices stay variables [j],
       bound universally whatever [pex_strategy] says.  The body is a
       universal premise, so it is instantiated: at the head's own indices [j]
       (the FRAME instance, through which a cell the step does not touch
       carries its fact across) and at the integer arguments of the two atoms
       and their pairwise sums (standing in for the indices the step clause
       reads), every tuple of those being one more body atom of the same
       clause.  Instantiating a premise only weakens it, so a candidate that
       meets the result meets the example exactly, and the validator cannot
       return that example against it again.  In the other direction nothing
       is lost for a solution of the problem whose candidate is extensible (a
       partial array meeting the instances extends to a total one meeting the
       universal), provided the clause reads its arrays only at indices in
       that set.  The ordinary expansion samples the body's indices without
       the frame instance and is neither a weakening nor a strengthening of
       the example.  Arrays are read at symbolic indices through their
       concrete [store] chains, so the query stays over integers.  Any other
       shape -- a sequence, a curried array, more than one atom on a side, a
       product of instances past [cells.product_bound] -- falls back to the
       ordinary expansion. *)
    step_exact : bool; [@default false]
    (* With [cells.step_exact], write each instantiated group of hole
       entries of an exact step example once ([PCSatCommon.HoleNaming]): a
       hole's entries are grouped by the argument positions their qualifiers
       read, each group instance (hole, positions, the arguments there) gets
       a fresh Boolean name and each compound argument of an atom read by
       route (a) a fresh name of its sort, the holes' bodies become
       conjunctions of names, and the clause binds each name it reaches
       universally with the disjunct [name xor definition] or
       [name <> definition].  The constraint is EQUIVALENT to the one with
       the hole bodies written out, so the synthesis query has the same
       models over the template parameters and the candidates are unchanged;
       the names are bound inside the constraint and reach no model.  Such
       an example has dozens of atoms differing in one cell, each
       instantiating every hole entry with its [ite] and [store] chains
       copied into each qualifier occurrence: one example's constraint was
       0.5-1.2 million nodes before conversion, and 0.16-0.26 million with
       the names.  Applies where the template applies each hole to its own
       parameters only, and to a constraint read under [Quantify] or
       [InstDefault] (not the shared-parameter reading); elsewhere the
       constraint is built as before. *)
    step_exact_name_groups : bool; [@default false]
    (* Expand the body atom of a GOAL example -- an example clause with no
       positive atom -- at the cells its own clause read, when the validator or
       the resolver recorded them ([Validator.Config.examples.record.goal_reads],
       [SMTResolver.Config.goal_reads]; the reads are kept in the side
       table [GoalReads], never in the example).

       Under the read-back [N(x, a) := forall k. phi(x, k, a[k])] a goal
       example [N(t)] means [exists k. not phi(t, k, t[k])], and its synthesis
       constraint is the disjunction of [not phi] over some set of cells of
       [t].  Any such disjunction implies the example, so this switch cannot
       make the loop accept a candidate the example refutes.  What the set
       decides is whether a SOLUTION can meet the constraint: a reachable
       state agreeing with [t] on every offered cell excludes every solution
       from the round the example arrives.  The default offer (stored indices,
       neighbours, 0..5) misses the witness whenever the clause refutes the
       state far from it -- a read [b[i + k]] with a model's [i] in the
       thousands -- while the tuple of the clause's own reads is exactly the
       witness.  An exact record replaces the default cells by its read tuple
       (an array the clause does not read keeps its default cells); a record
       from a clause with a head is added to the default cells.  A record whose
       product, or the union over records, exceeds [cells.product_bound]
       falls back to the ordinary expansion. *)
    goal_at_reads : bool; [@default true]
    (* Offer a positive example's head, in the exhaustive expansion, also at
       the indices its refutations named: the index at which a candidate's
       read-back failed in the head of the clause that produced the example
       ([Validator.Config.examples.record.head_witnesses] records them, beside the
       example, in [GoalReads]).  Over a constant array the head is otherwise
       demanded at the prefix [0 .. 5] alone, so a candidate false only below
       zero or past it meets the example, the validator refutes it with the
       same point, and the loop repeats that round without end.  A head cell
       is an instance of the example's own universal, so an added cell is one
       more consequence of the example: it never excludes a solution, and it
       is never offered to a body atom.  Off, or with nothing recorded, the
       expansion is the one it was. *)
    head_at_witnesses : bool; [@default false]
    (* At most this many extra cell tuples per body atom of a GOAL example --
       an example clause with no positive atom -- beside whichever expansion
       the atom got (at the recorded reads, exhaustive, or sampled); [0] adds
       none.  From each tuple the expansion produced, a variant moves a
       sequence cell to another in-range position, and then one index level of
       an array cell: an integer level to a value the tuple's own cells hold,
       one of the atom's integer arguments, or one of [-1 .. -m] ([m] is
       [cells.candidates_below_zero], at least 1); any other level to a term of
       its sort the atom's arguments reach -- see
       [CellArray.goal_cell_variants].

       Why: the constraint of a goal example is the disjunction of [not phi]
       over its offered tuples, and a solution is excluded outright when the
       tuple where it fails is not offered.  Two shapes miss it: an invariant
       [q(c, v[k])] reading one array at a value a sequence holds fails at the
       pair (position [k], index [v[k]]), and an index bound [j >= 0] over a
       constant array fails only at a negative [j].  The exhaustive product
       falls back to one sampled tuple past [cells.product_bound], and the
       recorded reads name only the indices the clause read, so neither pair
       is offered by construction.  Every variant is a true cell tuple of the
       counterexample's arrays and only adds a disjunct to the example's body,
       so it cannot make a verdict unsound; it costs synthesis-query size. *)
    goal_value_variants : int; [@default 0]
    (* With [cells.goal_value_variants] on: order the variants so that those
       pairing an array cell's integer index with the value a sequence cell of
       the same tuple holds come before the limit cuts the list.  That pair is
       where [q(c, v[k])] fails, and it is two or three moves from a base
       tuple, so with several arrays and argument terms the plain order fills
       the limit before reaching it.  Order only: the variants are the same
       true cell tuples, so soundness is that of the field above. *)
    goal_linked_variants_first : bool; [@default false]
    (* With [cells.goal_value_variants] on: offer the variants to the BODY
       atoms of a clause with a positive atom too.  A step example
       [N(u1) => P(u2)] under the read-back [forall cells. phi] means
       [(exists cells. not phi_N) \/ P(u2)], and the expansion writes the body
       as a conjunction of [N] at its offered tuples, so every added tuple is
       one more disjunct [not phi_N] and only weakens the demand; the head is
       left as it was.  Why: a lower bound [j >= 0] on a produced value over a
       constant array fails only at a negative index the body never offers,
       and a step whose head's accumulator took that value then demands the
       bound's violation of every candidate that keeps the bound. *)
    step_body_value_variants : bool; [@default false]
    candidates_from_args_in_head : bool; [@default false]
    (* How many (index, value) tuples the exhaustive expansion may build for one
       atom.  It enumerates the PRODUCT of every array's candidates, because an
       invariant relating two arrays is refuted at a pair of indices and drawing
       each array's cell independently finds the witness only by luck; the
       product is therefore the point and also the cost.  Past the bound the
       atom falls back to the sampled path, which is weaker and sound. *)
    product_bound : int; [@default 64]
    (* Where a BODY atom's product is over [cells.product_bound], offer a
       sweep instead of one sampled tuple: every array held at the cell the
       sampler draws for it (the same draw, so the sampled tuple is among the
       offered ones) and each array in turn ranging over all of its candidate
       cells -- [sum_k |C_k| - (m - 1)] tuples for [m] arrays where the product
       has [prod_k |C_k|].  And an atom that declines no longer sends the
       clause's OTHER body atoms to sampling: each atom whose product fits is
       still expanded exhaustively.

       Why: body atoms are premises, so the offered tuples read as the
       disjunction of [not phi] over them, and one sampled tuple is the
       strongest such constraint -- it excludes every candidate that holds at
       that tuple even when it fails at another the exhaustive expansion would
       have offered.  An intended invariant relating a cell of one array to a
       cell of another at an offset is then excluded whenever the sample is
       not at that offset, and the template grows instead.  The sweep's
       disjunction contains the sample's and is contained in the product's, so
       the switch admits only candidates the sampled fallback rejected, and
       never one the exhaustive expansion would reject.  The head side is
       untouched: a head atom's tuples are separate demands, so sampling there
       weakens rather than strengthens. *)
    over_bound_sweep : bool; [@default true]
    (* The HEAD-side counterpart of [cells.over_bound_sweep], for the
       exhaustive head expansion ([cells.positive_exhaustive]): where a head
       atom's product of cell candidates is over [cells.product_bound], offer
       the sweep's tuples (the sampled tuple, and each array in turn ranging
       over all of its candidates with the others at the sample) instead of
       sending every head atom of the clause back to one sampled tuple.

       Contract.  Head atoms are demands, so each offered tuple is one more
       variant clause, and every tuple is a true cell (index, value) of the
       counterexample's arrays, hence an instance of the head's universal
       [forall j. phi]: the variants are consequences of the example, so a
       solution is never excluded, and the sweep contains the sampled tuple,
       so the demand is never weaker than the fallback's.  An atom whose
       product fits is expanded exhaustively as before; an atom that offers no
       cell, or whose sweep is itself over [m * cells.product_bound] tuples
       for [m] arrays, still sends the clause to the sampler.

       Why: a step counterexample [N(t) => P(t')] over two arrays, each storing
       a few indices, has a head product just over the bound (99 for 64), and
       one sampled tuple is rarely where the refuted candidate fails.  The
       candidate then meets every example the counterexample produced, the
       synthesizer proposes it again, and a repeat read as non-progress grows
       the template instead -- three to four disjuncts for an invariant that
       needs one, at ten times the synthesis cost per round. *)
    head_over_bound_sweep : bool; [@default false]
    (* Take the candidate cells from the atom's own integer arguments ALONE,
       instead of adding them to what the array offers.

       The two are different claims about where an index worth speaking about
       comes from.  The array's offer -- every index it stores, the neighbours
       of each, and 0..5 -- is a guess made without looking at the problem, and
       it is a product once there is more than one array: two arrays at seven
       candidates each is forty-nine tuples per example atom.  The predicate's
       own arguments are where a loop bound and an offset actually are, and
       they are the cheapest approximation of the design's intent, which is to
       read the indices off the CLAUSE.

       It is a narrowing and can therefore lose a witness the array's offer
       would have caught, so it is a switch and not a default; what it buys is
       the size of the product, which is measured to be what stops an input
       with two arrays. *)
    candidates_from_args_only : bool; [@default false]
    (* Give a predicate's SEQUENCE arguments cells as well as its arrays: a
       sequence of a scalar reachable from the parameters becomes a cell path
       with one integer index, its cells are the positions below its length,
       and a candidate learned over them is read back as [forall j. 0 <= j <
       seq.len s => phi(j, seq.nth s j, ..)], the range being the premise that
       makes every read denote something.  This setting decides the path list
       for the template as well as for the example expansion -- the array
       template is handed it and has no field of its own -- because the two
       must agree on which paths there are.  On by default: it changes the
       template of every predicate over a sequence under a cell chain, and
       nothing outside a cell chain. *)
    sequence_cells : bool; [@default true]
    (* With [cells.sequence_cells], give every sequence one extra cell, the SENTINEL
       at index -1 holding the element sort's plain constant, so that a
       candidate [phi] is read back as [phi(-1, d, x..) /\ forall j. 0 <= j <
       seq.len s => phi(j, seq.nth s j, x..)].  Without it every candidate is
       true on the empty sequence, and a counterexample making the predicate
       false there is met by none of them.  The same setting lets the
       template keep the qualifiers that speak of a sequence only through its
       length ([i < seq.len s]) when it otherwise keeps only cell qualifiers,
       since the sentinel instance is where such a fact is stated; the array
       template is handed it, as [cells.sequence_cells].  On by
       default; it changes nothing unless [cells.sequence_cells] is on. *)
    sequence_sentinel_cell : bool; [@default true]
    (* See [open_body_sequences].  Acts only with [cells.sequence_cells] and
       [cells.sequence_sentinel_cell] on, since without the sentinel an open
       sequence is refused before any cell is read.  [Ground_instance] by
       default: the sentinel-only reading can exclude every solution from the
       synthesis query, and the instance never does; [Sentinel_only] keeps the
       earlier reading for comparison. *)
    open_body_sequences : open_body_sequences; [@default Ground_instance]
    (* When a candidate learned over cells does not use one cell -- neither its
       index nor its value column occurs in the formula -- read the candidate
       back without that cell's universal, which is then vacuous.  The
       rewrite is an equivalence: [forall j. phi] with [j] not free in [phi]
       is [phi] over a non-empty index sort; with a sequence's range premise
       it is [phi] when the sentinel makes the premise satisfiable at [-1],
       and [seq.len s <= 0 \/ phi] otherwise.  What it changes is the query
       the validator hands to the solver: a candidate relating whole sequences
       with no cell in it is read back quantifier-free, where the unrewritten
       form nests one universal per sequence around it and the solver was
       seen not to return on a recursive clause over three such sequences.
       On by default. *)
    readback_drops_unused_cells : bool; [@default true]
    (* Keep only the tuples whose indices differ by one of the atom's own
       integer arguments, instead of every tuple of the product.

       This is the cheap half of the design's intent, which is to take the
       indices from the CLAUSE.  A clause relating two arrays does not mention
       an unrelated pair of indices: "this slice is that one from index i on"
       reads them at [k] and [i + k], so every tuple it names satisfies the
       relation the invariant is about, while a product is mostly tuples that
       do not.  Whether the relation or merely the size is what matters was
       unmeasured, and this is the switch that asks.

       It narrows the body side, so it can drop the tuple that would have been
       the witness and is a heuristic rather than a refinement -- the same
       standing as the candidate set it filters. *)
    tuples_related : bool; [@default false]
    (* Collapse the candidate indices of a CONSTANT array level into classes
       before the exhaustive expansion builds its cells.  Over such a level
       every cell holds the same value, so two cells differ only by their
       index, and two indices standing in the same order to every comparison
       the candidate space can make with the index column are
       indistinguishable to every candidate; one representative per class
       then states exactly what the whole list states, and the synthesis query
       shrinks by the rest.

       It is exact and not a heuristic, but only where the space's reading of
       the index column is known: every qualifier of the predicate's holes must
       compare the column linearly with terms the example fixes, and the
       template must not mention the column outside its holes -- an affine
       atom with synthesized coefficients separates any two integers.  Where
       either fails for an atom, that atom is expanded in full.  It is also
       not applied where [cells.tuples_related] filters a product of several
       arrays, since that filter judges pairs of concrete indices and a
       representative need not stand in the relation its class-mates do. *)
    collapse_constant_indices : bool; [@default false]
    (* The same collapse over a level that STORES values at some indices.
       Every candidate index that is not stored at such a level reads the
       level's default, so among the non-stored indices two cells differ only
       by their index, as over a constant level, and are collapsed by the same
       criterion; every stored index keeps its own cell, and a non-stored index
       is never merged with a stored one.  A level whose stored indices are not
       all integer literals, or with a function or a parameter array above or
       at it, is not collapsed.  It covers constant levels too, so it collapses
       them whether or not [cells.collapse_constant_indices] is set.  For the
       last level, whose non-stored cells all hold the default, the default is
       substituted for the value column when the forms are computed, so a
       qualifier comparing index and value together does not refuse the level
       merely because the stored cells hold other values. *)
    collapse_default_indices : bool; [@default false]
    (* Reuse an example clause's celled expansion across synthesis attempts
       instead of rebuilding it on every attempt, the unsat-core restarts
       included, which re-expand the same examples many times over.  Only an
       expansion that drew nothing from the cell sampler is reused, so the
       constraints an attempt receives are the ones it would have built -- up
       to the names of the fresh index variables a parametric head expansion
       binds -- and the sampler's stream is not moved.  An OCaml-side saving
       only; the query the solver receives is unchanged up to those names.
       On by default, being exact up to fresh names. *)
    expansion_cache : bool; [@default true]
  }
  [@@deriving yojson]

  type t = {
    verbose : bool; [@default false]
    pex_strategy : pex_strategy; [@default InstDefault]
    fn_result_one_point : bool; [@default false]
        (** read an example clause whose every parameter is the result of one
            premise application of a functional unknown -- the form the
            validator's [examples.fn_results_open] gives a violated clause --
            by the one-point rule ([fn_one_point]): each such result is
            replaced by the witness's template term, so the constraint is the
            clause's pure part at the example's arguments, exactly, whatever
            [pex_strategy] says.  Any other clause keeps the paths below. *)
    fn_one_point_closed_atoms : bool; [@default false]
        (** with [fn_result_one_point], also read by the one-point rule a
            clause whose other atoms -- premises or heads on other unknowns --
            are applications at points that mention none of the clause's
            parameters: each keeps its ordinary reading as a disjunct beside
            the one-point formula, which is exact because the results do not
            occur in it.  Why: the counterexamples of a violated clause with
            witnesses of functional unknowns usually carry such atoms (the
            callers' invariants at the model's points), and without this the
            rule declined them, so each example fixed every witness at the
            candidate's own values and removed one joint choice of witnesses
            per round. *)
    fn_one_point_open_heads : fn_open_heads; [@default OpenHeadsOff]
        (** with [fn_result_one_point], also read by the one-point rule a
            clause whose heads on other unknowns take a result [r] as an
            argument (see [fn_open_heads]).  Each result such a clause binds
            is then named rather than substituted: the reading is
            [exists r. r = t /\ pure(r)], equal to [pure(t)] in every model
            since [r] does not occur in [t], with [t] written once.  Why:
            the head's template reads [r] in every qualifier of every hole,
            and substituting a witness's template term for it copied that
            term hundreds of times per example (512 copies of a 9,866-node
            term on one forall-exists benchmark).  With [OpenHeadsCells] the
            head [P(.., r, ..)], when every hole qualifier reading [r] is
            affine in [r] at the example's other arguments and the template
            reads [r] only through its holes, is
            [\/_C (r in C /\ P_C)] over the cells [C] of the integer line
            cut at the qualifiers' thresholds, [P_C] the ordinary
            truth-table reading of the head at a point of [C]: exact, since
            each qualifier is constant on each cell, and [P_C] is the same
            term for every example reaching [C].  Meant to be switched with
            the validator's [examples.fn_results_open_heads]. *)
    fn_one_point_universals : bool; [@default false]
        (** with [fn_result_one_point], read an array-sorted parameter left
            in the one-point formula -- a universally quantified predicate
            the validator's [examples.fn_universals_open] leaves open -- by
            eliminating its universal ([ackermann_bool_reads]) instead of
            grounding it at the default value: when every occurrence of the
            parameter is the base of a chain of reads ending at a Boolean,
            [forall U. phi(U[i_1], ..., U[i_k])] is the conjunction, over the
            2^k Boolean assignments [b], of [phi(b)] or some pair of reads
            given different values being at equal indices.  Exact, and
            quantifier-free when [phi] is.  Declined (the default grounding
            kept) when another occurrence is left or [k] exceeds
            [ackermann_max_reads].  Why: the model of a counterexample makes
            such a predicate false exactly at the candidate's witness values,
            so the grounded example says only "avoid this point"; the
            eliminated one says what the clause demands for every predicate,
            typically that the witness equals the point another literal of
            the clause reads. *)
    parametric : parametric; [@default Common.Util.config_default parametric_of_yojson "{}"]
        (** parametric examples, beside [pex_strategy] *)
    (* [true]: once per run, in a round whose example set is non-empty and has
       no predicate application among any clause's positive atoms, propose
       [false] for every predicate instead of asking the template search
       ([FalseProbe]).  Every such candidate is consistent with those
       examples, and the search has no preference among them: on the cell
       route it returned an unsatisfiable conjunction over an argument the
       fact clause leaves free, so the fact counterexample came back ground
       there where [false] draws it open.  Applies only when every unknown is
       of the ordinary kind.  Sound whatever it proposes, since a candidate is
       validated against the problem.  Off by default: no input is known that
       needs it (over 162 Rust-derived inputs at 120 s its gains were higher
       answer rates on files also answered without it, and it lost none). *)
    false_probe_on_negative_examples : bool; [@default false]
    wf_lp_candidate : wf_lp_candidate; [@default Off]
    (* the well-founded LP candidate route; see [wf_lp_candidate] *)
    (* [true]: a diagnostic that acts on nothing.  Each time the synthesis
       constraints are generated, the solution loaded by the PCSat
       configuration's [load_oracle_sol] is checked against every example
       clause as this synthesizer states it -- for a predicate with cells, the
       celled clause, with the solution's universals restricted to the cells
       each atom offers ([PCSatCommon.OracleProbe]) -- and the first clause it
       violates is printed, with its predicates and their offered cells.  A
       one-line tally per round and the first violation of the run go to
       stderr, the rest through the module's trace.  It tells an example set
       that excludes the intended solution from a search that does not reach
       it.  The run's decisions are unchanged; its checks are extra Z3 queries,
       so they can move the solver's own draws as any extra query can. *)
    oracle_example_probe : bool; [@default false]
    (* A diagnostic, for a run with the PCSat configuration's
       [load_oracle_sol]: each unknown named here whose loaded solution has
       the unknown's parameter sorts (and whose template has no cell columns)
       is given that solution as its template -- a term with no parameters, no
       parameter constraints and no qualifier holes -- so every synthesis
       question asks the other templates only, against the original problem's
       examples, labelling and validation.  It separates "the search for the
       remaining unknowns fails once this one is right" from the same question
       asked of a problem where the unknown was substituted before
       preprocessing (a different problem).  A candidate is validated as any
       candidate is, so an answer is an answer of the problem; the pinned
       unknown's part of it is the loaded solution.  An unknown named here
       that has no such solution is left to its template, with one line on
       stderr.  [[]], the default, pins nothing. *)
    oracle_pin : string list; [@default []]
    (* The coupled sign-and-rank template.  For each functional unknown [u]
       (integer inputs [x], result [r]) paired with a well-foundedness unknown
       [w] that ranks the loop [u]'s result steers (every [w] atom is in a
       head beside a premise [u(x, r)] on the same current-state arguments),
       the first templates of [u] and [w] share one linear form
       [L(x) = a . x] with template parameters [a] in [[-1, 1]], not all [0]:
       [u := (L > 0 /\ r = vp) \/ (L < 0 /\ r = vn) \/ (L = 0 /\ r = vz)] and
       [w := |L(y')| < |L(y)|], the values [vp], [vn], [vz] parameters ranging
       over [-1], [0], [1] and the result values the clauses compare [r]
       with (and their successors).  Kinds: [u]'s instance is single-valued
       and total (three exhaustive, disjoint cases), [w]'s is well-founded
       ([|L|] is a natural number that strictly decreases); the validator
       checks every candidate as usual.  The coupling is dropped, and the two
       unknowns' ordinary templates used from then on, when an unsat core of
       the synthesis question names the coupled unknowns and no other
       unknown.  Neither a core that also names the coupling's bounds (even
       a minimised one) nor a restart drops it, so while the coupling holds,
       solutions whose choice is not the sign of a linear form are out of
       reach: the option narrows the hypothesis space, which is why it is
       off by default.  Alternating the two families at each restart was
       tried and answered fewer of the inputs it is for.  Why: when a
       loop's angelic choice and the ranking of that loop are synthesised as
       two independent templates, neither fits until the other does, and on
       the TS-GNI encodings of relational properties the joint search did not
       meet within 1200 s although the right pair answers at once.  Default
       [false]. *)
    coupled_sign_rank : bool; [@default false]
    (* Ask Z3 for a minimised unsat core ([smt.core.minimize]) on every
       synthesis question that asks for a core.  Z3's cores are otherwise
       not minimal: a label in one is no evidence that its constraint is
       needed, and every template update and every qualifier learnt from a
       core reads those labels.  Minimisation costs further solver calls
       inside each unsatisfiable check.  Default [false]. *)
    synthesis_core_minimize : bool; [@default false]
    (* The per-unknown (block-coordinate) synthesis step.  [Some n]: in a
       template epoch (the rounds since the templates were last rebuilt,
       grown or restarted), once the joint question over every template has
       proposed [n] candidates that validation refuted, each later round of
       the epoch first asks, for one unknown at a time in rotation, the
       question with every OTHER unknown fixed at its part of the last
       proposed candidate and only this unknown's template open, over every
       example, on a solver instance of its own; the first such question with
       a model gives the round's candidate, and the rotation resumes after
       that unknown.  When none has a model the round is the ordinary joint
       one, so cores, qualifier learning and template growth are exactly as
       without the step.  Sound whatever it answers: every candidate it
       proposes is validated as any candidate is, the step adds no example
       and learns nothing from an unsatisfiable question.  Phase events
       [synthesis/per-unknown-candidate] and [synthesis/per-unknown-none].
       [None], the default, never takes the step. *)
    per_unknown_after : int option; [@default None]
    (* With [per_unknown_after]: [true] inverts the step's question -- the
       rotation's unknown is the one FIXED at its part of the last candidate
       and every other template is open -- and the rotation stays on that
       unknown while its questions have a model, moving on only when one has
       none.  It keeps one unknown's candidate for consecutive rounds while
       the others are searched, which is what fixing a correct candidate of
       that unknown asks; each new template epoch (a restart or a growth)
       moves the rotation on, so that every unknown is held in turn.
       [false], the default, opens one unknown and fixes the rest. *)
    per_unknown_fix_one : bool; [@default false]
    (* [true]: a candidate built from the model keeps, of every template
       [case] whose selector parameter the model sets to an in-range literal,
       only the selected branch ([Logic.select_constant_cases]); the
       candidate is the same function in every model.  A function template
       chooses its result among the hypothesis space's terms of the result
       sort by such a selector, so without it a candidate carries every one
       of those terms, possibly thousands, into each place the candidate is
       substituted (validation's clause questions first), where the
       conversion and simplification reduce them to one.  [false], the
       default, keeps the case whole.  Off because the reduction is exact as
       a function but not as a term: the reduced candidate's syntax is what
       later rounds read, and on a muCLP input under the primal-dual solver it
       took an answer reached in three runs of three to one of three, while
       no input is known that only the reduction answers.  Its gain is time
       where a function template's case carries thousands of terms (one
       candidate's validation preparation went from about 1,000 s to about
       1 s), so set it where function templates are large. *)
    candidate_select_constant_cases : bool; [@default false]
    (* [> 0]: a budget in milliseconds for each validity question the truth
       tables ask while this phase runs -- the rows constraint generation adds
       for new example atoms and the columns a rebuilt hypothesis space adds
       for new qualifiers, each an evaluation against every atom or qualifier
       already there.  A question not decided in time leaves its cell
       undecided and is not recorded as "not valid", so a later question can
       still decide it: answers can be lost, never decided wrongly.  The
       labeling phase has the same field.  [None], the default, asks without a
       budget, and so does a value of [0] or less. *)
    truth_table_valid_timeout_ms : int option; [@default None]
    truth_table_valid_rlimit : int option; [@default None]
        (** [Some r] with [r > 0]: a resource limit, in Z3's [rlimit] units,
            for each validity question the truth tables ask while this phase
            runs (constraint generation's new rows, a rebuilt hypothesis
            space's new columns), alone or beside
            [truth_table_valid_timeout_ms]
            ([PCSatCommon.TruthTable.with_valid_rlimit]).  The labeling
            phase's field of the same name holds only while that phase runs,
            so it never reaches these tables.  Contract: a question not
            decided within the limit leaves its cell undecided and is not
            recorded as "not valid", so answers can be lost and no cell is
            ever decided otherwise than the unlimited question would be;
            unlike a time budget the limit does not depend on the machine's
            load, so a run's cells are the same under any load.  [None], the
            default, or a value of [0] or less adds no limit. *)
    truth_table_finite_sorts : int option; [@default None]
        (** the labeling phase's [truth_table_finite_sorts] for the truth
            tables this synthesizer evaluates: [Some n] rewrites each cell's
            validity question by [Ast.FiniteSortExpansion.expand
            ~max_instances:n] before it reaches a solver (an equivalence for
            validity on its shape, the question unchanged off it); [None], the
            default, or a value of [0] or less rewrites nothing.  Separate from
            the labeling's field because the switch is held per phase. *)
    truth_table_finite_sorts_svar_free_definitions : bool; [@default false]
        (** the labeling phase's [truth_table_finite_sorts_svar_free_definitions]
            for this synthesizer's truth tables: with [truth_table_finite_sorts],
            a question whose defining context is admitted there (definitions
            whose sorts reach no sort variable, or non-recursive ones the
            question does not apply) is rewritten instead of asked as given. *)
    predicate_template : predicate_template; [@default Common.Util.config_default predicate_template_of_yojson {|["Arrays", ["Filename", "./config/pcsat/template/predicate_arrays_template_cell.json"]]|}]
    tuple_table : tuple_table; [@default Off]
    wf_predicate_template : wf_predicate_template; [@default Common.Util.config_default wf_predicate_template_of_yojson {|["WF", ["Filename", "./config/pcsat/template/wf_predicate_template.json"]]|}]
    dwf_predicate_template : dwf_predicate_template; [@default Same_as_wf]
    parity_predicate_template : Template.ParityPredicate.Config.t; [@default Common.Util.config_default Template.ParityPredicate.Config.of_yojson "{}"]
        (** the parity-predicate template's own growth rule; its shape and
            bounds come from [wf_predicate_template] *)
    fn_predicate_template : fn_predicate_template; [@default Common.Util.config_default fn_predicate_template_of_yojson {|["FN", ["Filename", "./config/pcsat/template/fn_predicate_template.json"]]|}]
    ne_predicate_template : Template.NEPredicate.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/pcsat/template/ne_predicate_template.json"]
    adm_predicate_template : Template.AdmPredicate.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/pcsat/template/adm_predicate_template.json"]
    integ_predicate_template : Template.IntegPredicate.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/pcsat/template/integ_predicate_template.json"]
    int_function_template : int_function_template; [@default Common.Util.config_default int_function_template_of_yojson {|["IntFun", ["Filename", "./config/pcsat/template/int_function_template.json"]]|}]
    regex_template : regex_template; [@default Common.Util.config_default regex_template_of_yojson {|["RegEx", ["Filename", "./config/pcsat/template/regex_template.json"]]|}]
    update_strategy : TemplateUpdateStrategy.Config.t; [@default TemplateUpdateStrategy.Config.UnsatCore]
    compute_ucores : bool; [@default true]
    qualifier_generator : Qualifier.Generator.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb.json"]
    per_example_sorts : bool; [@default false]
        (** rename the sort variables of each example clause's synthesis
            constraint apart (a suffix naming the constraint's key), so that
            every example is fitted in its own interpretation of the
            uninterpreted sorts.  An example's guard may constrain a sort as a
            whole -- a counterexample over a one-element carrier says
            [forall x y : a. x = y] -- and such a conjunct mentions no
            parameter of its example, so in one query, where the sort has one
            interpretation, it restricts the carrier for every other example
            too (a datatype monomorphised at a renamed sort is renamed with it,
            since one name has one definition): an example from a model with two elements then contradicts it
            before any template parameter is involved, and the query is
            unsatisfiable however wide the template grows.  A candidate is
            parametric in the sort variables, so fitting each example in its
            own carrier is what fitting it in its own model means; the
            template parameters, which carry no sort variable, stay shared.
            Off, nothing changes. *)
    separate_conflicting_carriers : bool; [@default false]
        (** the lazy form of [per_example_sorts]: an example clause's sort
            variables are renamed apart (as there) only once a synthesis
            query has come back unsat while the guard witnesses of the
            examples sharing its carriers -- the conjuncts [exists params.
            conds] that say an example is not vacuous on the query's carriers,
            and that mention no template parameter -- are jointly
            unsatisfiable.  Such a query is unsatisfiable for every value of
            the template parameters, so growing the templates or learning
            qualifiers cannot remove the conflict, and every later round would
            ask it again.  Instead the examples are walked in the order they
            were first fitted, each kept on the shared carriers while the
            witnesses kept so far stay satisfiable with it and given carriers
            of its own otherwise, and the round is asked again with the
            templates unchanged.  Each such step separates at least one example
            not separated before, so the steps are finitely many.  Sound in the
            sense of [per_example_sorts]: a candidate is parametric in the sort
            variables, so fitting an example in its own carrier is fitting it
            in its own model, and the candidate is validated as before.  Only
            the examples a conflict needs are copied, which keeps the query
            near its shared size.  Off, nothing changes. *)
    defer_unread_qualifiers : bool; [@default true]
    (* Build an unknown's generated qualifiers (the generator's per-unknown
       families: argument transpositions, homogeneous and negated forms,
       normalisation) and their adjustment only once its template reads them
       ([Function.Type.reads_generated_qualifiers]), instead of for every
       unknown before the first round.  A Skolem witness with one case and a
       datatype or sequence result reads none of them, yet with 60 to 100
       arguments the transpositions alone made up to 70,000 qualifiers for
       it: on one input 25 such witnesses took about 100 s of a 126 s first
       round and its memory to a 6 GB cap.  Exact: until the template reads
       them they change nothing it builds, and the set built later is the one
       built now, together with whatever was learned for the unknown in
       between.  Inert while [learning.extract.terms] or
       [learning.reduce_quals_terms] is on, which read every unknown's set.
       On by default: the sets built are the same, only when they are built
       moves, and no default configuration lost a verdict. *)
    stage_step_preimages : bool; [@default false]
    (* With the qualifier generator's [families.step_preimages] on: start
       every unknown's hypothesis space from the qualifiers generated with
       that family off, and add the rest of the full generator's set (the
       pre-image atoms and what the per-qualifier families make of them) at
       the first template update, i.e. once a synthesis round has failed or
       made no progress with the initial vocabulary.  Until then the run asks
       exactly what it asks with the family off (no elimination is made
       either); afterwards its vocabulary is the family's.  Why: the family
       roughly doubles an unknown's qualifiers (81 to 179 on one relational
       product), and on an input whose solution the initial vocabulary gives
       in the first rounds without any template update, the larger space sent
       the search through hundreds of rounds and no answer in 600 s.  The
       inputs the family is for fail their first rounds and receive it then,
       but later than the family-on run does, which on inputs that answer
       near a budget lost answers the family-on run gives; so it is off by
       default.
       Inert while [learning.extract.terms] or [learning.reduce_quals_terms]
       is on (they read the whole set at once). *)
    learning : learning; [@default Common.Util.config_default learning_of_yojson "{}"]
        (** qualifier learning, beside [compute_ucores] and
            [learn_quals_from_ucores] *)
    learn_quals_from_ucores : bool; [@default true]
    (* How many extra solver calls a found candidate may spend on having
       fewer qualifier literals; 0 (the default) spends none and keeps the
       first model.  A qualifier hole gives each qualifier an integer key --
       positive takes the qualifier, negative its negation, zero neither --
       and the first model of the synthesis query takes whatever keys the
       solver happened to pick, which is typically almost every qualifier in
       every disjunct: a cube around the examples it was fitted to, true of
       the sample and of little else.  With a positive value the query is
       asked again, in the same solver and with the same constraints, under
       the extra bound "at most [m] keys are nonzero", [m] halving the gap
       between the smallest count found and the largest refuted; each answer
       is a model of the same constraints, so every candidate kept is one the
       unbounded query could have returned. *)
    shrink_candidate_literals : int; [@default 0]
    (* The solver budget of each of those calls, in milliseconds; a call that
       runs out counts as a refutation of its bound. *)
    shrink_candidate_timeout : int; [@default 2000]
    (* Drop a found candidate's qualifier literals one at a time by
       evaluation, with no solver search: each nonzero key is set to zero in
       the model and the change is kept when every constraint of the
       synthesis query that mentions the key still evaluates to [true] under
       the modified model.  Keys whose qualifier mentions an integer literal
       the problem does not are tried first, then the higher-ranked ones.
       Each candidate kept is a model of the same constraints, so it is one
       the query could have returned; validation checks it as any other, and
       soundness is unaffected.  Off by default. *)
    drop_candidate_literals : bool; [@default false]
    (* [Some d]: a found candidate whose real-valued template parameters have
       denominators above [d] is replaced, when the synthesis query allows it,
       by one whose such parameters are pinned to their nearest rationals of
       denominator at most [d] (see [prefer_simple_parameters]).  The first
       model of the query is a vertex of the region the examples leave, and
       that vertex can carry coefficients such as [-1/2888383187] where [0]
       also fits: on an expected-runtime lower bound whose certificate must
       take one exact value at one state, the parameters shrank round after
       round towards [0] with growing denominators, and the run took 100 to
       300 rounds or did not finish in 120 s; with [Some 64] it took 16
       rounds every time.  Each candidate kept is a model of the same constraints, so it is
       one the query could have returned, and validation checks it as any
       other.  [Some 64] is the default: over the QFL, pGCL, SGCL, real CHC
       and real muCLP inputs where it acts (249 of them), it let six more
       inputs answer in every run and lost none, at the cost of one to two
       seconds on a few inputs that answer in seconds.  [None] keeps the
       first model. *)
    simple_parameters : int option; [@default Some 64]
    (* Whether an ordinary predicate's hypothesis space leaves out every term
       and qualifier that reads a component of an argument which each clause
       requiring the predicate quantifies away: at every positive occurrence
       the component is a clause variable occurring nowhere else, the shape of
       a requirement stated for every final value of a mutable reference.
       [Avoid_unguarded] does so for those components only; some solution then
       never reads them (replace the predicate by its universal closure over
       the component), so atoms over them can only fit the examples'
       arbitrary values there, which the first model of the synthesis query
       uses as cheap witnesses.  [Avoid_self_guarded] also takes components
       whose variable is otherwise constrained only by conditions on itself
       (machine-integer ranges); there the existence of a solution that
       ignores the component is assumed, not proved.  Both restrict the
       candidates only: validation checks every candidate, so soundness is
       unaffected.  [Keep] (the default) offers every atom. *)
    quantified_away_components : quantified_away_components; [@default Keep]
    (* Which of the consistent candidates a decided synthesis question
       returns, as far as qualifier literals specific to the examples go (see
       [literal_preference]).  [Any_literal], the default, keeps the solver's
       first model. *)
    candidate_literal_preference : literal_preference; [@default Any_literal]
    (* The solver budget, in milliseconds, of each extra question
       [General_first] asks; one that runs out counts as having no model. *)
    general_first_timeout : int; [@default 2000]
    (* How many celled variants of each example clause to generate (each a
       different sample of the candidate cells); 0 turns the expansion and
       the read-back off.  It is independent of the array template's
       [cells.number_of_cells_per_array], the number of cell columns a template
       binds, with one exception that [instantiate_ext_files] refuses: cell
       columns with no expansion, which leaves the columns in the candidate
       with nothing to convert them and fails at conversion. *)
    celled_examples : int; [@default 0]
    (* Whether an example clause's BODY atoms are expanded at every candidate
       cell instead of at a sample of them.

       The two sides of a clause are not symmetric under the celled reading
       [P(a) = forall j. phi(j, a[j])].  A head atom is satisfied at every
       cell, so any sample of it asks for less than the example does, which
       validation catches.  A body atom is violated at ONE cell, so asserting
       its negation at a sampled cell asks for more: the sample has to contain
       the witness, and where it does not the demand rejects the correct
       solution.  On a prefix-bound invariant that is most of the draws --
       [not (0 <= j) \/ not (j <= i) \/ v <= bound] is true at every index past
       [i], so every candidate cell except the witness refutes the answer.

       Every candidate cell as separate body atoms of one clause is a
       disjunction, hence the weakest sound reading the sample allows: false at
       one of these.  It costs atoms rather than clauses.  It applies only
       where there is one array argument and one cell column, because the
       enumeration is otherwise over tuples and the count is a product; the
       sampled path is kept for the rest. *)
    celled_negative_exhaustive : bool; [@default false]
    cells : cells; [@default Common.Util.config_default cells_of_yojson "{}"]
        (** the cell route: how example clauses are expanded at candidate
            cells and how a candidate over cells is read back (the marker
            keys [celled_examples] and [celled_negative_exhaustive] stay at
            the top level, where batch drivers locate this record by them) *)
    smt_timeout : int option; [@default Some 16000]
    reask_on_timeout_without_rebuild : bool; [@default false]
        (** when the first synthesis query of a round (the one over the
            qualifiers in hand) times out and the answer teaches nothing
            else, ask the same solver the same question again at the doubled
            budget, capped by [max_synthesis_timeout], instead of regenerating
            every template and example constraint only to ask it again.  The
            re-ask asserts nothing new, so the candidates it admits are those
            of the first ask; it is repeated while the budget can still grow,
            and a timeout at the cap, or any other answer, goes on as before.
            Off, nothing changes. *)
    timeout_rebuild_reuses_constraints : bool; [@default false]
        (** when a synthesis query that only ran out of time leads to a
            template rebuild and the rebuilt templates equal the previous ones
            up to the fresh names each side drew, hand the renewed solver the
            constraints generated for the previous templates, with those names
            replaced, instead of generating them again from every example.
            Exact: the constraints asserted are those a fresh generation would
            produce, up to the names it draws itself (the contract is at
            [timeout_reuse_store]).  Off, nothing changes. *)
    reset_replaced_solver : bool; [@default true]
        (** when [renew_smt_instance] replaces a synthesis instance's solver,
            [Z3.Solver.reset] the old one first.  A check that ran to its
            budget on quantified constraints leaves gigabytes of Z3 state in
            its solver, and that solver stays reachable until the instance's
            fields are overwritten, which happens only after the new instance
            -- and the collection that precedes its creation -- has been made;
            the old context is then freed only by a later collection, which a
            small OCaml heap rarely triggers.  On one input the memory held
            between checks was 3-4 GB without the reset and about 1 GB with
            it, and the run stopped being killed by a 6 GB cap.  Exact: the old
            solver is never asked again (the one cache that keeps it compares
            it by physical equality with the instance's current solver), so
            no question and no answer changes.  On by default; off, the old
            solver's state is left to the collector, which is how it was
            before.  The reset costs at most a few seconds over a run of
            minutes, spent where Z3 frees a multi-gigabyte solver. *)
    max_synthesis_timeout : int option; [@default None]
        (** the cap on the synthesis query's budget kept across a
            timeout-only rebuild (see [renew_smt_instance]), in milliseconds;
            [None] means four times [smt_timeout]. *)
    synthesis_relevancy : int option; [@default Some 0]
        (** Z3's [smt.relevancy] for the synthesis query (and its one-shot
            attempt), set as [synthesis_arith_solver] is
            ([Z3interface.add_relevancy_param]); [None] leaves Z3's default
            (2), and [Some 0], the default, turns the filter off.  The question is the same, so only its time and model can
            change.  Why it exists: on template-coefficient queries over many
            examples, every example constraint is a wide disjunction over the
            same parameter-sign atoms, and Z3's relevancy filter rescans each
            disjunction containing an atom whenever that atom is assigned; in
            stack samples of one such run more than half of the check's time
            was that rescan.  Applied only to a problem none of whose
            unknowns takes or returns a real, floating-point or bit-vector
            value, or a value whose sort mentions a sort variable
            ([synthesis_relevancy_of_problem]); elsewhere Z3's default
            stays. *)
    synthesis_relevancy_after_timeout : int option; [@default Some 2]
        (** Z3's [smt.relevancy] level ([Some 2] is Z3's default) at which a
            synthesis solver is renewed by a timeout-only rebuild when its own
            last check ran out of its budget and it was asked at the level
            [synthesis_relevancy] chose; a solver so renewed that times out
            again goes back to that level, so the two levels alternate along a
            run of timeouts.  Any other rebuild puts back the chosen level.
            Acts only where [synthesis_relevancy] chose a level for the problem
            ([synthesis_relevancy_of_problem]); [Some 2], the default,
            alternates with Z3's default level; [None] never changes the
            level.
            Contract: the level changes no answer of a decided query (see
            [synthesis_relevancy]), so a candidate or an unsat core obtained at
            either level is one the other could have returned; only which
            query is decided within the budget, and which model comes back,
            can change.  Why it exists: a timeout labels every predicate
            [TimeOut], which no template module reads, so a timeout-only
            rebuild regenerates the same templates over the same examples and
            asks the same question at a doubled budget.  When it is the level
            that makes that question slow, every re-ask at the same level is
            slow too: on one termination input five consecutive checks of one
            question ran out of 16, 32, 64, 64 and 64 s at level 0, while
            replays of dumped queries of that run were decided at Z3's default
            level in 0.15-8.5 s where level 0 took 0.65-48 s.  An undecided
            check says nothing about the template, so the re-ask is the place
            to vary how the solver searches, not what it is asked.  Over
            2,830 runs of termination and muCLP inputs it acted in 55; at
            300 s, one input went from 0 of 3 answered to 3 of 3, and no
            input it acted on lost an answer in repeats (one timeout in six
            runs on one input, against six of six). *)
    synthesis_arith_solver : int option; [@default Some 2]
        (** Z3's [smt.arith.solver] for the synthesis query (and its one-shot
            attempt): [Some 2] asks it with the simplex-based [theory_arith]
            instead of the default [lp]-based [theory_lra]
            ([Z3interface.arith_solver_key]).  The question is the same and
            both decide linear arithmetic, so only its time can change.  On
            template-coefficient queries the default spent its time in bound
            propagation and the tableau, and the older solver decided them 5
            to 30 times faster, which is why [Some 2] is the default.
            [None] leaves the parameter unset (Z3's own [lp] core).

            What it can change.  On a quantifier-free linear query, which is
            every synthesis query of a problem whose unknowns take only
            scalar arguments under the default [pex_strategy] (each parameter
            of a scalar sort is grounded at its dummy before the query is
            built, and a template is linear in its coefficients), both solvers decide the question, so only the time
            and the model -- hence the candidate and the run's trajectory --
            can change.  Whether the question is DECIDED can change only on a
            query outside that fragment: a parameter of a sort variable or an
            uninterpreted sort bound by [forall], or a [Quantify] reading.
            That is the class the gain was measured on, so no shape test on
            the problem separates the gain from that risk. *)
    synthesis_arith_solver_after_timeout : int option; [@default Some 6]
        (** Z3's [smt.arith.solver] ([Some 6] is Z3's default, the [lp]-based
            [theory_lra]) with which a synthesis solver is renewed by a
            timeout-only rebuild when its own last check ran out of its budget
            and it was asked with the core [synthesis_arith_solver] chose; a
            solver so renewed that times out again goes back to that core, so
            the two cores alternate along a run of timeouts.  Where
            [synthesis_relevancy_after_timeout] acts, the core changes only at
            every second such rebuild, after both relevancy levels have run
            out under the current core, so the run cycles through the four
            combinations, the relevancy alternation alone first.  Any
            other rebuild puts back the chosen core.  Acts only where
            [synthesis_arith_solver] is [Some n] with [n] different from this
            value; [None] never changes the core.
            Contract: both cores are decision procedures for linear
            arithmetic, so a candidate or an unsat core obtained under either
            is one the other could have returned on the same question; only
            which question is decided within the budget, and which model comes
            back, can change.  The renewed solver is asked the same question
            in the same incremental way (tracked labels assumed, unsat cores
            on), so nothing else about the query changes; the unsat-core
            searches that follow an unsat answer are asked under the core the
            default solver holds ([fresh_ucore_instance]).
            Why it exists: a timeout-only rebuild asks the same question again
            at a doubled budget (see [synthesis_relevancy_after_timeout]), and
            when the incremental simplex core is what makes that question
            slow, every re-ask under it is slow too.  On one termination
            input, an unsat question that a one-shot check decides in 1-2 s
            ran out of 16, 32, 64 and 128 s in process at both relevancy
            levels; replayed in the same incremental form with Z3 5.1.0 it was
            not decided within 120 s under [smt.arith.solver=2] and was
            decided in 0.8-3.7 s under the default core.  The relevancy
            alternation goes first because on another input the question
            that timed out was decided at Z3's default level under the chosen
            core, and not under the default core, in every run observed.  Neither core
            dominates: of 1,544 synthesis questions of termination and muCLP
            runs replayed in that form at 30 s, the default core was more
            than three times faster on 8 and the simplex core on 53, and no
            question got two different answers. *)
    synthesis_pin_substitution : bool; [@default false]
        (** ask the synthesis query with every template parameter that a
            tracked constraint of the solver pins to a numeral ([p = n], alone
            or in a conjunction of such equations) replaced by that numeral in
            the query's other constraints, the pinning constraints themselves
            asserted unchanged; an unsat core is widened by the keys of the
            pins its members used ([pin_substitute]).  Exact: every tracked
            label of the solver is assumed in every check, so under the pins
            each rewritten constraint is equivalent to its original, a model
            is a model of the original query (the pins give the parameters
            their values), and the widened core is a core of the original
            constraints.  Why: Z3 answers a check under assumptions in its
            incremental mode, which skips the one-shot preprocessing that
            propagates such values, and the template bounds pin hundreds of
            coefficients to 0; on one MuStrat refinement's query (602 tracked
            constraints, 202 of them pins over 5,173 coefficients) Z3 5.1.0
            decided [unsat] in 0.9-1.6 s with the values propagated and in
            13.7-43.5 s, or not within 300 s, as asked.  false: the query as
            built. *)
    synthesis_oneshot_first_ms : int; [@default 0]
        (** a budget in milliseconds for asking each synthesis query first of
            a fresh, non-incremental solver and using its model when it
            answers [sat]; anything else falls through to the incremental
            check with its unsat core, unchanged.  Z3's incremental mode skips
            the one-shot preprocessing, and on template-coefficient queries
            over many witness templates it was seen heavy-tailed: queries a
            one-shot check answers in under a second took 16 s or more.  0
            asks only the incremental solver. *)
    synthesis_oneshot_after_timeout_ms : int; [@default 0]
        (** the same one-shot attempt as [synthesis_oneshot_first_ms], but only
            for a query asked right after this synthesizer's previous query
            ended in its own timeout (the re-ask of the same question, or the
            first query of the rebuild that follows a timeout-only round), with
            this budget in milliseconds; the larger of the two budgets is used
            where both apply.  Exact as that field is: only a [sat] of the
            one-shot solver is read, and its model satisfies the incremental
            question; anything else falls through to the incremental check,
            unchanged.  Why: a template-parameter question with no example
            constraint, 198 tracked bounds over 2616 coefficients, timed out
            incrementally at 16, 32 and three times 64 s and stayed open at the
            run's end, while a fresh one-shot solver answers it [sat] in 0.3 s
            (Z3 5.1.0, the tracked labels asserted instead of assumed); a
            one-shot attempt on every query costs a whole re-read of the query
            per cheap check, which this spends only where the incremental check
            has already stalled.  0 changes nothing. *)
    synthesis_zero_pins_after_timeout_ms : int; [@default 0]
        (** for the same queries as [synthesis_oneshot_after_timeout_ms] (those
            asked right after a query of this synthesizer timed out), a budget
            in milliseconds for asking first of a fresh one-shot solver with
            every integer template parameter pinned at 0
            ([Z3interface.incr_check_sat_unsat_core]'s [zero_pins]); only its
            [sat] is read, and its model is a model of the query, so this is as
            exact as the one-shot attempt.  Why: the question named at
            [synthesis_oneshot_after_timeout_ms] holds only parameter bounds,
            every coefficient at 0 satisfies it, and pinned it is decided in
            0.1 s on four seeds where the one-shot form took up to 29 s.  0
            changes nothing. *)
    synthesis_reparsed_after_timeout_ms : int; [@default 0]
        (** for the same queries as [synthesis_oneshot_after_timeout_ms] (those
            asked right after a query of this synthesizer timed out), a budget
            in milliseconds for asking the query once more in a brand-new Z3
            context that reads it back from the solver's SMT-LIB text, after
            the zero-pin attempt and before the one-shot one
            ([Z3interface.incr_check_sat_unsat_core]'s [reparsed_ms]).  Exact:
            a [sat] there is used only through the integer template
            parameters' values, which are pinned and the query asked again in
            this context, and only that check's [sat] is read, so its model is
            a model of the query; anything else falls through unchanged.  Why:
            a question with 15 example constraints over about 2,600
            coefficients timed out at 33 s and twice at 66 s here, in the kept
            solver and in a fresh solver of the same context, and a new Z3
            process reading its text decided it in half a second.  0 changes
            nothing. *)
    synthesis_reparsed_first_ms : int; [@default 0]
        (** a budget in milliseconds for the attempt of
            [synthesis_reparsed_after_timeout_ms] (a brand-new Z3 context
            reading the query's SMT-LIB text, its [sat] used only through the
            pinned integer template parameters and re-asked here), made on
            every query whose text is at least
            [synthesis_reparsed_first_min_bytes] long before the in-process
            check, not only after a timeout
            ([Z3interface.incr_check_sat_unsat_core]'s [reparsed_first_ms]).
            Exact for the same reason.  Why: where the re-ask after a timeout
            decided a template question, each later round's question timed out
            again in process (16-66 s) before its own re-ask.  0 changes
            nothing. *)
    synthesis_relaxed_core : synthesis_relaxed_core;
        [@default Common.Util.config_default synthesis_relaxed_core_of_yojson "{}"]
        (** a synthesis query left undecided is searched for an
            unsatisfiable relaxation that keeps only a few of its example
            constraints ([Z3interface.incr_check_sat_unsat_core]'s
            [relaxed_core], whose contract makes such an [unsat] the query's,
            with a core of the query); [total_ms] 0, the default, changes
            nothing *)
    synthesis_reparsed_first_min_bytes : int; [@default 0]
        (** the text length from which [synthesis_reparsed_first_ms] applies;
            0 with a nonzero budget makes the attempt on every query *)
    cardinality_split_sorts : int; [@default 0]
        (** > 0: a synthesis query left undecided (a timeout or [unknown]) is
            asked again once per case of a split on the size of up to this
            many of its sort variables, each of size 1 or of size at least 2,
            the case stated by untracked constraints beside the query
            ([cardinality_cases]): [sat] in a case is the query's [sat],
            [unsat] in every case is the query's [unsat] with the union of
            the cases' cores, anything else leaves the query undecided.
            Exact: the cases cover every model.  Why: a sort variable of the
            example clauses is interpreted once for all of a query's
            examples, and examples taken from different models fix its size
            differently (a guard that needs two distinct elements, a law
            read at another example that makes every two elements equal);
            Z3 left three such questions of one input undecided at their
            16 s budget, and decided every case of their split, binders of
            the one-element sorts instantiated, in under 0.1 s.  0: queries
            are asked as before *)
    zero_coefficient_hints : bool; [@default false]
        (** ask each synthesis query first under the previous candidate's
            zero template coefficients as assumptions (one [p = 0] literal per
            coefficient [p] that the last model read into a candidate set to
            0, paired with the current templates by unknown and position;
            qualifier selectors are hinted only under
            [selector_sign_hints]), using the model on [sat],
            and the query as before on any other answer (see
            [zero_hints_of]).  Sound: the hints are assumptions only.  Why:
            successive candidates are sparse and mostly keep their zeros, and
            on one Thrust input a round's integer-linear question that Z3
            answered on 1 seed of 10 within 120 s was answered on 10 of 10
            (in 4-42 s) under the previous round's 1467 zero coefficients.
            Off, no query changes. *)
    selector_sign_hints : bool; [@default false]
        (** with [zero_coefficient_hints] on, the hinted attempt also
            assumes, for each qualifier selector the last model read into a
            candidate assigned a value [v], the sign of [v]: [k > 0], [k < 0]
            or [k = 0] (paired with the current selectors by unknown and
            position, like the coefficients; a selector the model left
            unassigned gets no hint, and an unknown whose selector list
            changed length gets none).  Inert without
            [zero_coefficient_hints].  Sound and complete as that attempt
            is: the hints are assumptions of the first ask only, a [sat]
            under them is a model of the query, and any other answer falls
            back to the query without hints, so nothing the plain query
            could answer is lost but the attempt's half budget.  Why: on a
            Thrust input whose round question (773 integer parameters, 557
            of them selectors) Z3 left open on 4 of 4 seeds within 300 s,
            with or without the zero-coefficient hints, the previous
            round's selector signs together with its zero coefficients made
            it [sat] on 4 of 4 seeds (2-63 s); the signs alone, 3 of 4.
            Off, no query changes. *)
    ground_range_expansion : int option; [@default None]
        (** [Some w]: in each example constraint of the synthesis query, an
            integer quantifier whose range two numerals at most [w] apart
            bound is replaced by the conjunction or disjunction of its
            instances ([Ast.RangePin.expand_ground], an equivalence in every
            model), before the open terms are bound.  Why: examples taken
            from a clause with nested quantifiers over sequence indices carry
            them in their guards over literal sequences, and Z3 left
            synthesis questions holding a few dozen such quantifiers
            undecided at 20 s where the expanded questions answered in a few
            seconds.  [None]: constraints are asked as built *)
    open_term_instances : bool; [@default false]
        (** ask the synthesis query with each example constraint whose open
            terms are bound universally (a read off a literal sequence, a
            division by literal zero, a selector off its constructor) stated
            at finitely many values of those terms, check the model against
            the universal afterwards, and add the value that refutes it until
            none does (see [OpenTermInstances]).  The candidate returned
            satisfies every such universal, as before.  Why: the universal
            multiplies template parameters by the bound terms, a nonlinear
            quantified question Z3 answered erratically (seconds or not within
            20 s, by seed), while each instance and each check is linear and
            quantifier-free in the parameters.  false: the universals are
            asserted as they are. *)
    open_term_free_point : bool; [@default false]
        (** under [pex_strategy = InstDefault], where grounding an example
            clause's parameters at the default point makes a term the theory
            leaves open ([SharedParams.formula_has_open]: a division by
            literal zero, a selector off its constructor, a read off a
            literal sequence), ground the integer, real and datatype
            parameters at another fixed point instead ([open_term_free_point]
            below: [1], [1.0], the first constructor with fields) and use
            that instance when its constraint has no open term and it makes
            no more atoms vacuous than the default point does.  Any point of
            a parametric example is a consequence of it, so no solution is
            lost and a core over the instance is a core of the example; what
            is given up is the default point's constraint, universal over the
            open term's value, which the new instance neither implies nor is
            implied by.  Why: that universal multiplies template parameters
            by the bound variable, an exists-forall question in nonlinear
            arithmetic that Z3 left open for 16-64 s per check on inputs
            dividing by a variable.  false: the default point, as before. *)
    synthesis_unsat_memo : unsat_memo; [@default Memo_off]
        (** the candidate search's question just after a template rebuild,
            when it is one already answered unsat in this run (see
            [unsat_memo]) *)
    refute_at_adm_bottom : bool; [@default true]
        (** answer [unsat] when the candidate search's unsat core holds a
            negative example that every admissible interpretation violates:
            each of its atoms is an admissible unknown applied at the least
            element of its domain (see [adm_bottom_refutation]).  Why: an
            admissible set contains the least element, so such an example is
            false under every solution, and no template -- every one of which
            is admissible -- can fit it; the rounds then grew a template
            parameter that does not change the template (the depth, with no
            term deep enough to use it) and asked the identical unsat
            question hundreds of times a minute until the deadline.  false:
            the core is handed to qualifier learning and widening as before. *)
    synthesis_solver : synthesis_solver; [@default Incremental]
        (** which solver each check of the synthesis query is asked of (see
            [synthesis_solver]) *)
    synthesis_split_components : synthesis_split; [@default Split_off]
        (** whether a check of the synthesis query is asked as independent
            parts (see [synthesis_split]).  Why: a question that is a
            conjunction of sub-problems over disjoint template parameters ran
            out of its 32-128 s budgets in process, while each large part
            alone was decided within 2.5 s. *)
    synthesis_ematching_off_quantified : bool; [@default false]
        (** when the synthesis query carries a quantifier, ask it first with
            Z3's [smt.ematching] off (instantiation by MBQI alone), under half
            of the query's budget, and ask it as before only when that attempt
            is left undecided.  Exact: the setting changes how Z3 instantiates
            quantifiers, never the question -- an [unsat] (with its core) is a
            refutation of the same assertions and a [sat] a model MBQI has
            checked against every quantifier.  Why: on a template query of 804
            parameters and 153 quantifiers over sort variables, sequences and
            arrays, Z3 5.1.0 alone (a fresh process) ran out of 120 s with the
            default setting, pushed, and with MBQI off, while with E-matching
            off it answered [unsat] in 0.24 s; in the run the query stayed in
            Z3 for minutes.  false: every query is asked once, as before. *)
    sync_threshold : int option; [@default None]
    restart_threshold : int option; [@default Some 30]
        (** after this many consecutive rounds without a template update, the
            synthesizer restarts (every template is updated with no unsat core,
            as its update strategy defines a restart) and a new epoch begins;
            [None] never restarts.  Why 30 and not 20: on the inputs where an
            epoch reaches 20 rounds (CAV 2021 relational pairs, termination of
            C loops, the fixpoint chain's muCLP inputs), epochs of 30 answered
            inputs that epochs of 20 did not -- a search that needs 21-29
            rounds of examples in one shape was cut short by the earlier
            restart -- and lost none beyond what a rebuild of the same program
            with other fresh-name draws also moves. *)
    rotate_undecided_grow_too : bool; [@default false]
        (** with [rotate_undecided_tries] > 0: when the plain synthesis
            question returned the candidate of the round before and rotation
            proposes another one, grow every template as a round without
            progress does, instead of only when rotation finds no alternative.
            Why: a rotated candidate counts as progress, so with this off the
            template growth that answers some inputs is starved while every
            rotated candidate is rejected for the same undecided questions
            again.  false: growth only when rotation keeps the plain
            candidate. *)
    rotate_undecided_tries : int; [@default 0]
        (** after a validation round that rejected the candidate and learnt
            nothing because some clause questions were left undecided, how
            many more times the synthesis query may be asked, each time with a
            constraint excluding the template-parameter assignment just found
            on the unknowns those clauses apply
            ([PCSatCommon.UndecidedRotation]), while the candidate it gives
            defines those unknowns as a candidate so rejected before did.  The
            first candidate that differs there is proposed; when every try
            gives such a candidate, or the excluded question is unsatisfiable
            or undecided, the candidate of the plain question is proposed, as
            without the field.  Sound for both answers: the exclusion is put
            on one question and never on the examples, a candidate it gives is
            validated like any other, and the core of an unsatisfiable
            excluded question is discarded.  Why: on an input whose remaining
            clause questions the solver does not decide, every round was
            fruitless and proposed the candidate of the round before, so the
            same questions were asked for an hour while nothing was learnt
            about the unknowns they apply.  0: never asked again. *)
    non_progress_up_to_bound_names : bool; [@default true]
        (** compare this round's candidate with the last one up to the names
            of every bound variable ([PCSatCommon.CandidateEquiv]), not only
            the outer lambda parameters, when deciding that the round made no
            progress.  A candidate read back from a quantified template carries
            binders named afresh at every read-back, so the plain comparison
            never finds two such candidates equal and the non-progress update
            of the templates never fires for them.  Observed on a two-clause
            array problem under three disjuncts and no restart threshold: 1,400
            to 1,600 rounds in 120 s, the template never renewed, 99 of 217
            traced rounds proposing the candidate of the round before up to the
            name of its quantified index.  On by default; firing the update
            changes the search wherever a quantified candidate repeats. *)
  }
  [@@deriving yojson]

  let instantiate_ext_files cfg =
    let open Or_error in
    (match cfg.predicate_template with
      | DNF cfg ->
          Template.PredicateDNF.Config.load_ext_file cfg
          >>= fun predicate_template -> Ok (DNF predicate_template)
      | Flex cfg ->
          Template.PredicateFlex.Config.load_ext_file cfg
          >>= fun predicate_template -> Ok (Flex predicate_template)
      | Arrays cfg ->
          Template.PredicateArrays.Config.load_ext_file cfg
          >>= fun predicate_template -> Ok (Arrays predicate_template))
    >>= fun predicate_template ->
    (* cells in the template need the example expansion: a template with cell
       columns and [celled_examples = 0] keeps the columns in its candidate,
       and converting that candidate raises ("failed to convert term") *)
    (match predicate_template with
    | Arrays arrays -> (
        match ExtFile.unwrap arrays with
        | Ok (a : Template.PredicateArrays.Config.t)
          when a.cells.number_of_cells_per_array > 0 && cfg.celled_examples <= 0 ->
            error_string
            @@ sprintf
                 "the array template's cells.number_of_cells_per_array is %d \
                  but the synthesizer's celled_examples is %d: cells need \
                  celled_examples > 0 (or cells.number_of_cells_per_array = 0)"
                 a.cells.number_of_cells_per_array cfg.celled_examples
        | _ -> Ok ())
    | _ -> Ok ())
    >>= fun () ->
    (match (cfg.dwf_predicate_template, cfg.wf_predicate_template) with
    | Same_as_wf, _ | Union_of_wf _, WF _ -> Ok ()
    | Union_of_wf _, WF_Flex _ ->
        error_string
          "dwf_predicate_template = Union_of_wf needs wf_predicate_template = \
           WF: the union is of the WF template's instances")
    >>= fun () ->
    (match cfg.dwf_predicate_template with
    | Union_of_wf k when k < 1 ->
        error_string
        @@ sprintf
             "dwf_predicate_template = Union_of_wf %d: the union needs at \
              least one member"
             k
    | _ -> Ok ())
    >>= fun () ->
    (match cfg.wf_predicate_template with
      | WF cfg ->
          Template.WFPredicate.Config.load_ext_file cfg
          >>= fun wf_predicate_template -> Ok (WF wf_predicate_template)
      | WF_Flex cfg ->
          Template.WFPredicateFlex.Config.load_ext_file cfg
          >>= fun wf_predicate_template -> Ok (WF_Flex wf_predicate_template))
    >>= fun wf_predicate_template ->
    (match cfg.fn_predicate_template with
      | FN cfg ->
          Template.FNPredicate.Config.load_ext_file cfg
          >>= fun fn_predicate_template -> Ok (FN fn_predicate_template)
      | FN_Flex cfg ->
          Template.FNPredicateFlex.Config.load_ext_file cfg
          >>= fun fn_predicate_template -> Ok (FN_Flex fn_predicate_template))
    >>= fun fn_predicate_template ->
    Template.NEPredicate.Config.load_ext_file cfg.ne_predicate_template
    >>= fun ne_predicate_template ->
    Template.AdmPredicate.Config.load_ext_file cfg.adm_predicate_template
    >>= fun adm_predicate_template ->
    Template.IntegPredicate.Config.load_ext_file cfg.integ_predicate_template
    >>= fun integ_predicate_template ->
    (match cfg.int_function_template with
      | IntFun cfg ->
          Template.IntFunction.Config.load_ext_file cfg
          >>= fun int_function_template -> Ok (IntFun int_function_template)
      | IntFun_Flex cfg ->
          Template.IntFunctionFlex.Config.load_ext_file cfg
          >>= fun int_function_template ->
          Ok (IntFun_Flex int_function_template))
    >>= fun int_function_template ->
    (*(match cfg.real_function_template with
    | RealFun cfg ->
        Template.RealFunction.Config.load_ext_file cfg
        >>= fun real_function_template -> Ok (RealFun real_function_template)
    | RealFun_Flex cfg ->
        Template.RealFunctionFlex.Config.load_ext_file cfg
        >>= fun real_function_template ->
        Ok (RealFun_Flex real_function_template))
    >>= fun real_function_template ->*)
    (match cfg.regex_template with
      | RegEx cfg ->
          Template.RegEx.Config.load_ext_file cfg >>= fun regex_template ->
          Ok (RegEx regex_template))
    >>= fun regex_template ->
    TemplateUpdateStrategy.Config.instantiate_ext_files cfg.update_strategy
    >>= fun update_strategy ->
    Qualifier.Generator.Config.load_ext_file cfg.qualifier_generator
    >>= fun qualifier_generator ->
    Ok
      {
        cfg with
        predicate_template;
        wf_predicate_template;
        fn_predicate_template;
        ne_predicate_template;
        adm_predicate_template;
        integ_predicate_template;
        int_function_template;
        regex_template;
        update_strategy;
        qualifier_generator;
      }

  include MakeExtFile (struct
    type nonrec t = t

    let of_yojson = of_yojson
    let to_yojson = to_yojson
    let name = "SolutionTemplate"
    let instantiate = instantiate_ext_files
  end)

  module type ConfigType = sig
    val config : t
  end
end

(* The qualifiers of [quals] whose free variables are all among [params].
   Precondition: [quals] are atoms taken out of a learned solution, so a
   variable the solution bound under a quantifier may occur free in them.
   Postcondition: a subset of [quals]; a qualifier over [params] alone is
   kept, and so is one that has no free variable at all.  Used when reading
   an unsat core's solution back as qualifiers: a variable that is not a
   parameter is one no template hole can bind, so the qualifier adds nothing
   to the space, and since such variables are renamed at every round it would
   also never be recognised as already learned. *)
let params_only_quals ~(params : sort_env_list) quals =
  Templ.quals_over_set quals params

(* [expand_bool_binders phi] is equivalent to [phi], with each boolean
   variable of a [forall] (an [exists]) replaced by the conjunction
   (disjunction) of the body's two instances at [true] and [false]:
   [forall b:bool. psi] is exactly [psi[true/b] /\ psi[false/b]].  Bodies are
   expanded first, so nested binders are expanded too.  A binder is left as
   it is when its variables are not distinct names, when it binds more than
   six booleans, or when the instances would exceed 20000 nodes: the
   expansion is exponential in the number of variables, and leaving a binder
   unexpanded only makes the result less canonical, never inequivalent.
   [Random] binders, [let] and [let rec] are not entered.  A binder inside a
   formula embedded as a term ([T_bool.Formula]) is not entered either. *)
let rec expand_bool_binders phi =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as binder), senv, body, info)
    ->
      let body = expand_bool_binders body in
      let bools, others = List.partition_tf senv ~f:(snd >> Term.is_bool_sort) in
      let n = List.length bools in
      let distinct =
        not
        @@ List.contains_dup ~compare:Ident.tvar_compare (List.map senv ~f:fst)
      in
      if n = 0 || n > 6 || (not distinct)
         || Formula.ast_size body lsl n > 20000
      then Formula.mk_bind ~info binder senv body
      else
        let insts =
          List.fold bools ~init:[ body ] ~f:(fun acc (x, _) ->
              List.concat_map acc ~f:(fun psi ->
                  [
                    Formula.subst (Map.Poly.singleton x (T_bool.mk_true ())) psi;
                    Formula.subst (Map.Poly.singleton x (T_bool.mk_false ())) psi;
                  ]))
        in
        let body =
          match binder with
          | Formula.Forall -> Formula.and_of insts
          | _ -> Formula.or_of insts
        in
        if List.is_empty others then body
        else Formula.mk_bind ~info binder others body
  | Formula.UnaryOp (op, psi, info) ->
      Formula.mk_unop ~info op (expand_bool_binders psi)
  | Formula.BinaryOp (op, psi1, psi2, info) ->
      Formula.mk_binop ~info op (expand_bool_binders psi1)
        (expand_bool_binders psi2)
  | _ -> phi

(* [canon_bound_names phi] is [phi] with the variables of every [Bind] node
   renamed, in the order a depth-first traversal meets them, to [#nq1],
   [#nq2], ...  Two alpha-equivalent formulas whose binders appear in the same
   positions become structurally equal.  Precondition: no free variable of
   [phi] is spelled [#nq<k>] (no name drawn elsewhere has that prefix);
   the renaming is a capture-avoiding [Formula.subst]. *)
let canon_bound_names phi =
  let n = ref 0 in
  let rec go = function
    | Formula.Bind (binder, senv, body, info) ->
        let senv' =
          List.map senv ~f:(fun (_, s) ->
              incr n;
              (Ident.Tvar (sprintf "#nq%d" !n), s))
        in
        (* a name bound twice in one binder refers to its last binding *)
        let sub =
          Map.Poly.of_alist_reduce ~f:(fun _ last -> last)
          @@ List.map2_exn senv senv' ~f:(fun (x, _) (y, s) ->
                 (x, Term.mk_var y s))
        in
        Formula.mk_bind ~info binder senv' (go (Formula.subst sub body))
    | Formula.UnaryOp (op, psi, info) -> Formula.mk_unop ~info op (go psi)
    | Formula.BinaryOp (op, psi1, psi2, info) ->
        Formula.mk_binop ~info op (go psi1) (go psi2)
    | phi -> phi
  in
  go phi

(* [qual_novelty_key q] is [None] when the qualifier [q] is constant or
   closed, and otherwise [Some k] where [k] is equivalent to [q]: boolean
   binders expanded ([expand_bool_binders]), then [Evaluator.simplify] and
   [Normalizer.normalize], then bound variables renamed canonically
   ([canon_bound_names]).  Every step preserves meaning and free variables
   are never renamed, so two qualifiers with equal keys are equivalent over
   the same free variables, and alpha-variants have equal keys.  A closed
   qualifier has one truth value in each model and so tells no two states
   apart: as a qualifier it is a constant.  When simplification raises, the
   key is [q] itself with its bound variables renamed (the structural test up
   to renaming). *)
let qual_novelty_key q =
  let k =
    try
      canon_bound_names @@ Normalizer.normalize @@ Evaluator.simplify
      @@ expand_bool_binders q
    with exn_ when not (Common.Timer.is_async exn_) -> canon_bound_names q
  in
  if Formula.is_true k || Formula.is_false k || Formula.is_ground k then None
  else Some k

(* An example clause's constraint, assembled from per-atom parts that can be
   shared between clauses.

   The constraint of an example clause whose atoms give the terms [a1 .. an]
   (n >= 2, none of them the literal [true] or [false]) under the parameters
   [params], with [sub] grounding some of them, is

     reference = Evaluator.simplify (to_old_fml {} temp_param_senv
                   (forall params (subst sub (or_of [a1; ..; an]))))

   The celled expansion turns one example into a dozen clauses that differ in
   their head and share their body, so that expression was converted,
   simplified and scanned for the theory of strings once per head variant, over
   the same dozens of body atoms each time -- most of what a heavy constraint
   generation spent once the hole substitution had been made cheap.  Here each
   atom's share of it is computed once ([derive]) and a clause pays only for
   combining the shares ([assemble]).

   Why the result is [reference] itself, step by step (each step is the code
   of the function named):
   - [Logic.Term.subst] rebuilds an application node from its substituted
     children, and [or_of]'s nodes apply the constant [Or], which is not a
     lambda, so the substituted chain is the chain of the substituted atoms;
   - [Logic.Term.mk_binds] (under [forall]) keeps, in order, the parameters
     free in the body, and [Logic.Term.fvs_of] of an application is the union
     of its children's;
   - [to_old_formula] converts a binder by extending the environment and an
     [Or] node by converting both children under the same environment and
     joining them with the raw [Formula.mk_binop]; an atom's conversion reads
     the environment only at the variables occurring in it, so extending it
     with just the parameters free in that atom gives the same formula;
   - [Evaluator.simplify] of a chain of [Or] nodes is [simplify_or] of the
     union, over the chain's leaves ([disj_leaves]), of [disjuncts_of] of each
     leaf simplified; the union is a set, so how it is grouped does not
     matter, and [simplify_or] folds over it in element order;
   - [Evaluator.simplify] of [Bind (Forall, [x], body)] simplifies the body and
     then either merges [x] into a [Forall] the body became or wraps it;
     [shell] below is that code, applied innermost binder first.
   The one thing that can differ is fresh names: an atom's share is computed at
   its first occurrence and reused, so a name its simplification or
   substitution draws (a binder renamed by [subst]; there is none on the cell
   route, whose templates bind nothing) is drawn once instead of once per
   clause, and later names move.

   Postcondition of [assemble]: the formula described above, and a flag that is
   [true] only when that formula contains neither a free variable of string
   sort nor a string constant -- the question the caller asks to decide whether
   to eliminate if-then-else.  Every variable and function symbol of
   [simplify_or]'s result occurs in the set it was given (a grouped comparison
   is rebuilt over the same two terms, or becomes [true]), and a binder only
   removes variables, so a set whose elements have neither gives a result with
   neither.  The flag is [false] whenever some element has one, even if
   simplification removed it, and the caller then asks the question itself. *)
(* The search behind [shrink_candidate_literals], apart from the solver so it
   can be tested.  [ask m] is a model whose count is at most [m], or [None]
   when the bound is refuted or the call ran out of budget; [count] reads a
   model's count.  Contract: given [model] with [count model = n0], the result
   is [model] or a model returned by [ask], its count is at most [n0], and
   [ask] is called at most [max_calls] times.  Each call halves the gap
   between the best count found and the largest bound refuted, so with
   enough calls the result is minimal among what [ask] can return. *)
module ShrinkSearch = struct
  let run ~max_calls ~count ~ask model =
    let rec go calls model hi lo =
      if calls >= max_calls || hi - lo <= 1 then (model, hi)
      else
        let mid = lo + ((hi - lo) / 2) in
        match ask mid with
        | Some model' ->
            let n' = count model' in
            (* a model over the bound would break the monotone descent; keep
               the one in hand *)
            if n' > mid then go (calls + 1) model hi mid
            else go (calls + 1) model' n' lo
        | None -> go (calls + 1) model hi mid
    in
    go 0 model (count model) (-1)
end

(* The search behind [drop_candidate_literals], apart from the solver so it
   can be tested.  [keys] are a candidate's nonzero keys in the order to try;
   [holds zeroed ks] says whether the model with every key of [zeroed] set to
   zero still satisfies the constraints ([ks] are the keys just added to
   [zeroed], disjoint from the ones accepted before, so an implementation
   may re-check only what mentions them).
   With [~blocks:true] (the default) the first pass asks about blocks: the
   whole list first, and a rejected block is split into halves, left before
   right, down to single keys; a single key rejected is kept.  When a left
   half is accepted whole, its right half as a whole would be the question
   just rejected, so it is split without being asked.  With [~blocks:false]
   the first pass asks about each key alone, in order.  Either way a key
   rejected before a later drop is tried again alone in a further pass,
   because a constraint that is not monotone in its literals (a cell guard,
   a hole in a clause body) can accept one zero only after another.
   Contract, for an oracle that accepts the empty set and answers by the set
   it is asked about:
   - [zeroed] is a subset of [keys] and [kept] is the rest, in order;
   - [zeroed] is empty or a set [holds] accepted, so the modified model
     satisfies whatever the original did;
   - when [irredundant] is [true], every kept key was last rejected against
     [zeroed] itself, so no single kept key can be dropped; it is [false]
     only when [max_passes] ran out first;
   - the first pass asks at most [2 |keys| - 1] questions ([|keys|] exactly
     without blocks), and each further pass at most one per key still kept;
   - for a monotone oracle (the accepted sets closed under subsets) with [m]
     keys kept, every rejected block holds a key that ends kept, so the first
     pass asks at most [1 + 2 m ceil(log2 |keys|)] questions, and the result
     is the one asking about each key alone gives.
   Every candidate kept is a model of the same constraints as the one it
   replaces, so soundness is unaffected: validation checks every candidate. *)
module DropSearch = struct
  let run ?(max_passes = 3) ?(blocks = true)
      ~(holds : 'k Set.Poly.t -> 'k list -> bool) (keys : 'k list) =
    let zeroed = ref Set.Poly.empty and drops = ref 0 and calls = ref 0 in
    (* a kept key carries the number of drops made when it was last
       rejected: it is stale, and worth trying again, once more were made *)
    let kept_rev = ref [] in
    let ask ks =
      incr calls;
      let zeroed' = Set.union !zeroed (Set.Poly.of_list ks) in
      if holds zeroed' ks then (
        zeroed := zeroed';
        drops := !drops + List.length ks;
        true)
      else false
    in
    let keep k = kept_rev := (k, !drops) :: !kept_rev in
    (* [known_rejected]: this block is exactly the set last rejected *)
    let rec block ~known_rejected (a : 'k array) lo hi =
      let len = hi - lo in
      if len > 0 then
        let accepted =
          (not known_rejected) && ask (Array.to_list (Array.sub a ~pos:lo ~len))
        in
        if not accepted then
          if len = 1 then keep a.(lo)
          else
            let mid = lo + (len / 2) in
            let before = !drops in
            block ~known_rejected:false a lo mid;
            (* the left half accepted whole leaves the right half the
               question this block was rejected on *)
            block ~known_rejected:(!drops - before = mid - lo) a mid hi
    in
    if blocks then block ~known_rejected:false (Array.of_list keys) 0 (List.length keys)
    else List.iter keys ~f:(fun k -> if not (ask [ k ]) then keep k);
    let kept = ref (List.rev !kept_rev) in
    let passes = ref 1 in
    let stale () = List.exists !kept ~f:(fun (_, s) -> s < !drops) in
    while stale () && !passes < max_passes do
      incr passes;
      kept :=
        List.filter_map !kept ~f:(fun (k, s) ->
            if s < !drops then if ask [ k ] then None else Some (k, !drops)
            else Some (k, s))
    done;
    (!zeroed, List.map !kept ~f:fst, not (stale ()), !calls, !passes)
end

(* A Z3 formula over a few integer constants, read once into an OCaml tree
   so that [drop_candidate_literals] can evaluate it under many assignments
   without a solver call each time.  [of_expr ~key] reads the Boolean and
   arithmetic connectives and gives [None] on anything else (division,
   arrays, datatypes, quantifiers, an uninterpreted application), for which
   the caller treats the formula as one it cannot evaluate; [key] maps a
   constant to its index, [None] for a constant the tree may not contain.
   [holds values t] is the value of [t] with constant [i] read as
   [values.(i)], in exact rational arithmetic, so it agrees with Z3's reading
   of every connective accepted; [None] when [t] is not Boolean or reads a
   constant whose value is [None]. *)
module KeyEval = struct
  type t =
    | Num of Q.t
    | Bool of bool
    | Key of int
    | App of Z3enums.decl_kind * t list

  type v = VN of Q.t | VB of bool

  exception Unsupported

  let of_expr ~key e =
    let memo = Hashtbl.create (module Int) in
    let rec go e =
      let ast = Z3.Expr.ast_of_expr e in
      let i = Z3.AST.get_id ast in
      match Hashtbl.find memo i with
      | Some t -> t
      | None ->
          let t =
            if
              (not (Z3.AST.is_expr ast))
              || Z3.AST.is_var ast || Z3.AST.is_quantifier ast
            then raise Unsupported
            else if Z3.Arithmetic.is_int_numeral e then
              Num (Q.of_bigint (Z3.Arithmetic.Integer.get_big_int e))
            else if Z3.Arithmetic.is_rat_numeral e then
              Num
                (Q.make
                   (Z3.Arithmetic.Integer.get_big_int
                      (Z3.Arithmetic.Real.get_numerator e))
                   (Z3.Arithmetic.Integer.get_big_int
                      (Z3.Arithmetic.Real.get_denominator e)))
            else
              let kind = Z3.FuncDecl.get_decl_kind (Z3.Expr.get_func_decl e) in
              match kind with
              | OP_TRUE -> Bool true
              | OP_FALSE -> Bool false
              | OP_UNINTERPRETED when Z3.Expr.is_const e -> (
                  match key e with Some k -> Key k | None -> raise Unsupported)
              | OP_AND | OP_OR | OP_NOT | OP_IMPLIES | OP_ITE | OP_EQ
              | OP_DISTINCT | OP_XOR | OP_LE | OP_LT | OP_GE | OP_GT | OP_ADD
              | OP_SUB | OP_MUL | OP_UMINUS | OP_TO_REAL ->
                  App (kind, List.map (Z3.Expr.get_args e) ~f:go)
              | _ -> raise Unsupported
          in
          Hashtbl.set memo ~key:i ~data:t;
          t
    in
    try Some (go e) with
    | Unsupported -> None
    | exn_ when not (Common.Timer.is_async exn_) -> None

  (* one connective applied to its arguments' values *)
  let apply kind (args : v Lazy.t list) =
    let b x = match Lazy.force x with VB b -> b | VN _ -> raise Unsupported in
    let n x = match Lazy.force x with VN q -> q | VB _ -> raise Unsupported in
    let equal x y =
      match (Lazy.force x, Lazy.force y) with
      | VB x, VB y -> Bool.(x = y)
      | VN x, VN y -> Q.equal x y
      | _ -> raise Unsupported
    in
    match ((kind : Z3enums.decl_kind), args) with
    | (OP_AND | OP_OR), _ ->
        (* read every argument, so that the value does not depend on their
           order: the absorbing value wins, then an argument with no value *)
        let absorbing = Stdlib.(kind = OP_OR) in
        let vs = List.map args ~f:(fun x -> try Some (b x) with Unsupported -> None) in
        if List.exists vs ~f:(function Some v -> Bool.(v = absorbing) | None -> false)
        then VB absorbing
        else if List.exists vs ~f:Option.is_none then raise Unsupported
        else VB (not absorbing)
    | OP_NOT, [ x ] -> VB (not (b x))
    | OP_IMPLIES, [ x; y ] -> VB ((not (b x)) || b y)
    | OP_XOR, [ x; y ] -> VB Bool.(b x <> b y)
    | OP_ITE, [ c; x; y ] -> if b c then Lazy.force x else Lazy.force y
    | OP_EQ, [ x; y ] -> VB (equal x y)
    | OP_DISTINCT, _ ->
        let rec all_distinct = function
          | [] -> true
          | x :: rest ->
              List.for_all rest ~f:(fun y -> not (equal x y))
              && all_distinct rest
        in
        VB (all_distinct args)
    | OP_LE, [ x; y ] -> VB Q.(n x <= n y)
    | OP_LT, [ x; y ] -> VB Q.(n x < n y)
    | OP_GE, [ x; y ] -> VB Q.(n x >= n y)
    | OP_GT, [ x; y ] -> VB Q.(n x > n y)
    | OP_ADD, _ ->
        VN (List.fold args ~init:Q.zero ~f:(fun acc t -> Q.add acc (n t)))
    | OP_MUL, _ ->
        VN (List.fold args ~init:Q.one ~f:(fun acc t -> Q.mul acc (n t)))
    | OP_SUB, x :: rest ->
        VN (List.fold rest ~init:(n x) ~f:(fun acc t -> Q.sub acc (n t)))
    | OP_UMINUS, [ x ] -> VN (Q.neg (n x))
    | OP_TO_REAL, [ x ] -> VN (n x)
    | _ -> raise Unsupported

  let rec eval values = function
    | Num q -> VN q
    | Bool b -> VB b
    | Key i -> (
        match values.(i) with Some v -> v | None -> raise Unsupported)
    | App (kind, args) ->
        apply kind (List.map args ~f:(fun t -> lazy (eval values t)))

  let holds values t =
    try match eval values t with VB b -> Some b | VN _ -> None
    with Unsupported -> None

  (* The same tree with each node's value under a current assignment kept,
     and a pointer to its parent, so that the value after changing a set of
     constants is recomputed along the union of the paths to them only.
     [cur] is [None] where the node has no value (an ill-formed node, a
     constant with no value, or one below it). *)
  type inc = {
    node : t;
    args : inc array;
    mutable parent : inc option;
    mutable pos : int;  (** its index among its parent's [args] *)
    (* for a conjunction or disjunction: how many arguments currently have
       the absorbing value ([false] for a conjunction) or no value, so that
       changing some arguments costs those arguments and not all of them *)
    mutable nhit : int;
    mutable nnone : int;
    mutable cur : v option;
    mutable dirty : bool;
    mutable dirty_args : int list;
  }

  (* The compiled trees of one assignment: each live constant's leaves, and
     what [update] changed, for [commit] or [rollback] *)
  type forest = {
    leaves : (int, inc list) Hashtbl.t;
    mutable undo : (inc * v option * int * int) list;
    mutable saved : (int * v option) list;
    mutable updated : int;  (** nodes recomputed so far, a cost measure *)
  }

  let forest () =
    { leaves = Hashtbl.create (module Int); undo = []; saved = []; updated = 0 }

  let value_of f = try Some (f ()) with Unsupported -> None

  let mk node args cur =
    { node; args; parent = None; pos = 0; nhit = 0; nnone = 0; cur;
      dirty = false; dirty_args = [] }

  let absorbing_of kind = Stdlib.(kind = Z3enums.OP_OR)

  let classify absorbing = function
    | Some (VB b) when Bool.(b = absorbing) -> `Hit
    | Some (VB _) -> `Pass
    | _ -> `None

  (* [live i] says which constants may change later; a subtree with none
     below it is folded to its value and its children dropped, so the result
     holds only the paths to a live constant, whose leaves are registered in
     [forest] *)
  let compile ?(forest = forest ()) ~live values t =
    let rec go t =
      match t with
      | Num _ | Bool _ -> (mk t [||] (value_of (fun () -> eval values t)), false)
      | Key i ->
          let c = mk t [||] values.(i) in
          if live i then (
            Hashtbl.add_multi forest.leaves ~key:i ~data:c;
            (c, true))
          else (c, false)
      | App (kind, ts) ->
          let cs = List.map ts ~f:go in
          let args = Array.of_list (List.map cs ~f:fst) in
          let has_live = List.exists cs ~f:snd in
          let cur =
            value_of (fun () ->
                apply kind
                  (Array.to_list
                     (Array.map args ~f:(fun a ->
                          lazy
                            (match a.cur with
                            | Some v -> v
                            | None -> raise Unsupported)))))
          in
          if not has_live then (mk (Bool false) [||] cur, false)
          else
            let c = mk t args cur in
            Array.iteri args ~f:(fun p a ->
                a.parent <- Some c;
                a.pos <- p);
            (match kind with
            | OP_AND | OP_OR ->
                let absorbing = absorbing_of kind in
                Array.iter args ~f:(fun a ->
                    match classify absorbing a.cur with
                    | `Hit -> c.nhit <- c.nhit + 1
                    | `None -> c.nnone <- c.nnone + 1
                    | `Pass -> ())
            | _ -> ());
            (c, true)
    in
    fst (go t)

  (* recompute a node marked dirty from its arguments, recording what it was *)
  let rec reeval forest values n =
    if not n.dirty then n.cur
    else (
      forest.undo <- (n, n.cur, n.nhit, n.nnone) :: forest.undo;
      forest.updated <- forest.updated + 1;
      let v =
        match n.node with
        | Key j -> values.(j)
        | Num _ | Bool _ -> n.cur
        | App (((OP_AND | OP_OR) as kind), _) ->
            let absorbing = absorbing_of kind in
            List.iter n.dirty_args ~f:(fun p ->
                let c = n.args.(p) in
                (match classify absorbing c.cur with
                | `Hit -> n.nhit <- n.nhit - 1
                | `None -> n.nnone <- n.nnone - 1
                | `Pass -> ());
                match classify absorbing (reeval forest values c) with
                | `Hit -> n.nhit <- n.nhit + 1
                | `None -> n.nnone <- n.nnone + 1
                | `Pass -> ());
            if n.nhit > 0 then Some (VB absorbing)
            else if n.nnone > 0 then None
            else Some (VB (not absorbing))
        | App (kind, _) ->
            (* every argument is recomputed first, so that the whole path is
               cleaned however the connective short-circuits *)
            let vs = Array.map n.args ~f:(reeval forest values) in
            value_of (fun () ->
                apply kind
                  (Array.to_list
                     (Array.map vs ~f:(fun v ->
                          lazy (match v with Some v -> v | None -> raise Unsupported)))))
      in
      n.cur <- v;
      n.dirty <- false;
      n.dirty_args <- [];
      v)

  (* [update forest values changes] sets each [values.(i)] to its new value
     and recomputes every node above a changed live constant, each once; it
     returns the roots so recomputed.  Contract: afterwards every node's
     [cur] is its value under [values]; [commit] keeps that, [rollback]
     restores the nodes and [values] as they were before the [update]. *)
  let update forest values changes =
    let roots = ref [] in
    let rec mark n =
      if not n.dirty then (
        n.dirty <- true;
        match n.parent with
        | None -> roots := n :: !roots
        | Some p ->
            p.dirty_args <- n.pos :: p.dirty_args;
            mark p)
    in
    List.iter changes ~f:(fun (i, v) ->
        forest.saved <- (i, values.(i)) :: forest.saved;
        values.(i) <- v;
        List.iter (Hashtbl.find_multi forest.leaves i) ~f:mark);
    List.iter !roots ~f:(fun r -> ignore (reeval forest values r));
    !roots

  let commit forest =
    forest.undo <- [];
    forest.saved <- []

  let rollback forest values =
    List.iter forest.undo ~f:(fun (n, cur, nhit, nnone) ->
        n.cur <- cur;
        n.nhit <- nhit;
        n.nnone <- nnone);
    List.iter forest.saved ~f:(fun (i, v) -> values.(i) <- v);
    commit forest

  let holds_root (n : inc) =
    match n.cur with Some (VB b) -> Some b | _ -> None
end

(* The universal reading of a goal clause over functional predicates, as the
   synthesis query states it under [parametric.fn_goal_constraint = Universal].
   [close ~uni_senv fml] binds universally, in one block at the top, exactly
   the free term variables of [fml] that [uni_senv] (the clause's own
   variables) names, and leaves every other free variable (a template
   parameter) free.
   Contract: no variable of [uni_senv] is free in the result; the free
   variables outside [uni_senv] are those of [fml]; the result implies [fml]
   in every model (it is [fml]'s closure over those variables), and is [fml]
   itself, physically, when [fml] has no such variable. *)
module FnGoalClosure = struct
  (** whether a clause is a goal over functional predicates, the clauses the
      synthesis query states with each predicate's function template
      substituted: no head atom, and at least one body atom, every one an
      application of a functional predicate ([is_fn]) to one variable.

      The body must be non-empty.  A clause with no atom at all -- one that
      mentions no unknown, which the elimination leaves when it cannot decide
      a resolvent -- passes the "every body atom" test vacuously, and was
      asserted as its pure part with its variables free: a question about the
      pure part's satisfiability that names no template parameter, so its
      answer selects no candidate, while the solver had to decide it on every
      synthesis query.  On a Rust-derived input whose unknown-free clauses are
      quantified sequence formulas it made every query run out of its budget,
      round after round.  The clause stays in the problem, and validation
      checks it as it checks every clause. *)
  let is_fn_goal_clause ~is_fn (pos, neg) =
    Set.is_empty pos
    && (not (Set.is_empty neg))
    && Set.for_all neg ~f:(fun t ->
           match Logic.Term.let_apps t with
           | Logic.Var (tvar, _), [ Logic.Var _ ] -> is_fn tvar
           | _ -> false)

  let close ~uni_senv fml =
    Formula.mk_forall_if_bounded
      (Set.to_list
      @@ Set.filter (Formula.term_sort_env_of fml)
           ~f:(fst >> Map.Poly.mem uni_senv))
      fml
end

(* A cheap negative answer to the question "does this formula have a free
   variable of sort [SString], or the string constant symbol anywhere?", which
   [cgen] asks of every disjunct it assembles and of every constraint (by
   collecting the free-variable environment and the function-symbol set, two
   set-building traversals of the whole formula).

   Contract: [may_mention phi = false] implies that
   [Formula.term_sort_env_of phi] holds no pair whose sort satisfies
   [Term.is_string_sort] and [Formula.funsyms_of phi] holds no [StrConst], and
   that neither raises.  Argument: every pair of [term_sort_env_of] comes from a
   variable node carrying that sort or from an uninterpreted [FVar] symbol whose
   sort is built from its argument and result sorts (a string sort only when it
   has no arguments and returns a string); every element of [funsyms_of] is a
   function symbol of some application node.  The walk below visits every term
   node -- inside atoms, predicate fixpoints, binders' random terms, embedded
   formulas, array lambdas and lets -- and answers [true] at any variable of
   string sort (bound or free), any [FVar] with a string argument or result,
   any [StrConst], and any [LetRec] (where [funsyms_of] raises).  So [false] is
   exact; [true] says nothing, and callers then ask the full question.  It
   allocates nothing and stops at the first hit. *)
module StringMention = struct
  let rec may_mention_term = function
    | Term.Var (_, s, _) -> Term.is_string_sort s
    | Term.FunApp (fsym, args, _) ->
        (match fsym with
        | T_string.StrConst _ -> true
        | FVar (_, sargs, sret) ->
            Term.is_string_sort sret || List.exists sargs ~f:Term.is_string_sort
        | T_bool.Formula phi -> may_mention phi
        | _ -> false)
        || List.exists args ~f:may_mention_term
    | Term.LetTerm (_, s, def, body, _) ->
        Term.is_string_sort s || may_mention_term def || may_mention_term body

  and may_mention_atom = function
    | Atom.True _ | Atom.False _ -> false
    | Atom.App (pred, args, _) ->
        (match pred with
        | Predicate.Fixpoint def -> may_mention def.body
        | Predicate.Var _ | Predicate.Psym _ -> false)
        || List.exists args ~f:may_mention_term

  and may_mention = function
    | Formula.Atom (atom, _) -> may_mention_atom atom
    | Formula.UnaryOp (_, phi, _) -> may_mention phi
    | Formula.BinaryOp (_, phi1, phi2, _) -> may_mention phi1 || may_mention phi2
    | Formula.Bind (binder, _, phi, _) ->
        (match binder with
         | Formula.Random rand -> List.exists (Rand.terms_of rand) ~f:may_mention_term
         | _ -> false)
        || may_mention phi
    | Formula.LetRec _ -> true
    | Formula.LetFormula (_, s, def, phi, _) ->
        Term.is_string_sort s || may_mention_term def || may_mention phi

  (* The full question the quick one answers negatively: a free variable of
     sort [SString] or a [StrConst] symbol; a failure to answer counts as
     "may mention strings". *)
  let full phi =
    try
      Set.exists (Formula.term_sort_env_of phi) ~f:(snd >> Term.is_string_sort)
      || Set.exists (Formula.funsyms_of phi) ~f:(function
           | T_string.StrConst _ -> true
           | _ -> false)
    with exn_ when not (Common.Timer.is_async exn_) -> true

  (* COAR_EXACT_CROSSCHECK set: where [may_mention] answered [false], the full
     question is asked too and a [true] reported on stderr *)
  let crosscheck phi =
    PropLogic.Formula.crosscheck_tick ();
    if full phi then
      Stdlib.prerr_endline "exact-crosscheck: StringMention DIFFERS"
end

module DisjunctionAssembly = struct
  (* One atom's share of the constraint: the disjunct set it contributes after
     conversion and simplification, the free variables of its substituted
     term (which decide the parameters the clause binds), and whether any of
     those disjuncts mentions the theory of strings. *)
  type derived = {
    leaves : Formula.t Set.Poly.t;
    fvs : Ident.tvar Set.Poly.t;
    stringy : bool;
  }

  (* The question [cgen]'s caller asks of a constraint, per disjunct.  A
     failure to answer counts as "may mention strings", which only sends the
     caller back to asking the question of the whole formula. *)
  let stringy_disjunct phi =
    if not (StringMention.may_mention phi) then (
      if PropLogic.Formula.crosscheck then StringMention.crosscheck phi;
      false)
    else StringMention.full phi

  (* [subst] is [Logic.Term.subst] or a substitution alpha-equivalent to it
     on beta-normal input; the share is then the same up to bound names. *)
  let derive ?(subst = fun env t -> Logic.Term.subst env t) ~temp_param_senv
      ~(params : Logic.sort_env_list) ~sub term =
    let term = match sub with None -> term | Some sub -> subst sub term in
    let fvs = Logic.Term.fvs_of term in
    let env =
      List.fold params ~init:temp_param_senv ~f:(fun env (x, s) ->
          if Set.mem fvs x then Map.Poly.set env ~key:x ~data:s else env)
    in
    let leaves =
      Set.Poly.union_list
      @@ List.map ~f:(fun leaf ->
             Formula.disjuncts_of @@ Evaluator.simplify leaf)
      @@ Evaluator.disj_leaves []
      @@ Logic.ExtTerm.to_old_fml Map.Poly.empty env term
    in
    { leaves; fvs; stringy = Set.exists leaves ~f:stringy_disjunct }

  (* [Evaluator.simplify]'s binder case for a [Forall] over one variable,
     applied to the already simplified body, innermost binder first. *)
  let shell (params : Logic.sort_env_list) body =
    List.fold_right params ~init:body ~f:(fun (x, s) r ->
        let bound = [ (x, Logic.ExtTerm.to_old_sort s) ] in
        match r with
        | Formula.Bind (Formula.Forall, bounds', phi'', _) ->
            Formula.mk_bind Formula.Forall (bounds' @ bound) phi''
        | r -> Formula.mk_bind Formula.Forall bound r)

  (* [parts] are the atoms' shares; see the postcondition above. *)
  let assemble ~(params : Logic.sort_env_list) (parts : derived list) =
    let ftv = Set.Poly.union_list @@ List.map parts ~f:(fun d -> d.fvs) in
    let bounds = List.filter params ~f:(fst >> Set.mem ftv) in
    ( shell bounds @@ Evaluator.simplify_or @@ Set.Poly.union_list
      @@ List.map parts ~f:(fun d -> d.leaves),
      not (List.exists parts ~f:(fun d -> d.stringy)) )

  (* What [assemble] stands for, for the checks that compare the two. *)
  let reference ~temp_param_senv ~(params : Logic.sort_env_list) ~sub terms =
    let phi = Logic.BoolTerm.or_of terms in
    Evaluator.simplify
    @@ Logic.ExtTerm.to_old_fml Map.Poly.empty temp_param_senv
    @@ Logic.BoolTerm.forall params
    @@ match sub with None -> phi | Some sub -> Logic.Term.subst sub phi

  (* The precondition on the terms: at least two, and none a Boolean literal,
     which [or_of] would drop or stop at. *)
  let applicable terms =
    List.length terms >= 2
    && List.for_all terms ~f:(function
         | Logic.Con ((Logic.BoolTerm.True | Logic.BoolTerm.False), _) -> false
         | _ -> true)
end

module type SolutionTemplateType = sig
  (*val initialize : unit -> unit*)
  val synthesize : int -> State.u -> candidate
  val init_incr : unit -> unit
end

type learned_qualifier_effect = No_new | Retained_unread | Progress

let qualifier_change_is_read (module FT : Template.Function.Type) ~changed =
  changed && FT.reads_learned_qualifiers ()

(* A learned qualifier is progress only when the current template shape reads
   it.  [Retained_unread] keeps the qualifier for a later shape growth without
   repeating the same candidate search or resetting its failure count. *)
let learned_qualifier_effect ft ~has_new =
  if not has_new then No_new
  else if qualifier_change_is_read ft ~changed:true then Progress
  else Retained_unread

(* Vocabulary reduction changes the current candidate space when a term was
   removed, or when a removed qualifier is read by the current shape. *)
let reduced_vocabulary_is_progress ft ~quals_changed ~terms_changed =
  terms_changed || qualifier_change_is_read ft ~changed:quals_changed

module Make
    (RLCfg : RLConfig.ConfigType)
    (Cfg : Config.ConfigType)
    (WfRegionState : sig
      val state : WfRegion.t
    end)
    (CellWitnessState : sig
      val state : CellQual.WitnessState.t
    end)
    (GoalReadsState : sig
      val state : GoalReads.t
    end)
    (APCSP : PCSP.Problem.ProblemType) : SolutionTemplateType = struct
  let config = Cfg.config

  (* [parametric.freshness_by_index]: a process-wide switch, set once here *)
  let () =
    if
      config.parametric.freshness_by_index
      && not (Atomic.exchange Logic.Term.freshness_by_index true)
    then Common.PhaseTime.event "freshness-by-index/on"

  let id = PCSP.Problem.id_of APCSP.problem

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_id id

  module TemplateUpdateStrategy :
    TemplateUpdateStrategy.TemplateUpdateStrategyType =
    TemplateUpdateStrategy.Make
      (RLCfg)
      (struct
        let config = config.update_strategy
      end)
      (APCSP)

  (* [stage_step_preimages] in force: the configured generator has
     [families.step_preimages] on, and nothing reads every unknown's set at
     once *)
  let staged_step_preimages =
    config.stage_step_preimages
    && (ExtFile.unwrap_or_abort config.qualifier_generator)
         .Qualifier.Generator.Config.families
         .Qualifier.Generator.Config.step_preimages
    && (not config.learning.extract.terms)
    && not config.learning.reduce_quals_terms

  (* The generator the hypothesis spaces start from: the configured one, or
     under [staged_step_preimages] the same with [families.step_preimages]
     off, so that until the release ([release_step_preimages]) the run builds
     what it builds with the family off. *)
  module QualifierGenerator =
    Qualifier.Generator.Make
      (struct
        let config =
          let c = ExtFile.unwrap_or_abort config.qualifier_generator in
          if staged_step_preimages then
            let open Qualifier.Generator.Config in
            { c with families = { c.families with step_preimages = false } }
          else c
      end)
      (APCSP)

  (* Under [staged_step_preimages], the configured generator (the family on),
     applied when the first staged set is released: its construction is
     where the family's eliminations are made. *)
  let full_qualifier_generator =
    lazy
      (let module G =
         Qualifier.Generator.Make
           (struct
             let config = ExtFile.unwrap_or_abort config.qualifier_generator
           end)
           (APCSP)
       in
       (module G : Qualifier.Generator.GeneratorType))

  (* [defer_unread_qualifiers] in force: the sets below are not read for
     every unknown at once, which is what [learning.extract.terms] and
     [learning.reduce_quals_terms] do *)
  let defer_unread =
    config.defer_unread_qualifiers
    && (not config.learning.extract.terms)
    && not config.learning.reduce_quals_terms

  (* [f] computed at its first call and remembered once it has returned.
     Unlike [lazy], a call that raises (a timeout from the signal handler)
     leaves nothing remembered, so a later call computes it again rather
     than raising the same exception. *)
  let memo_thunk f =
    let memo = ref None in
    fun () ->
      match !memo with
      | Some v -> v
      | None ->
          let v = f () in
          memo := Some v;
          v

  (* Each unknown's generated qualifiers, as a suspension.  Without
     [defer_unread] every one is forced right here, one unknown after
     another in the order of the map, which is the order and the place they
     were always built in; with it an unknown's set is built when
     [quals_terms_map] first needs it. *)
  let extracted_qualifiers =
    if not config.learning.extract.qualifiers then Map.Poly.empty
    else
      let m =
        Map.Poly.fold (PCSP.Problem.senv_of APCSP.problem) ~init:Map.Poly.empty
          ~f:(fun ~key:(Ident.Tvar name) ~data:sort acc ->
            let args =
              LogicOld.sort_env_list_of_sorts
              @@ List.map (Logic.Sort.args_of sort) ~f:Logic.ExtTerm.to_old_sort
            in
            let quals =
              memo_thunk (fun () ->
                (* one predicate's qualifiers at a time: a safe point to end
                   a probe whose strict deadline has passed *)
                PCSatCommon.SolveDeadline.check_at_stage ();
                Common.PhaseTime.with_phase "generate-extracted" @@ fun () ->
                Set.Poly.map ~f:snd
                @@ QualifierGenerator.generate (Ident.Pvar name) args
                     Set.Poly.empty
                     (Map.Poly.empty, ClauseGraph.create ())
                     0)
            in
            Map.Poly.add_exn acc ~key:(Ident.Pvar name) ~data:(args, quals))
      in
      if not defer_unread then
        Map.Poly.iter m ~f:(fun (_, quals) -> ignore (quals ()));
      m

  let extracted_terms =
    if not config.learning.extract.terms then Map.Poly.empty
    else
      Map.Poly.map extracted_qualifiers ~f:(fun (args, phis) ->
          let phis = phis () in
          ( args,
            (* The terms the *qualifier learning* fits atoms over.  Concretely:
               every qualifier this predicate has is a candidate atom such as
               [i <= len(s)], and what is kept here is the compound non-Boolean
               TOP-LEVEL TERMS occurring in those -- [len(s)], [i + 1], [x * 2].
               The learning then fits affine combinations of them as new atoms,
               which is the half of the language the synthesis template cannot
               express, since its holes are filled with qualifiers rather than
               built from terms.  Calling this set a "vocabulary" is convenient
               and misleading: it is a set of terms, and its size is a count of
               terms, not of predicates or of symbols.

               They are NOT private to it, and a comment here used to say they
               were -- that the synthesis template is built with no terms at all
               for an ordinary predicate, so nothing here reaches it and nothing
               here widens what the synthesizer can propose.  Measured, the set
               reaches the hypothesis space: on a four-clause datatype problem
               the space goes from 9 qualifiers and 0 terms to 14 qualifiers and
               8 terms, and the loop from one hypothesis-space update answering
               `sat` in 0.4 s to 204 updates and no answer at 45 s.  The
               qualifier generator expands these terms, so they widen the space
               the synthesizer searches as well as the one learning fits.

               That is why the cost of switching this on is not a function of how
               MANY terms there are: on the file above a bound of ONE loses the
               answer exactly as an unbounded vocabulary does, and switching the
               learning itself off does not give it back.

               Only each qualifier's top-level terms are collected.  Neither
               every subterm (74 terms become 150 on one predicate) nor each
               term with its additive constant removed (74 become 114) would
               serve a purpose: the reason for either is to put an atom within
               the synthesis template's reach, which these terms cannot do, and
               a missing atom is supplied on the qualifier side instead.  With
               the plain extraction the learning works: on an input where the
               learning otherwise reports that it learned nothing, it learns,
               and the synthesizer's unsat cores fall from 348 to 1. *)
            let all =
              Template.Vocabulary.Terms.compound_of
                ~mention_param:config.learning.extract.terms_mention_a_param
                ~params:args phis
            in
            Debug.print
            @@ lazy (sprintf "vocabulary before bound: %d" (Set.length all));
            Template.Vocabulary.Terms.bound config.learning.extract.max_terms
              all ))

  (* The constants a set of formulas offers the hypothesis space: each
     integer, real and bit-vector literal other than 0, 1 and -1 with its
     negation, and each string literal. *)
  let consts_in_formulas = Template.Vocabulary.Constants.of_formulas

  let extracted_consts =
    if not config.learning.extract.constants then Map.Poly.empty
    else
      let str_consts =
        Template.Vocabulary.Constants.strings_of
          (PCSP.Problem.old_formulas_of APCSP.problem)
      in
      let m =
        Map.Poly.mapi extracted_qualifiers ~f:(fun ~key ~data:(_, phis) ->
            memo_thunk (fun () ->
               let phis = phis () in
               Set.union str_consts
               @@ consts_in_formulas
               @@
               match config.learning.extract.constants_from with
               | Its_qualifiers -> phis
               | Clauses_mentioning_it ->
                   Set.filter ~f:(fun phi -> Set.mem (Formula.pvs_of phi) key)
                   @@ PCSP.Problem.old_formulas_of APCSP.problem
               | All_clauses -> PCSP.Problem.old_formulas_of APCSP.problem))
      in
      (* forced here unless deferred, as [extracted_qualifiers] is *)
      if not defer_unread then
        Map.Poly.iter m ~f:(fun consts -> ignore (consts ()));
      m

  (* The absolute value of every integer literal the (preprocessed) problem
     mentions, including those inside the arguments of a predicate application,
     where no extracted qualifier sees them.  The absolute value because
     normalization moves a bound to one side: [x >= 11] is printed and stored
     as [0 <= -11 + x].  Forced only by a template that asks for it. *)
  let problem_int_consts =
    lazy
      (Template.Vocabulary.Constants.abs_ints_of
         (PCSP.Problem.old_formulas_of APCSP.problem))

  (* the problem's constraints, forced only by a template that reads the
     array writes they perform *)
  let problem_formulas =
    lazy (Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem))

  (* whether the problem has a well-founded unknown; the kind map keeps the
     unknowns preprocessing eliminated, so this is the input's shape *)
  let problem_has_wf =
    lazy
      (Map.Poly.exists (PCSP.Problem.kind_map_of APCSP.problem) ~f:Kind.is_wf)

  (* the problem's clauses, forced only by a template that reads its
     self-loops *)
  let problem_clauses =
    lazy
      (match PCSP.Problem.clauses_of_opt APCSP.problem with
      | None -> []
      | Some cls ->
          Set.to_list
          @@ ClauseSet.to_old_clause_set (PCSP.Problem.senv_of APCSP.problem) cls)

  (* The finite-domain positions per unknown, inferred once from the clauses
     when the tuple table is on ([tuple_table]); empty otherwise. *)
  let finite_domain_positions : (Ident.tvar, int list) Map.Poly.t =
    match config.tuple_table with
    | Config.Off -> Map.Poly.empty
    | Config.Lazy_tuples _ | Config.Per_position _ ->
        let positions =
          PCSatCommon.FiniteDomainArgs.positions_of
            (PCSP.Problem.senv_of APCSP.problem)
            (Lazy.force problem_clauses)
        in
        Debug.print
        @@ lazy
             (sprintf "finite-domain positions: %s"
                (String.concat_map_list ~sep:"; " (Map.Poly.to_alist positions)
                   ~f:(fun (tvar, ps) ->
                     sprintf "%s: [%s]" (Ident.name_of_tvar tvar)
                       (String.concat ~sep:"," (List.map ps ~f:string_of_int)))));
        positions

  (* the tuple tables in use, by unknown: the finite-domain positions, the
     table's labelling of a tuple and its count of the rows a set of tuples
     needs ([Template.PredicateTable.TableType]) *)
  let tuple_tables :
      ( Ident.tvar,
        int list
        * (Z.t list -> parameter_update_type list) ref
        * (Z.t list list -> int) ref )
      Map.Poly.t
      ref =
    ref Map.Poly.empty

  (* the version space the templates are being generated for, read by the
     tuple tables to see the examples; set by [initialize_templates] *)
  let current_vs = (* global-ok: one per [Make] instance *) ref None

  (* per table, how many rows the examples' tuples needed when the templates
     were last generated: more now means a tuple without a row, and a rebuild *)
  let tuple_counts_at_rebuild : (Ident.tvar, int) Hashtbl.Poly.t =
    Hashtbl.Poly.create ()

  (* The tuples at [positions] of the atoms of [pvar] in an example clause
     whose arguments at those positions are all integer literals, and
     whether the clause has an atom of [pvar] with some other argument there
     (a parametric atom's parameter, a term): such an atom belongs to no
     single row. *)
  let tuples_of_exclause positions pvar (clause : ExClause.t) =
    let atoms = Set.to_list (Set.union clause.positive clause.negative) in
    List.fold atoms ~init:([], false) ~f:(fun (tuples, symbolic) atom ->
        match (ExAtom.pvar_of atom, ExAtom.args_of atom) with
        | Some pvar', Some args when Ident.pvar_equal pvar pvar' -> (
            let values =
              List.map positions ~f:(fun i ->
                  Option.bind (List.nth args i)
                    ~f:PCSatCommon.FiniteDomainArgs.int_literal_of)
            in
            match Option.all values with
            | Some t -> (t :: tuples, symbolic)
            | None -> (tuples, true))
        | _ -> (tuples, symbolic))

  (* the tuples at [positions] in the examples' atoms of [tvar] -- under
     [positive_rows], in the decided positive examples' positive atoms --
     sorted and without duplicates *)
  let tuples_of_examples vs tvar positions =
    let pvar = Ident.tvar_to_pvar tvar in
    let clauses =
      match config.tuple_table with
      | Config.Lazy_tuples { positive_rows = true; _ } ->
          let pos, _, _ = VersionSpace.pos_neg_und_examples_of vs in
          Set.to_list
          @@ Set.Poly.map pos ~f:(fun (clause : ExClause.t) ->
                 { clause with negative = Set.Poly.empty })
      | _ -> Set.to_list (VersionSpace.examples_of vs)
    in
    List.dedup_and_sort ~compare:(List.compare Z.compare)
    @@ List.concat_map clauses ~f:(fun clause ->
           fst (tuples_of_exclause positions pvar clause))

  (* The labels an example clause's constraint carries for [tvar]: with a
     tuple table, one per tuple of the clause's atoms of [tvar] whose
     finite-domain arguments are literals, so that a core naming the
     constraint grows those rows alone; the template's own label ([default],
     which grows every row) beside them where some atom's tuple is not
     literal; [default] alone without a table. *)
  let row_labels_of (clause : ExClause.t) tvar default =
    match Map.Poly.find !tuple_tables tvar with
    | None -> [ (tvar, default) ]
    | Some (positions, row_labels, _) ->
        let tuples, symbolic =
          tuples_of_exclause positions (Ident.tvar_to_pvar tvar) clause
        in
        let own =
          List.concat_map tuples ~f:(fun t ->
              List.map (!row_labels t) ~f:(fun l -> (tvar, l)))
        in
        if symbolic || List.is_empty own then (tvar, default) :: own else own

  (* The number of times the templates have been updated after a failed or
     unproductive synthesis query (each [TemplateUpdateStrategy.update] of
     this solve).  It is what widens a template tier restriction
     ([hidden_positions] below): never reset, so the restriction only widens. *)
  let template_updates = ref 0 (* global-ok: one functor application per solve *)

  let template_modules :
      (Ident.tvar, (module Template.Function.Type)) Map.Poly.t =
    Map.Poly.mapi (PCSP.Problem.senv_of APCSP.problem)
      ~f:(fun ~key:tvar ~data ->
        let module Arg = struct
          let name = tvar

          (* The argument positions the template may not read yet, by the
             problem's template tiers ([PCSP.Params.template_tiers_at]):
             with [n] template updates so far, the positions whose tier is
             above the [n]-th smallest distinct tier (counted from 0) of
             this unknown.  Empty once [n] reaches the number of distinct
             tiers less one, and always for an unknown without tiers.  So
             every failed or unproductive synthesis round makes one more
             tier readable, until every argument is. *)
          let hidden_positions () =
            match
              PCSP.Params.template_tiers_at
                (PCSP.Problem.params_of APCSP.problem)
                tvar
                ~arity:(List.length (Logic.Sort.args_of data))
            with
            | None -> []
            | Some tiers ->
                let distinct = List.dedup_and_sort ~compare:Int.compare tiers in
                let n = !template_updates in
                if n >= List.length distinct - 1 then []
                else
                  let threshold = List.nth_exn distinct n in
                  List.filter_mapi tiers ~f:(fun i t ->
                      if t > threshold then Some i else None)

          let sorts =
            List.map ~f:Logic.ExtTerm.to_old_sort @@ Logic.Sort.args_of data

          let fenv = PCSP.Problem.fenv_of APCSP.problem
          let sol_space = PCSP.Problem.sol_space_of APCSP.problem
          let id = id
          let adm =
            Option.value ~default:Kind.Adm_expectation
            @@ PCSP.Problem.adm_of APCSP.problem tvar
          let nwf_tag = PCSP.Problem.nwf_tag_of APCSP.problem tvar

          (* the tag pairs of every member of [tvar]'s parity family, read
             from the kind map (which keeps the members preprocessing
             eliminated); empty for an unknown of no parity family *)
          let family_calls =
            match nwf_tag with
            | None -> []
            | Some (nwf, _) ->
                Map.Poly.fold
                  (PCSP.Problem.kind_map_of APCSP.problem)
                  ~init:[]
                  ~f:(fun ~key:_ ~data acc ->
                    match data with
                    | Kind.Parity (nwf', lr)
                      when Ident.tvar_equal nwf'.name nwf.name ->
                        lr :: acc
                    | _ -> acc)

          let problem_int_consts = problem_int_consts
          let problem_formulas = problem_formulas
          let problem_clauses = problem_clauses
          let problem_has_wf = problem_has_wf

          (* the path list is one contract between the template and the
             example expansion, so the array template takes its sequence
             setting from here; a sentinel cell exists only where sequences
             have cells *)
          let sequence_cells = config.cells.sequence_cells

          let sequence_sentinel_cell =
            config.cells.sequence_cells && config.cells.sequence_sentinel_cell

          (* over [x1 ... xn], normalised as the generator normalises them;
             a literal [true]/[false] is dropped *)
          let declared_atoms =
            lazy
              (match
                 PCSP.Params.candidate_atoms_at
                   (PCSP.Problem.params_of APCSP.problem)
                   tvar sorts
               with
              | None -> []
              | Some (xs, atoms) ->
                  let sub =
                    Map.Poly.of_alist_exn
                    @@ List.map2_exn xs (LogicOld.sort_env_list_of_sorts sorts)
                         ~f:(fun (x, _) (y, s) -> (x, LogicOld.Term.mk_var y s))
                  in
                  List.filter_map atoms ~f:(fun phi ->
                      let phi =
                        Normalizer.normalize @@ Evaluator.simplify
                        @@ LogicOld.Formula.subst sub phi
                      in
                      if LogicOld.Formula.(is_true phi || is_false phi) then None
                      else Some phi))
        end in
        if PCSP.Problem.is_bool_valued_ord_pred APCSP.problem tvar then
          let plain () : (module Template.Function.Type) =
            match config.predicate_template with
            | DNF predicate_template ->
                (module Template.PredicateDNF.Make
                          (struct
                            let config =
                              ExtFile.unwrap_or_abort predicate_template
                          end)
                          (Arg) : Template.Function.Type)
            | Flex predicate_template ->
                (module Template.PredicateFlex.Make
                          (struct
                            let config =
                              ExtFile.unwrap_or_abort predicate_template
                          end)
                          (Arg) : Template.Function.Type)
            | Arrays predicate_template ->
                (module Template.PredicateArrays.Make
                          (struct
                            let config =
                              ExtFile.unwrap_or_abort predicate_template
                          end)
                          (Arg) : Template.Function.Type)
          in
          let table ~groups ~unseen_true ~pairs ~indicator_classes
              ~indicator_qualifiers ~key_qualifiers ~position_literals
              ~indicators_in_all_rows ~shared_shape ~classes ~class_role
              ~verbose positions :
              (module Template.Function.Type) =
            let row_labels = ref (fun _ -> []) in
            let row_count = ref List.length in
            tuple_tables :=
              Map.Poly.set !tuple_tables ~key:tvar
                ~data:(positions, row_labels, row_count);
            (module Template.PredicateTable.Make
                      (struct
                        let positions = positions
                        let groups = groups

                        let tuples () =
                          match !current_vs with
                          | None -> []
                          | Some vs -> tuples_of_examples vs tvar positions

                        let member = plain
                        let row_labels = row_labels
                        let row_count = row_count
                        let unseen_true = unseen_true
                        let pairs = pairs
                        let indicator_classes = indicator_classes
                        let indicator_qualifiers = indicator_qualifiers
                        let key_qualifiers = key_qualifiers
                        let position_literals = position_literals
                        let indicators_in_all_rows = indicators_in_all_rows
                        let shared_shape = shared_shape
                        let classes = classes
                        let class_role = class_role
                        let verbose = verbose
                      end)
                      (Arg) : Template.Function.Type)
          in
          match
            (config.tuple_table, Map.Poly.find finite_domain_positions tvar)
          with
          | Config.Lazy_tuples settings, Some positions ->
              table ~groups:[ positions ] ~unseen_true:false
                ~pairs:Template.PredicateTable.Pairs_never
                ~indicator_classes:[] ~indicator_qualifiers:0
                ~key_qualifiers:false ~position_literals:[]
                ~indicators_in_all_rows:false
                ~shared_shape:settings.shared_shape ~classes:[]
                ~class_role:false ~verbose:settings.verbose positions
          | Config.Per_position settings, Some positions ->
              let literals p =
                PCSatCommon.FiniteDomainArgs.literals_at
                  (Lazy.force problem_clauses) tvar p
              in
              (* positions with equal literal sets, in order of their
                 first position, each ascending; classes of one position
                 left out *)
              let counting_classes =
                lazy
                  (List.filter_map
                     ~f:(fun (ds, ps) ->
                       if List.length ps >= 2 then Some (List.rev ps, ds)
                       else None)
                  @@ List.fold positions ~init:[] ~f:(fun acc p ->
                         let ds = literals p in
                         match
                           List.Assoc.find acc ds ~equal:(List.equal Z.equal)
                         with
                         | Some ps ->
                             List.Assoc.add acc ds (p :: ps)
                               ~equal:(List.equal Z.equal)
                         | None -> acc @ [ (ds, [ p ]) ]))
              in
              let indicator_classes =
                match settings.indicators with
                | Config.No_indicators -> []
                | Config.Per_value ->
                    List.map positions ~f:(fun p -> ([ p ], literals p))
                | Config.Counting -> Lazy.force counting_classes
              in
              (* [class_rows]: the Counting classes, each member paired with
                 the representative (the first member) at its control
                 position and, where every member owns as many arguments of
                 the same sorts, at its owned arguments in order *)
              let classes =
                if not settings.class_rows then []
                else
                  List.map (Lazy.force counting_classes) ~f:(fun (members, _) ->
                      let owned =
                        PCSatCommon.FiniteDomainArgs.owned_args
                          (Lazy.force problem_clauses) tvar ~positions ~members
                      in
                      let owned_of p =
                        Option.value ~default:[]
                          (List.Assoc.find owned p ~equal:Int.equal)
                      in
                      let rep = List.hd_exn members in
                      let sorts_of = List.map ~f:(List.nth_exn Arg.sorts) in
                      let aligned =
                        List.for_all members ~f:(fun p ->
                            List.length (owned_of p) = List.length (owned_of rep)
                            && equal_sort_lists_exact (sorts_of (owned_of p))
                                 (sorts_of (owned_of rep)))
                      in
                      {
                        Template.PredicateTable.members;
                        swaps =
                          List.map members ~f:(fun p ->
                              if p = rep then (p, [])
                              else
                                ( p,
                                  (rep, p)
                                  ::
                                  (if aligned then
                                     List.zip_exn (owned_of rep) (owned_of p)
                                   else []) ));
                      })
              in
              if settings.verbose && settings.class_rows then
                Debug.print
                @@ lazy
                     (sprintf "[%s] class rows: %s" (Ident.name_of_tvar tvar)
                        (String.concat_map_list ~sep:"; " classes
                           ~f:(fun (c : Template.PredicateTable.position_class) ->
                             String.concat_map_list ~sep:" " c.swaps
                               ~f:(fun (p, pairs) ->
                                 sprintf "%d:{%s}" p
                                   (String.concat_map_list ~sep:","
                                      pairs ~f:(fun (i, j) ->
                                        sprintf "%d<->%d" i j))))));
              if settings.verbose then
                Debug.print
                @@ lazy
                     (sprintf "[%s] indicator classes: %s"
                        (Ident.name_of_tvar tvar)
                        (String.concat_map_list ~sep:"; " indicator_classes
                           ~f:(fun (ps, ds) ->
                             sprintf "[%s] at {%s}"
                               (String.concat ~sep:","
                                  (List.map ps ~f:string_of_int))
                               (String.concat ~sep:","
                                  (List.map ds ~f:Z.to_string)))));
              table
                ~groups:
                  ((if settings.shared then [ [] ] else [])
                  @ List.map positions ~f:List.return
                  @
                  match positions with
                  | p0 :: rest when settings.star_pairs ->
                      List.map rest ~f:(fun p -> [ p0; p ])
                  | _ -> [])
                ~unseen_true:settings.unseen_true
                ~pairs:
                  (match settings.pairs with
                  | Config.Never -> Template.PredicateTable.Pairs_never
                  | Config.After_failures { failures; max_pairs } ->
                      Template.PredicateTable.Pairs_after_failures
                        (failures, max_pairs))
                ~indicator_classes
                ~indicator_qualifiers:settings.indicator_qualifiers
                ~key_qualifiers:settings.key_qualifiers
                ~position_literals:
                  (List.map positions ~f:(fun p -> (p, literals p)))
                ~indicators_in_all_rows:settings.indicators_in_all_rows
                ~shared_shape:settings.shared_shape ~classes
                ~class_role:settings.class_role ~verbose:settings.verbose
                positions
          | _ -> plain ()
        else if
          PCSP.Problem.is_dwf_pred APCSP.problem tvar
          &&
          match config.dwf_predicate_template with
          | Union_of_wf _ -> true
          | Same_as_wf -> false
        then
          match (config.dwf_predicate_template, config.wf_predicate_template) with
          | Union_of_wf members, WF wf_predicate_template ->
              (module Template.DWFPredicate.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort wf_predicate_template
                        end)
                        (struct
                          let number = members
                        end)
                        (Arg) : Template.Function.Type)
          | _ ->
              (* refused when the configuration is loaded *)
              failwith
              @@ sprintf "not supported: %s" (Ident.name_of_tvar tvar)
        else if
          PCSP.Problem.(
            is_wf_pred APCSP.problem tvar || is_dwf_pred APCSP.problem tvar)
        then
          match config.wf_predicate_template with
          | WF wf_predicate_template ->
              (module Template.WFPredicate.Make
                        (struct
                          (* a shape the caller recorded for this unknown
                             raises the template's starting shape; only the
                             search order changes *)
                          let config =
                            let cfg =
                              ExtFile.unwrap_or_abort wf_predicate_template
                            in
                            match
                              PCSP.Params.template_shape_at
                                (PCSP.Problem.params_of APCSP.problem)
                                tvar
                            with
                            | None -> cfg
                            | Some shape ->
                                Template.WFPredicate.with_shape_floor cfg shape
                        end)
                        (Arg) : Template.Function.Type)
          | WF_Flex wf_predicate_template ->
              (module Template.WFPredicateFlex.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort wf_predicate_template
                        end)
                        (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_nwf_pred APCSP.problem tvar then
          match config.wf_predicate_template with
          | WF wf_predicate_template ->
              (module Template.NWFPredicate.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort wf_predicate_template
                        end)
                        (Arg) : Template.Function.Type)
          | WF_Flex _ ->
              failwith @@ sprintf "not supported: %s" (Ident.name_of_tvar tvar)
        else if PCSP.Problem.is_parity_pred APCSP.problem tvar then
          match config.wf_predicate_template with
          | WF wf_predicate_template ->
              (module Template.ParityPredicate.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort wf_predicate_template
                        end)
                        (struct
                          let config = config.parity_predicate_template
                        end)
                        (Arg) : Template.Function.Type)
          | WF_Flex _ ->
              failwith @@ sprintf "not supported: %s" (Ident.name_of_tvar tvar)
        else if PCSP.Problem.is_fn_pred APCSP.problem tvar then
          match config.fn_predicate_template with
          | FN fn_predicate_template ->
              (module Template.FNPredicate.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort fn_predicate_template
                        end)
                        (Arg) : Template.Function.Type)
          | FN_Flex fn_predicate_template ->
              (module Template.FNPredicateFlex.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort fn_predicate_template
                        end)
                        (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_tot_pred APCSP.problem tvar then
          let ne_config = ExtFile.unwrap_or_abort config.ne_predicate_template in
          let universal =
            Option.value_exn
              (Kind.tot_positions_of (PCSP.Problem.kind_of APCSP.problem tvar))
          in
          let functional relation =
            match config.fn_predicate_template with
            | FN fn_predicate_template ->
                (module Template.FNPredicate.MakeTot
                          (struct
                            let config =
                              ExtFile.unwrap_or_abort fn_predicate_template
                          end)
                          (Arg)
                          (struct
                            let universal = universal
                            let relation = relation
                          end) : Template.Function.Type)
            | FN_Flex _ ->
                failwith
                @@ sprintf
                     "not supported: a functional witness template for the \
                      total predicate %s needs the non-flexible functional \
                      predicate template"
                     (Ident.name_of_tvar tvar)
          in
          match ne_config.tot_witness_template with
          | Affine ->
              (module Template.NEPredicate.Make
                        (struct
                          let config = ne_config
                        end)
                        (Arg)
                        (struct
                          let universal = universal
                        end) : Template.Function.Type)
          | Functional -> functional false
          | Functional_or_relation -> functional true
        else if PCSP.Problem.is_adm_pred APCSP.problem tvar then
          (module Template.AdmPredicate.Make
                    (struct
                      let config =
                        ExtFile.unwrap_or_abort config.adm_predicate_template
                    end)
                    (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_integ_pred APCSP.problem tvar then
          (module Template.IntegPredicate.Make
                    (struct
                      let config =
                        ExtFile.unwrap_or_abort config.integ_predicate_template
                    end)
                    (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_int_fun APCSP.problem tvar then
          match config.int_function_template with
          | IntFun int_function_template ->
              (module Template.IntFunction.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort int_function_template
                        end)
                        (Arg) : Template.Function.Type)
          | IntFun_Flex int_function_template ->
              (module Template.IntFunctionFlex.Make
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort int_function_template
                        end)
                        (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_real_fun APCSP.problem tvar then
          (* The integer function template at sort [Real], configured by the
             same field: the family and its growth are the same, and only the
             result sort differs.  A real-valued unknown -- in particular a
             nullary one, a real constant such as a template parameter of a
             polynomial quantified entailment from the quantitative fixpoint
             solver -- otherwise fell through to the no-template refusal
             below, so a problem PCSat can search was answered [unknown]
             before any search. *)
          match config.int_function_template with
          | IntFun int_function_template ->
              (module Template.IntFunction.MakeReal
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort int_function_template
                        end)
                        (Arg) : Template.Function.Type)
          | IntFun_Flex int_function_template ->
              (module Template.IntFunctionFlex.MakeReal
                        (struct
                          let config =
                            ExtFile.unwrap_or_abort int_function_template
                        end)
                        (Arg) : Template.Function.Type)
        else if PCSP.Problem.is_regex APCSP.problem tvar then
          match config.regex_template with
          | RegEx regex_template ->
              (module Template.RegEx.Make
                        (struct
                          let config = ExtFile.unwrap_or_abort regex_template
                        end)
                        (Arg) : Template.Function.Type)
        else
          (* NOT "unsupported kind".  The chain above dispatches on the kind
             AND, in the ordinary-predicate arm, on the return sort being
             [bool]; an unknown of kind [Ord] returning anything else -- an
             SMT-LIB [declare-const] of a bit-vector or integer sort read as a
             constrained Horn problem -- falls through every arm and used to
             report its kind as the problem, which sends a reader to the kind
             table where everything is in order.  The sort is what no template
             covers, so say both.

             It is raised as its own exception rather than a [failwith] because
             it is an UNSUPPORTED INPUT and not an internal error: the caller
             turns it into [unknown], which is an ordinary answer, where a
             failure reaches the user as a backtrace and a sweep as a crash. *)
          raise
            (PCSP.Problem.NoTemplate
               (sprintf "no template for %s : %s of kind %s"
                  (Ident.name_of_tvar tvar)
                  (Term.str_of_sort @@ Logic.ExtTerm.to_old_sort
                  @@ Logic.Sort.ret_of data)
                  (Kind.str_of @@ PCSP.Problem.kind_of APCSP.problem tvar))))

  type qualifiers_map =
    ( Ident.tvar,
      (Ident.tvar * (Ident.tvar * (int * sort_env_list * Formula.t)) list) list
    )
    Map.Poly.t

  (* Print a qualifiers map in full -- every hole, every qualifier, every
     parameter with its sort.  Nothing calls it; it is the shape of that
     structure written down once, which is what makes it worth keeping. *)
  (* PORTED, UNCALLED. *)
  (* DUBIOUS as code -- it is a printer with no caller, kept only because it
     is the shape of a structure nothing else writes down. *)
  let _dump_qmap (qmap : qualifiers_map) =
    Map.Poly.iteri qmap ~f:(fun ~key ~data ->
        Debug.print @@ lazy (sprintf "key: %s" (Ident.name_of_tvar key));
        List.iter data ~f:(fun (hole, quals) ->
            Debug.print @@ lazy (sprintf " hole: %s" (Ident.name_of_tvar hole));
            List.iter quals ~f:(fun (param, (i, senv_list, phi)) ->
                Debug.print
                @@ lazy
                     (sprintf "  %s: row %d, %s" (Ident.name_of_tvar param) i
                        (Formula.str_of phi));
                List.iter senv_list ~f:(fun (tvar, sort) ->
                    Debug.print
                    @@ lazy
                         (sprintf "   %s : %s" (Ident.name_of_tvar tvar)
                            (Term.str_of_sort sort))))))

  (* [keep] selects the qualifiers the template of a hole is built from; the
     hole's parameters and arity are still read off the whole list, so a
     hole whose qualifiers are all dropped is the lambda of its own arity
     returning [true] (what its conjunction of dropped conjuncts simplifies
     to), never one built from [sorts] *)
  let hole_template_map_of ?(keep = Fn.id) hole_qualifiers_map sorts ~f =
    (* A hole with no qualifiers still has to be a lambda of the hole's own
       arity, and that is not always the atom's arity: a template may bind
       variables of its own -- a predicate quantified over an array index binds
       one per index -- and then every hole is applied to the atom's arguments
       *and* to those. Taking the arity from [sorts] there builds [\\ args. true]
       and applies it to more arguments than it binds, which surfaces far away
       as a boolean literal in head position ("unknown pred. symbol: (True)")
       during constraint generation.

       Every hole of one template is applied to the same parameters, so a hole
       that has no qualifiers can take its arity from a sibling that has some;
       [sorts] is the fallback for a template whose holes are all empty, which
       is the case this was written for. *)
    let senv_of_sibling =
      (* REACHABLE ON THE DEFAULT PATH, and [None] there. Only when the sibling
         is actually *longer* than the atom's arity, which no template produces
         unless it binds variables of its own, so a hole with no qualifiers
         still gets the lambda it got before and this costs no behaviour
         anywhere else. *)
      List.find_map hole_qualifiers_map ~f:(fun (_, quals) ->
          match quals with
          | (_, (_, qsenv, _)) :: _
            when List.length qsenv > List.length sorts ->
              Some (Logic.of_old_sort_env_list qsenv)
          | _ -> None)
    in
    Map.Poly.of_alist_exn
    @@ List.map hole_qualifiers_map ~f:(fun (hole, quals) ->
        ( hole,
          if List.is_empty quals then
            let senv =
              Option.value senv_of_sibling
                ~default:(Logic.sort_env_list_of_sorts sorts)
            in
            Logic.Term.mk_lambda senv @@ Logic.BoolTerm.mk_bool true
          else
            let senv =
              let _, (_, qsenv, _) = List.hd_exn quals in
              Logic.of_old_sort_env_list qsenv
            in
            f senv @@ Templ.gen_from_qualifiers (senv, keep quals) ))

  (* the certificate templates of the current templates, per predicate *)
  let ref_cert_templates :
      (Ident.tvar, Templ.kind_cert_templ list list) Map.Poly.t ref =
    ref Map.Poly.empty
  (* several template sets coexist (the ucore variants); every generated
     certificate template is kept and the one whose parameters the model
     binds is used.  An entry is a union: the certificates of one generated
     template, one per member of a disjunctive template, one otherwise *)

  let candidate_of_model (temp_param_senv : Logic.sort_env_map)
      (templates : Logic.cand_map) (qualifiers_map : qualifiers_map)
      (model : Logic.model) : Logic.cand_map * (Ident.tvar * KindCert.t) list =
    (* The binding of each template parameter is looked up in a table built
       once from the model rather than by a scan of the model per parameter,
       which was quadratic: with one parameter per qualifier per hole and a
       model of the same size, a large vocabulary made this lookup the cost of
       the whole call.  The table is keyed by name AND sort ([Logic.model_table]),
       so an entry a pooled solver context left at another sort reads as absent,
       which the fill-in below already handles. *)
    let model_of_tvar = Logic.model_table model in
    let temp_param_sub =
      Map.Poly.mapi temp_param_senv ~f:(fun ~key ~data ->
          snd (* ToDo: support parameteric candidate solution and CEGIS(T) *)
          @@ Logic.ExtTerm.remove_dontcare_elem
               ( (key, data),
                 Option.join (Logic.model_table_find model_of_tvar (key, data))
               ))
    in
    (* a qualifier whose parameter the model sets to 0 contributes only [true]
       to its hole's instantiated template, so it is left out before the
       template is built rather than simplified away after; the template is
       the same formula *)
    let drop_zero_keys =
      Templ.drop_zero_key_quals ~value_of:(Map.Poly.find temp_param_sub)
    in
    Map.Poly.mapi templates ~f:(fun ~key:tvar ~data:(sort, term) ->
        let hole_qualifiers_map = Map.Poly.find_exn qualifiers_map tvar in
        let hole_template_map =
          hole_template_map_of ~keep:drop_zero_keys hole_qualifiers_map
            (Logic.Sort.args_of sort)
            ~f:(fun senv ->
              Logic.ExtTerm.subst temp_param_sub
              >> Logic.ExtTerm.simplify_formula Map.Poly.empty
                   (Map.Poly.of_alist_exn senv))
        in
        if false then (
          Debug.print
          @@ lazy
               ("size before: " ^ string_of_int @@ Logic.ExtTerm.ast_size term);
          Debug.print @@ lazy (Logic.ExtTerm.str_of term));
        let term' = Logic.ExtTerm.subst temp_param_sub term in
        if false then (
          Debug.print
          @@ lazy ("size mid: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
          Debug.print @@ lazy (Logic.ExtTerm.str_of term'));
        let term' = Logic.ExtTerm.subst hole_template_map term' in
        let term' =
          if config.candidate_select_constant_cases then
            Common.PhaseTime.with_phase "select-cases" (fun () ->
                Logic.select_constant_cases term')
          else term'
        in
        if false then (
          Debug.print
          @@ lazy
               ("size after: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
          Debug.print @@ lazy (Logic.ExtTerm.str_of term'));
        assert (Set.is_empty @@ Logic.ExtTerm.fvs_of term');
        (sort, term'))
    |> fun cand ->
    (* the kind certificates, instantiated with the same parameter values and
       hole qualifiers as the predicates; an instantiation failure only loses
       the certificate *)
    let certs =
      List.filter_map (Map.Poly.to_alist templates) ~f:(fun (tvar, (sort, _)) ->
          let bound = Map.key_set temp_param_sub in
          let cert_params ct =
            ct.Templ.cert_params_shared @ ct.Templ.cert_params_x
            @ ct.Templ.cert_params_y
          in
          let xy ct = Set.Poly.of_list (List.map ~f:fst (cert_params ct)) in
          let tvs_of_pieces =
            List.concat_map ~f:(fun (disc, rs) ->
                Formula.tvs_of disc :: List.map rs ~f:Term.tvs_of)
          in
          let params_of ct =
            Set.diff
              (Set.Poly.union_list
                 (List.concat_map ct.Templ.cert_levels ~f:(fun (px, py) ->
                      tvs_of_pieces px @ tvs_of_pieces py)))
              (xy ct)
          in
          (* the certificate template must belong to the template set the
             model is for: its parameters are bound by the model and its
             qualifier holes are the current ones.  The parameters alone do
             not identify it — the NWF/Parity generators draw their ranking
             parameters from tables shared across regenerations, so a stale
             certificate template passes the parameter test with holes the
             current qualifier map does not have *)
          let hole_names =
            Set.Poly.of_list
              (List.map
                 (Map.Poly.find_exn qualifiers_map tvar)
                 ~f:(fst >> Ident.name_of_tvar))
          in
          let holes_of ct =
            Set.Poly.union_list
              (List.concat_map ct.Templ.cert_levels ~f:(fun (px, py) ->
                   List.map (px @ py) ~f:(fun (d, _) ->
                       Set.Poly.map (Formula.pvs_of d) ~f:Ident.name_of_pvar)))
          in
          match
            Option.bind (Map.Poly.find !ref_cert_templates tvar) ~f:(fun cts ->
                List.find cts ~f:(fun union ->
                    (not (List.is_empty union))
                    && List.for_all union ~f:(fun ct ->
                           (not (List.is_empty ct.Templ.cert_levels))
                           && Set.is_subset (params_of ct) ~of_:bound
                           && Set.is_subset (holes_of ct) ~of_:hole_names)))
          with
          | None -> None
          | Some union -> (
              try
                let hole_qualifiers_map =
                  Map.Poly.find_exn qualifiers_map tvar
                in
                let hole_template_map =
                  hole_template_map_of ~keep:drop_zero_keys hole_qualifiers_map
                    (Logic.Sort.args_of sort) ~f:(fun senv ->
                      Logic.ExtTerm.subst temp_param_sub
                      >> Logic.ExtTerm.simplify_formula Map.Poly.empty
                           (Map.Poly.of_alist_exn senv))
                in
                let inst_member ct =
                  let uni =
                    Map.Poly.of_alist_exn
                      (Logic.of_old_sort_env_list (cert_params ct))
                  in
                  let inst t =
                    t
                    |> Logic.ExtTerm.subst temp_param_sub
                    |> Logic.ExtTerm.subst hole_template_map
                  in
                  let inst_f phi =
                    Evaluator.simplify
                    @@ Logic.ExtTerm.to_old_fml Map.Poly.empty uni
                    @@ inst (Logic.ExtTerm.of_old_formula phi)
                  in
                  let inst_t t =
                    Evaluator.simplify_term
                    @@ Logic.ExtTerm.to_old_trm Map.Poly.empty uni
                    @@ inst (Logic.ExtTerm.of_old_term t)
                  in
                  let inst_pieces =
                    List.map ~f:(fun (disc, rs) ->
                        (inst_f disc, List.map rs ~f:inst_t))
                  in
                  {
                    KindCert.params_shared = ct.Templ.cert_params_shared;
                    params_x = ct.Templ.cert_params_x;
                    params_y = ct.Templ.cert_params_y;
                    levels =
                      List.map ct.Templ.cert_levels ~f:(fun (px, py) ->
                          (inst_pieces px, inst_pieces py));
                    accepting = ct.Templ.cert_accepting;
                  }
                in
                (* one ranking per member: a list of one for every template
                   but the disjunctive DWF one, whose solution is the union
                   of its members' relations *)
                Some (tvar, List.map union ~f:inst_member)
              with e when not (Common.Timer.is_async e) ->
                Debug.print
                @@ lazy
                     (sprintf
                        "[kind certificate] instantiation of %s failed: %s"
                        (Ident.name_of_tvar tvar) (Exn.to_string e));
                None))
    in
    (cand, certs)

  let old_eval_qual polarity unknowns (_param_senv, cond, _sorts, args)
      (key, (_, params, phi)) =
    let fvs = Set.Poly.union_list @@ List.map ~f:LogicOld.Term.tvs_of args in
    let fenv = Map.Poly.empty in
    (*TODO: generate fenv*)
    if Set.are_disjoint fvs unknowns then (
      let phi =
        let sub =
          try
            Map.Poly.of_alist_exn @@ List.zip_exn (List.map ~f:fst params) args
          with exn_ when not (Common.Timer.is_async exn_) ->
            failwith
            @@ sprintf "old_eval_qual: %s -> %s"
                 (str_of_sort_env_list Term.str_of_sort params)
                 (List.to_string ~f:Term.str_of args)
        in
        Formula.subst sub phi
      in
      match Evaluator.check ~cond (Z3Smt.Z3interface.is_valid ~id fenv) phi with
      | Some true -> Logic.ExtTerm.(geq_of (mk_var key) (zero ()))
      | Some false -> Logic.ExtTerm.(leq_of (mk_var key) (zero ()))
      | None ->
          if false then
            Debug.print
            @@ lazy
                 (Formula.str_of phi
                ^ " couldn't be evaluated.  This may cause a violation of the \
                   progress property.");
          if not polarity then Logic.ExtTerm.mk_bool true
          else Logic.ExtTerm.(eq_of SInt (mk_var key) (zero ())))
    else (*never use*) Logic.ExtTerm.(eq_of SInt (mk_var key) (zero ()))

  let print_log = false

  (* With COAR_CGEN_PROFILE set, every [cgen] call prints one line to stderr:
     how many example clauses it converted, how many clauses the celled
     expansion made of them, and the wall time of each step of the conversion.
     A measurement instrument; without the variable nothing is timed. *)
  module CgenProfile = struct
    (* evaluated now: a [lazy] forced by two domains at once raises [Lazy.Undefined] *)
    let on = Lazy.from_val (match Sys.getenv "COAR_CGEN_PROFILE" with
      | None | Some "" -> false | Some _ -> true)
    let names = [| "expand"; "parts"; "witness"; "assemble"; "convert"; "close";
                   "seqinst"; "string"; "row"; "holemap"; "tsubst"; "hsubst";
                   "shared"; "derive"; "fngoal"; "fntempl"; "fnconv"; "fnpart";
                   "bounds" |]
    let times = Array.create ~len:(Array.length names) 0.
    let clauses = ref 0
    let celled = ref 0
    let memo_hits = ref 0
    let memo_misses = ref 0
    (* the parameter constraints a call asserts when its templates were
       (re)initialised, which no example drives: [fngoal] is the whole fn-goal
       part (inclusive of [fntempl], the fn templates with their holes
       filled, [fnconv], each fn atom turned into its result equation, and
       [fnpart], each part substituted, simplified and closed); [bounds] the
       template-parameter bounds.  Counted alongside: fn-goal clauses and
       their body atoms, parts and their total size, the fn templates' total
       size, bounds constraints kept and their total size. *)
    let fn_clauses = ref 0
    let fn_atoms = ref 0
    let fn_parts = ref 0
    let fn_part_size = ref 0
    let fn_templ_n = ref 0
    let fn_templ_size = ref 0
    let bounds_n = ref 0
    let bounds_size = ref 0
    let reset () =
      Array.fill times ~pos:0 ~len:(Array.length times) 0.;
      PCSatCommon.SharedParams.profile_reset ();
      clauses := 0; celled := 0; memo_hits := 0; memo_misses := 0;
      fn_clauses := 0; fn_atoms := 0; fn_parts := 0; fn_part_size := 0;
      fn_templ_n := 0; fn_templ_size := 0; bounds_n := 0; bounds_size := 0
    let time i f =
      if not (Lazy.force on) then f ()
      else
        let t0 = Common.Clock.now_float () in
        Exn.protect ~f
          ~finally:(fun () ->
            times.(i) <- times.(i)
              +. Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) t0))
    let report ~incremental total =
      if Lazy.force on then
        Stdlib.prerr_endline
        @@ sprintf "[cgen-profile] incremental %b sample %d celled %d memo %d/%d total %.3f %s | fn-clauses %d fn-atoms %d fn-templates %d fn-template-size %d fn-parts %d fn-part-size %d bounds %d bounds-size %d"
             incremental !clauses !celled !memo_hits (!memo_hits + !memo_misses) total
             (String.concat ~sep:" "
        @@ (fun l -> l @ [ "|"; PCSatCommon.SharedParams.profile_report () ])
        @@ Array.to_list
        @@ Array.mapi names ~f:(fun i n -> sprintf "%s %.3f" n times.(i)))
             !fn_clauses !fn_atoms !fn_templ_n !fn_templ_size !fn_parts
             !fn_part_size !bounds_n !bounds_size

    (* The fn-goal census, under the same variable: per generation (one
       fn-goal clause processed), one [fn-templ-census] line per substituted
       result variable (its template's size and [ite] count) and one
       [fn-part-census] line per part, giving the part before substitution,
       after substitution and after [Evaluator.simplify]: tree size, [ite]
       occurrences, atoms, atoms containing an [ite], [Case] occurrences, the
       number of conditional-free atoms that lifting every [ite] and [Case]
       out of the atoms gives ([lift-bound], before any pruning), and how many
       occurrences of a result variable the part had; with
       COAR_STEP_EXACT_CENSUS set too, the sharing census of the largest part
       after substitution and after simplification.  Tree size after
       substitution is the size before plus, per result-variable occurrence,
       its template's size less one, so a part larger than that after
       simplification grew in the simplifier.  Read-only: it walks values the
       generation already built. *)
    let fn_gen = ref 0

    type census = {
      mutable ites : int;
      mutable atoms : int;
      mutable atoms_ite : int;
      mutable res_occ : int;
      mutable cases : int;
      mutable lift_bound : int;
    }

    let census ?(is_res = fun _ -> false) phi =
      let c =
        { ites = 0; atoms = 0; atoms_ite = 0; res_occ = 0; cases = 0;
          lift_bound = 0 }
      in
      (* [copies t]: how many conditional-free terms lifting every [ite] and
         [Case] out of [t] gives, before any pruning -- a branch's copies
         add, an application's arguments' copies multiply; saturated *)
      let add a b = if a > Int.max_value - b then Int.max_value else a + b in
      let mul a b = if b <> 0 && a > Int.max_value / b then Int.max_value else a * b in
      let rec copies = function
        | Term.FunApp (T_bool.IfThenElse, [ _; a; b ], _) ->
            add (copies a) (copies b)
        | Term.FunApp (T_int.Case _, _ :: bs, _) ->
            List.fold bs ~init:0 ~f:(fun acc b -> add acc (copies b))
        | Term.FunApp (T_bool.Formula _, _, _) -> 1
        | Term.FunApp (_, args, _) ->
            List.fold args ~init:1 ~f:(fun acc a -> mul acc (copies a))
        | Term.Var _ | Term.LetTerm _ -> 1
      in
      let rec term t =
        match t with
        | Term.Var (x, _, _) -> if is_res x then c.res_occ <- c.res_occ + 1
        | Term.FunApp (sym, args, _) ->
            (match sym with
            | T_bool.IfThenElse -> c.ites <- c.ites + 1
            | T_int.Case _ -> c.cases <- c.cases + 1
            | T_bool.Formula phi -> fml phi
            | _ -> ());
            List.iter args ~f:term
        | Term.LetTerm (_, _, d, b, _) ->
            term d;
            term b
      and fml phi =
        match phi with
        | Formula.Atom (Atom.App (_, args, _), _) ->
            let before = c.ites in
            c.atoms <- c.atoms + 1;
            List.iter args ~f:term;
            if c.ites > before then c.atoms_ite <- c.atoms_ite + 1;
            c.lift_bound <-
              add c.lift_bound
                (List.fold args ~init:1 ~f:(fun acc a -> mul acc (copies a)))
        | Formula.Atom (_, _) ->
            c.atoms <- c.atoms + 1;
            c.lift_bound <- add c.lift_bound 1
        | Formula.UnaryOp (_, g, _) | Formula.Bind (_, _, g, _) -> fml g
        | Formula.BinaryOp (_, g, h, _) ->
            fml g;
            fml h
        | Formula.LetFormula (_, _, d, g, _) ->
            term d;
            fml g
        | Formula.LetRec (_, g, _) -> fml g
      in
      fml phi;
      c

    let str_of_census size c =
      sprintf "size %d ite %d atoms %d atoms-ite %d case %d lift-bound %d"
        size c.ites c.atoms c.atoms_ite c.cases c.lift_bound
  end

  (* A census of one constraint's sharing, printed when the environment
     variable COAR_STEP_EXACT_CENSUS is set and otherwise never computed.  It
     interns every subterm and subformula bottom-up by its constructor and the
     ids of its children, so two equal subtrees get one id, and reports: the
     tree size, the number of distinct nodes (the size of the formula with each
     repeated subtree named once), and, for atoms and for [ite] terms, how many
     occurrences there are against how many distinct ones and the tree size
     those occurrences take.  A diagnostic instrument: it changes nothing. *)
  module SharingCensus = struct
    let on =
      Lazy.from_val
        (match Sys.getenv "COAR_STEP_EXACT_CENSUS" with
        | None | Some "" -> false
        | Some _ -> true)

    type entry = {
      mutable occ : int;
      size : int;
      kind : int;
      sample : string Lazy.t;
    }

    (* the same census over a higher-order term, before conversion: every
       node interned by its constructor and its children's ids *)
    let run_logic ~label (t : Logic.term) =
      let ids : (string, int) Hashtbl.t = Hashtbl.create (module String) in
      let occ : (int, int ref * int * string Lazy.t) Hashtbl.t =
        Hashtbl.create (module Int)
      in
      let node sample key size =
        let i =
          match Hashtbl.find ids key with
          | Some i -> i
          | None ->
              let i = Hashtbl.length ids in
              Hashtbl.set ids ~key ~data:i;
              Hashtbl.set occ ~key:i ~data:(ref 0, size, sample);
              i
        in
        let r, _, _ = Hashtbl.find_exn occ i in
        incr r;
        (i, size)
      in
      let rec go t =
        match t with
        | Logic.Var (x, _) -> node (lazy "") ("v" ^ Ident.name_of_tvar x) 1
        | Logic.Con (_, _) -> node (lazy "") ("c" ^ Logic.ExtTerm.str_of t) 1
        | Logic.App (a, b, _) ->
            let (ia, sa) = go a and (ib, sb) = go b in
            node (lazy (Logic.ExtTerm.str_of t)) (sprintf "a%d,%d" ia ib) (1 + sa + sb)
        | Logic.Bin (_, x, _, b, _) ->
            let ib, sb = go b in
            node (lazy (Logic.ExtTerm.str_of t))
              (sprintf "b%s.%d" (Ident.name_of_tvar x) ib) (1 + sb)
        | Logic.Let (x, _, d, b, _) ->
            let (id, sd) = go d and (ib, sb) = go b in
            node (lazy "") (sprintf "l%s,%d,%d" (Ident.name_of_tvar x) id ib) (1 + sd + sb)
        | Logic.TyApp (a, _, _) | Logic.TyLam (_, a, _) ->
            let ia, sa = go a in
            node (lazy "") (sprintf "t%d" ia) (1 + sa)
      in
      let _, size = go t in
      Stdlib.prerr_endline
      @@ sprintf "[step-exact-census] logic %s: tree %d dag %d" label size
           (Hashtbl.length ids);
      Hashtbl.data occ
      |> List.filter ~f:(fun (r, s, _) -> !r > 1 && s > 1)
      |> List.sort ~compare:(fun (r1, s1, _) (r2, s2, _) ->
             Int.compare ((!r2 - 1) * s2) ((!r1 - 1) * s1))
      |> (fun l -> List.take l 8)
      |> List.iter ~f:(fun (r, s, sample) ->
             let str = Lazy.force sample in
             Stdlib.prerr_endline
             @@ sprintf "[step-exact-census]   logic occ %d size %d: %s" !r s
                  (if String.length str > 400 then String.prefix str 400 ^ "..." else str))

    let run ~label (phi : Formula.t) =
      let ids : (string, int) Hashtbl.t = Hashtbl.create (module String) in
      let info : (int, entry) Hashtbl.t = Hashtbl.create (module Int) in
      let node ?(sample = lazy "") kind key size =
        let i =
          match Hashtbl.find ids key with
          | Some i -> i
          | None ->
              let i = Hashtbl.length ids in
              Hashtbl.set ids ~key ~data:i;
              Hashtbl.set info ~key:i ~data:{ occ = 0; size; kind; sample };
              i
        in
        let e = Hashtbl.find_exn info i in
        e.occ <- e.occ + 1;
        (i, size)
      in
      let ids_str l = String.concat ~sep:"," (List.map l ~f:(fst >> string_of_int)) in
      let sum l = List.fold l ~init:0 ~f:(fun acc (_, s) -> acc + s) in
      let rec term t =
        match t with
        | Term.Var (x, _, _) -> node 0 ("v" ^ Ident.name_of_tvar x) 1
        | Term.FunApp (sym, args, _) ->
            let cs = List.map args ~f:term in
            let kind = match sym with T_bool.IfThenElse -> 2 | _ -> 0 in
            node ~sample:(lazy (Term.str_of t)) kind
              (sprintf "f%s(%s)" (Term.str_of_funsym sym) (ids_str cs))
              (1 + sum cs)
        | Term.LetTerm (x, _, d, b, _) ->
            let cs = [ term d; term b ] in
            node 0 (sprintf "l%s(%s)" (Ident.name_of_tvar x) (ids_str cs)) (1 + sum cs)
      in
      let rec fml f =
        match f with
        | Formula.Atom (Atom.App (p, args, _), _) ->
            let cs = List.map args ~f:term in
            node ~sample:(lazy (Formula.str_of f)) 1
              (sprintf "a%s(%s)" (Predicate.str_of p) (ids_str cs)) (1 + sum cs)
        | Formula.Atom (a, _) -> node 1 ("a" ^ Atom.str_of a) 1
        | Formula.UnaryOp (op, g, _) ->
            let c = fml g in
            node 3 (sprintf "u%s(%d)" (Formula.str_of_unop op) (fst c)) (1 + snd c)
        | Formula.BinaryOp (op, g, h, _) ->
            let cs = [ fml g; fml h ] in
            node ~sample:(lazy (Formula.str_of f)) 3
              (sprintf "b%s(%s)" (Formula.str_of_binop op) (ids_str cs)) (1 + sum cs)
        | Formula.Bind (b, senv, g, _) ->
            let c = fml g in
            node 3
              (sprintf "q%s[%s](%d)" (Formula.str_of_binder b)
                 (String.concat ~sep:"," (List.map senv ~f:(fst >> Ident.name_of_tvar)))
                 (fst c))
              (1 + snd c)
        | Formula.LetFormula (x, _, d, g, _) ->
            let cs = [ term d; fml g ] in
            node 3 (sprintf "L%s(%s)" (Ident.name_of_tvar x) (ids_str cs)) (1 + sum cs)
        | Formula.LetRec _ -> node 3 (Formula.str_of f) 1
      in
      let _, size = fml phi in
      let stat kind =
        Hashtbl.fold info ~init:(0, 0, 0, 0, 0) ~f:(fun ~key:_ ~data:e (d, o, so, sd, mx) ->
            if e.kind = kind then (d + 1, o + e.occ, so + (e.occ * e.size), sd + e.size, max mx e.occ)
            else (d, o, so, sd, mx))
      in
      let pr name (d, o, so, sd, mx) =
        sprintf "%s distinct %d occurrences %d (max %d) tree-size %d distinct-size %d"
          name d o mx so sd
      in
      Stdlib.prerr_endline
      @@ sprintf "[step-exact-census] %s: tree %d dag %d | %s | %s" label size
           (Hashtbl.length ids) (pr "atoms" (stat 1)) (pr "ite" (stat 2))
      ;
      (* the subtrees whose repetition costs most, (occurrences - 1) * size *)
      Hashtbl.data info
      |> List.filter ~f:(fun e -> e.occ > 1 && e.size > 1)
      |> List.sort ~compare:(fun a b ->
             Int.compare ((b.occ - 1) * b.size) ((a.occ - 1) * a.size))
      |> (fun l -> List.take l 12)
      |> List.iter ~f:(fun e ->
             let str = Lazy.force e.sample in
             Stdlib.prerr_endline
             @@ sprintf "[step-exact-census]   kind %d occ %d size %d: %s" e.kind e.occ
                  e.size
                  (if String.length str > 300 then String.prefix str 300 ^ "..." else str))
  end


  (* Which row of the truth table an atom occupies -- the half of a qualifier
     evaluation that does not depend on the qualifier.  It used to be redone
     for every qualifier of every hole: 6.2 million normalizations,
     instantiations and lookups over 2,265 distinct atoms on twelve files in
     30 s each, 77 per constraint, of which four found an atom the table did
     not already hold.  Lazy because the two callers that need no row -- an
     atom with no qualifier, and the symbolic-hole branch below -- must not
     pay for it. *)
  let atom_row tt fenv qdeps unknowns atom =
    lazy
      (if Set.are_disjoint (ExAtom.tvs_of atom) unknowns then (
         if print_log then
           Debug.print
           @@ lazy (sprintf "[eval_qual] original: %s" (ExAtom.str_of atom));
         let atom = ExAtom.normalize_params atom in
         if print_log then
           Debug.print
           @@ lazy (sprintf "[eval_qual] normalized: %s" (ExAtom.str_of atom));
         let atom = ExAtom.instantiate atom in
         if print_log then
           Debug.print
           @@ lazy (sprintf "[eval_qual] instantiated: %s" (ExAtom.str_of atom));
         Some
           (CgenProfile.time 8 @@ fun () -> TruthTable.index_of_atom
              ~print:(if print_log then Debug.print ~id else fun _ -> ())
              ~id tt fenv qdeps atom))
       else None)

  (* Which truth table a predicate's rows live in.

     A truth table is a cache of "what is this qualifier's value at this
     example atom", so its rows and its columns have to agree about what an
     atom is.  When the candidate for an array-taking predicate may be
     [\ params. forall j. phi(j, a[j], params)], the qualifiers are over the
     parameters *extended* by the (index, value) columns, and they have no
     value at an atom that carries none -- an atom of the predicate's own
     arity.  So the extended rows need a table of their own, and the concrete
     one has to stay, because the labeler refutes from concrete atoms and the
     candidate shapes that quantify nothing are still in the search space.

     The two are distinguished by an internal key containing the source
     predicate and a view tag.  A spelling convention is not injective because
     source predicates may themselves use generated-looking names.  Tables
     are created on demand per key. Nothing outside this module requests the
     celled view, so the labeler and resolver keep seeing the ordinary table. *)
  (* The arity is the DECLARED one, read off the problem: a celled example
     atom carries its cell columns among its own sorts, so its sort list is as
     long as the template's binders and would say "no cells". *)
  let template_has_cells template_map pvar =
    let tvar = Ident.pvar_to_tvar pvar in
    match
      ( Map.Poly.find template_map tvar,
        Map.Poly.find (PCSP.Problem.senv_of APCSP.problem) tvar )
    with
    | Some term, Some sort ->
        CellArray.has_cell_columns ~arity:(Logic.Sort.arity_of sort) term
    | _ -> false

  (* [celled]: whether the predicate's template took cell columns
     ([CellArray.table_key]). *)
  let table_of ~celled vs pvar =
    TruthTable.get_table_by_key vs.VersionSpace.truth_table
      (CellArray.table_key ~celled_examples:config.celled_examples ~celled pvar)

  let eval_qual (tt : TruthTable.table) row polarity (key, (qi, _params, phi)) =
    match Lazy.force row with
    | None -> (*never use*) Logic.ExtTerm.(eq_of SInt (mk_var key) (zero ()))
    | Some ai -> (
        if print_log then
          Debug.print @@ lazy (sprintf "[eval_qual] on %s" (Formula.str_of phi));
        match tt.cells.{qi, ai} with
        | 1 ->
            if print_log then Debug.print @@ lazy "[eval_qual] pos";
            Logic.ExtTerm.(geq_of (mk_var key) (zero ()))
        | -1 ->
            if print_log then Debug.print @@ lazy "[eval_qual] neg";
            Logic.ExtTerm.(leq_of (mk_var key) (zero ()))
        | _ ->
            if print_log then
              Debug.print
              @@ lazy
                   "[eval_qual] couldn't be evaluated.  This may cause a \
                    violation of the progress property.";
            if not polarity then Logic.ExtTerm.mk_bool true
            else Logic.ExtTerm.(eq_of SInt (mk_var key) (zero ())))

  let hole_map_of hole_qualifiers_map sorts ~f =
    (* Same arity rule as [hole_template_map_of]: a hole with no qualifiers is
       still a lambda of the *hole's* arity, which exceeds the atom's whenever
       the template binds variables of its own, so it is taken from a sibling
       hole when there is one. *)
    let senv_of_sibling =
      (* REACHABLE ON THE DEFAULT PATH, and [None] there -- see
         [hole_template_map_of]: longer than the atom's arity only *)
      List.find_map hole_qualifiers_map ~f:(fun (_, quals) ->
          match quals with
          | (_, (_, qsenv, _)) :: _
            when List.length qsenv > List.length sorts ->
              Some (Logic.of_old_sort_env_list qsenv)
          | _ -> None)
    in
    List.map hole_qualifiers_map ~f:(fun (hole, quals) ->
        ( hole,
          if List.is_empty quals then
            let senv =
              Option.value senv_of_sibling
                ~default:
                  (Logic.of_old_sort_env_list @@ sort_env_list_of_sorts sorts)
            in
            Logic.Term.mk_lambda senv @@ Logic.BoolTerm.mk_bool true
          else
            let senv =
              let _, (_, qsenv, _) = List.hd_exn quals in
              Logic.of_old_sort_env_list qsenv
            in
            Logic.Term.mk_lambda senv @@ Logic.BoolTerm.and_of
            @@ List.map ~f quals ))

  let cgen_from_fcon template_map qualifiers_map unknowns polarity
      (param_senv, phi) =
    Debug.print
    @@ lazy ("[cgen_from_fcon] generating hole map for: " ^ Formula.str_of phi);
    let hole_map =
      let hole_maps =
        List.concat_map ~f:(fun fvar_app ->
            let tvar, sargs, _, args, _ = Term.let_fvar_app fvar_app in
            (* NOT every application of a function variable is a template
               hole.  A function the INPUT defines -- an SMT-LIB
               [define-funs-rec], say -- is applied the same way and is an
               ordinary term with a definition of its own, so it has no
               qualifiers and no entry here, and asking for one raised
               [Not_found_s] out of the synthesizer: a backtrace where the user
               wanted an answer.

               Skipping it is not right either -- the template downstream still
               expects a hole for it, and leaves [hole0 is not bound] one step
               later -- so this is an input shape the synthesizer does not
               cover, and it says so in the one way the caller can turn into a
               verdict. *)
            match Map.Poly.find qualifiers_map tvar with
            | None ->
                raise
                  (PCSP.Problem.NoTemplate
                     (sprintf
                        "%s is applied as a function variable but is not one of \
                         the unknowns to synthesise"
                        (Ident.name_of_tvar tvar)))
            | Some hole_qualifiers_map ->
                hole_map_of hole_qualifiers_map sargs
                  ~f:
                    (old_eval_qual polarity unknowns
                       (param_senv, Formula.mk_true (), sargs, args)))
        @@ Set.to_list @@ Formula.fvar_apps_of phi
      in
      (* A NULLARY unknown never appears as an application here, so scanning
         the applications alone leaves its holes unbound and the run dies with
         "hole is not bound" after synthesis has already succeeded.  The
         higher-order representation the clause travels through has no
         application to zero arguments, so a nullary unknown written as one by
         a reader comes back from the round trip as an ordinary term variable:
         it is among the formula's variables and among the templates, and that
         is what identifies it.  Its hole is built exactly as an application's
         is, with no argument sorts and no arguments.

         [Formula.tvs_of] also returns the NAME of every applied function
         variable, so an applied unknown must be excluded here: counted a
         second time as a nullary one, its holes were bound twice and every
         function-synthesis query whose template had a hole died below with
         "multiple occurrences" on a single application. *)
      let applied_fvars =
        Set.Poly.map (Formula.fvar_apps_of phi) ~f:(fun app ->
            let tvar, _, _, _, _ = Term.let_fvar_app app in
            tvar)
      in
      let nullary_hole_maps =
        List.concat_map ~f:(fun tvar ->
            match Map.Poly.find qualifiers_map tvar with
            | None -> []
            | Some hole_qualifiers_map ->
                hole_map_of hole_qualifiers_map []
                  ~f:
                    (old_eval_qual polarity unknowns
                       (param_senv, Formula.mk_true (), [], [])))
        @@ Set.to_list
        @@ Set.filter (Formula.tvs_of phi) ~f:(fun tvar ->
            Map.Poly.mem template_map tvar && not (Set.mem applied_fvars tvar))
      in
      let hole_maps = hole_maps @ nullary_hole_maps in
      (* One function variable applied to two different argument lists in one
         example would need one copy of its holes per application, which this
         builder does not make: both copies share the hole names.  That is an
         input shape the synthesizer does not cover, so it is refused the way
         the case above is, as a verdict and not as a backtrace. *)
      match Map.Poly.of_alist hole_maps with
      | `Ok m -> m
      | `Duplicate_key hole ->
          raise
            (PCSP.Problem.NoTemplate
               (sprintf
                  "hole %s is bound twice: a function variable applied at \
                   several argument lists in one example is not supported"
                  (Ident.name_of_tvar hole)))
    in
    let term = Logic.ExtTerm.of_old_formula phi in
    if false then
      Debug.print
      @@ lazy ("size before: " ^ string_of_int @@ Logic.ExtTerm.ast_size term);
    let term' = Logic.ExtTerm.subst template_map term in
    if false then
      Debug.print
      @@ lazy ("size mid: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
    let term' = Logic.ExtTerm.subst hole_map term' in
    if false then
      Debug.print
      @@ lazy ("size after: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
    term'

  (* The cell index variables an exact step expansion ([cells.step_exact])
     made universal.  Constraint generation reads it twice: an atom holding one
     of them has its holes evaluated symbolically, since its truth-table row
     would put the index at a default; and no instantiation strategy grounds
     one, since the head demand is the universal and one instance of it is
     the weakening that let a candidate satisfy an example the validator then
     returned again.  Per module instance, like the rest of this module's
     state: one instance is driven by one synthesis loop.  Names are fresh, so
     a variable in it is never another's parameter. *)
  let exact_step_indices : Ident.tvar Hash_set.t = Hash_set.Poly.create ()

  let holds_exact_step_index atom =
    Map.Poly.existsi (ExAtom.params_of atom) ~f:(fun ~key ~data:_ ->
        Hash_set.mem exact_step_indices key)

  (* a parametric atom whose side condition has no satisfying parameter
     values denotes the empty set of examples; the literal it stands for is
     vacuously true, so the example clause imposes nothing (the truth table
     used to score every qualifier "true" there) *)
  let vacuous_cache : (string, bool) Hashtbl.t = Hashtbl.create (module String)

  let vacuous_atom vs atom =
    match ExAtom.to_old_atom_with_phi atom with
    | phi, _ when Formula.is_true phi -> false
    | phi, _ ->
        (* one Z3 call per distinct condition, not per constraint generation *)
        Hashtbl.find_or_add vacuous_cache (Formula.str_of phi)
          ~default:(fun () ->
            match
              try
                Ok
                  (Z3Smt.Z3interface.check_sat ~id vs.VersionSpace.fenv [ phi ])
              with e when not (Common.Timer.is_async e) -> Error e
            with
            | Ok `Unsat -> true
            | _ -> false)
        (* The handler lets a timeout through: catching it here swallowed the
           one-shot alarm of the caller's budget, so the whole check it was
           part of ran unbounded, and the answer "not vacuous" was cached for
           a query that was never decided. *)

  (* Extend a parametric atom's arguments with the index variables a
     quantified template binds, so that a hole's qualifier lambda can be
     applied to them.  This is the parametric-atom half of the array work:
     the cell route has none at all -- its [celled_example] refuses a
     [PPApp] -- and this is how the branch supplied one.

     It is kept uncalled because wiring it was tried twice and reverted, and
     the reason is a property of the query rather than of the plumbing: these
     variables arrive **free**, and a free variable in a synthesis query is
     existential -- the solver may pick one index -- where a quantified
     template means the disjunct holds for *every* index.  Binding them
     instead is what failed: in the hole's lambda they are never applied, and
     universally quantifying them inside the hole breaks the shared
     hole-map builder, whose parameter list means something else on the
     function-variable path.

     Note also that the names are global, so two predicates' templates
     conjoined in one query would identify their indices. *)
  (* PORTED, UNCALLED. *)
  (* DUBIOUS, and known to be: the variables it appends arrive FREE, which in
     a synthesis query is existential, where the quantified template means
     every index. Kept because it is the only parametric-atom story either
     branch has, not because it is right. *)
  let _extend_args_with_index_vars n args =
    args
    @ List.init n ~f:(fun i ->
          Term.mk_var (Ident.Tvar (sprintf "ivar%d" (i + 1))) T_int.SInt)

  (* The hole map substituted into an atom's instantiated template.  A hole
     has the predicate's arguments plus two columns per array cell as
     parameters (ten or more on the cell route), a body with one literal per
     qualifier, and a celled clause has dozens of atoms, each applying every
     hole.  Reducing those applications one argument at a time took three
     times as long as this, and was most of what constraint generation spent
     there before any solver call.  A hole whose qualifiers the truth table
     decided has a body over its selector variables only, and
     [Logic.Term.subst_up_to_bound_names] replaces its application by that
     body in one step; the result is [Logic.Term.subst]'s up to the names of
     bound variables (measured identical on 20,413 atom constraints of a
     celled run, whose templates bind nothing). *)
  (* the substitution of constraint generation other than the holes'; see
     [parametric.rename_on_capture.cgen] *)
  (* the first substitution a switch of [parametric.rename_on_capture] routes
     is reported once per process, as the phase-report event
     [rename-on-capture/<holes|cgen>] (a line of its own in a forked copy), so
     that a run can be counted as one the switch acted in; a diagnostic, the
     substitution is the same *)
  let rename_on_capture_noted = (Atomic.make false, Atomic.make false) (* global-ok: a once-per-process report flag, read by nothing else *)

  let note_rename_on_capture which =
    let flag =
      match which with
      | `Holes -> fst rename_on_capture_noted
      | `Cgen -> snd rename_on_capture_noted
    in
    if not (Atomic.exchange flag true) then
      Common.PhaseTime.event
        (match which with
        | `Holes -> "rename-on-capture/holes"
        | `Cgen -> "rename-on-capture/cgen")

  let cgen_subst env term =
    if config.parametric.rename_on_capture.cgen then (
      note_rename_on_capture `Cgen;
      Logic.Term.subst_rename_on_capture env term)
    else Logic.Term.subst env term

  let subst_holes (holes : (Ident.tvar, Logic.term) Map.Poly.t) term =
    if config.parametric.rename_on_capture.holes then (
      note_rename_on_capture `Holes;
      Logic.Term.subst_up_to_bound_names_linear holes term)
    else Logic.Term.subst_up_to_bound_names holes term

  (* The group names of [cells.step_exact_name_groups]
     ([PCSatCommon.HoleNaming]) for one [cgen] call, like the atom memo:
     [None] outside [cgen] and with the switch off.  [naming_clause] says
     whether the clause whose atoms are being built binds the names its atoms
     mention; an atom built outside such a clause is built without names, and
     the memo key keeps the two apart, so that a term holding a name never
     reaches a clause that does not bind it. *)
  let hole_naming : HoleNaming.table option ref = ref None
  let naming_clause = ref false

  (* Whether [pvar]'s template applies each of its holes only to its own
     lambda parameters, in their order, and has [arity] of them -- the
     precondition of [HoleNaming.hole_map]: then a hole's value at an atom is
     its body with the atom's arguments for its parameters.  A binder in the
     template body could shadow a parameter, so a body with one fails the
     test.  Per [cgen] call, since the templates change between calls. *)
  let template_shape_ok : (Ident.tvar, bool) Hashtbl.t = Hashtbl.Poly.create ()

  let holes_applied_to_params template_map hole_qualifiers_map pvar arity =
    let tvar = Ident.pvar_to_tvar pvar in
    Hashtbl.find_or_add template_shape_ok tvar ~default:(fun () ->
        match Map.Poly.find template_map tvar with
        | None -> false
        | Some template ->
            let params, body = Logic.Term.let_lam template in
            let params = List.map params ~f:fst in
            let holes = Set.Poly.of_list (List.map hole_qualifiers_map ~f:fst) in
            let rec ok t =
              match t with
              | Logic.Var (x, _) -> not (Set.mem holes x)
              | Logic.Con _ -> true
              | Logic.App _ -> (
                  let h, args = Logic.Term.let_apps t in
                  match h with
                  | Logic.Var (x, _) when Set.mem holes x -> (
                      match List.zip args params with
                      | Ok pairs ->
                          List.for_all pairs ~f:(function
                            | Logic.Var (y, _), x -> Stdlib.(x = y)
                            | _ -> false)
                      | Unequal_lengths -> false)
                  | _ -> ok h && List.for_all args ~f:ok)
              | Logic.Bin _ | Logic.Let _ | Logic.TyApp _ | Logic.TyLam _ ->
                  false
            in
            List.length params = arity && ok body)

  (* [prune_tuple_disjuncts template args]: [template] with its body
     partially evaluated at the atom's literal arguments: an atom [x = c] or
     [x <> c], for a parameter [x] at which the atom's argument is an integer
     literal, is replaced by its truth value, and conjunctions and
     disjunctions are simplified around the constants (recursively, so a
     conjunction of tables -- one per group of positions -- keeps of each
     table the one row at the atom's tuple); [None] when no such atom was
     met.  A lookup-table template ([Template.PredicateTable]) is built of
     such atoms, and the constraint of an example atom at one tuple is a
     constraint on that tuple's rows alone: built from the whole table and
     simplified afterwards it is the same formula, at a cost per atom of the
     table's size times a row's, which was 44 of 60 s on a table of 79 rows.
     Replacing such an atom by its value is a step of substituting the
     arguments for the parameters, so the result is equivalent to [template]
     applied to [args].  Any other template's body has no atom of that form
     before its holes are substituted (its atoms carry coefficient
     parameters), so it comes back [None] and is used as it is. *)
  let prune_tuple_disjuncts template (args : Term.t list) =
    let params, body = Logic.Term.let_lam template in
    match List.zip params args with
    | Unequal_lengths -> None
    | Ok pairs -> (
        let literals =
          Map.Poly.of_alist_exn
          @@ List.filter_map pairs ~f:(fun ((x, _), arg) ->
                 Option.map (PCSatCommon.FiniteDomainArgs.int_literal_of arg)
                   ~f:(fun c -> (x, c)))
        in
        if Map.Poly.is_empty literals then None
        else
          let pruned = ref false in
          let rec eval t =
            match Logic.BoolTerm.disjuncts_of t with
            | _ :: _ :: _ as ds -> Logic.BoolTerm.or_of (List.map ds ~f:eval)
            | _ -> (
                match Logic.BoolTerm.conjuncts_of t with
                | _ :: _ :: _ as cs ->
                    Logic.BoolTerm.and_of (List.map cs ~f:eval)
                | _ -> (
                    match Logic.Term.let_apps t with
                    | ( Logic.TyApp
                          (Logic.Con (((Logic.BoolTerm.Eq | Logic.BoolTerm.Neq) as op), _), _, _),
                        [ Logic.Var (x, _); Logic.Con (Logic.IntTerm.Int n, _) ]
                      ) -> (
                        match Map.Poly.find literals x with
                        | Some v ->
                            pruned := true;
                            let eq = Z.equal v n in
                            Logic.BoolTerm.mk_bool
                              (match op with
                              | Logic.BoolTerm.Eq -> eq
                              | _ -> not eq)
                        | None -> t)
                    | _ -> t))
          in
          let body' = eval body in
          if !pruned then Some (Logic.Term.mk_lambda params body') else None)

  let cgen_from_ppapp ?(symbolic = false) vs template_map qualifiers_map
      unknowns polarity _param_senv _temp_param_senv atom =
    if vacuous_atom vs atom then Logic.BoolTerm.mk_bool true
    else
      let pvar, sorts =
        match (ExAtom.pvar_of atom, ExAtom.sorts_of atom) with
        | Some pvar, Some sorts -> (pvar, sorts)
        | _ -> failwith "cgen_from_ppapp"
      in
      let hole_qualifiers_map =
        Map.Poly.find_exn qualifiers_map (Ident.pvar_to_tvar pvar)
      in
      (* a tuple-table predicate's template, specialised to the atom's row,
         with the holes of the other rows left out *)
      let template_map, hole_qualifiers_map =
        let tvar = Ident.pvar_to_tvar pvar in
        match (Map.Poly.find !tuple_tables tvar, ExAtom.args_of atom) with
        | Some _, Some args -> (
            match
              Option.bind (Map.Poly.find template_map tvar) ~f:(fun template ->
                  prune_tuple_disjuncts template args)
            with
            | None -> (template_map, hole_qualifiers_map)
            | Some template' ->
                let fvs = Logic.ExtTerm.fvs_of template' in
                ( Map.Poly.set template_map ~key:tvar ~data:template',
                  List.filter hole_qualifiers_map ~f:(fun (hole, _) ->
                      Set.mem fvs hole) ))
        | _ -> (template_map, hole_qualifiers_map)
      in
      let tt =
        table_of ~celled:(template_has_cells template_map pvar) vs pvar
      in
      let fenv = vs.fenv in
      let qdeps = VersionSpace.qdeps_of pvar vs in
      if print_log then
        Debug.print @@ lazy "[cgen_from_ppapp] generating hole map";
      let hole_map =
        let symbolic_reading =
          (* Keeping the qualifier symbolic pays only where the *theory* is what
             leaves it undecided.  A parameter of a sort variable is such a case:
             the truth table has to pick a dummy element for it, and nothing says
             whether two dummies are equal, so a qualifier reading them is
             undecidable and gets dropped from the disjunct -- which removed the
             very qualifiers one invariant needed and made its synthesis query
             unsatisfiable at every template size.  A parameter of a fixed
             carrier (an integer, say) is not that case: its dummy is a concrete
             value, the qualifier is decided, and routing it through the solver
             only enlarges the query.  Measured: restricted to a sort variable
             this gains two answers over a corpus of quantified problems; applied
             to every parametric atom it also loses a three-line integer file
             that answers in under a minute without it. *)
          (* the sort-variable test is last on purpose: [&&] short-circuits, so
             a run with this route switched off pays nothing for it, and this
             test is made for every example atom *)
            (* an atom sharing a parameter with another atom of its clause,
               under [parametric.symbolic_shared_params]: its parameters are one variable
               across the clause, bound by the caller *)
            symbolic
            || config.parametric.symbolic_holes && ExAtom.is_ppapp atom
               && Map.Poly.exists (ExAtom.params_of atom) ~f:Sort.is_svar
            (* the exact celled head ([cells.head_exact]), recognised as a
               parametric head with an ARRAY parameter: on the cell route
               every other celled atom has its arrays grounded before its
               cells are read.  Its holes must see the cell indices, which
               the table's row would put at their defaults *)
            || config.cells.head_exact && polarity && ExAtom.is_ppapp atom
               && Map.Poly.exists (ExAtom.params_of atom) ~f:T_array.is_sarray
            (* an atom of an exact step expansion, on either side: its cell
               indices are the head's universal, and on the body side the
               frame instance reads the same variables *)
            || config.cells.step_exact && ExAtom.is_ppapp atom
               && holds_exact_step_index atom
        in
        let eval_hole =
          if symbolic_reading then
            (* route (a): keep the hole a constraint on the *selector*, as the
               decided cases do ([key >= 0] when the qualifier holds at the
               atom, [key <= 0] when it does not), but with the qualifier left
               symbolic instead of read off the truth table.  The hole's body
               says "this disjunct holds at these arguments": a qualifier with
               [key > 0] appears positively in the disjunct, one with [key < 0]
               negatively, so the general form is [key > 0 => q] and
               [key < 0 => not q], of which the decided cases are the instances
               ([q] true gives [key >= 0], [q] false gives [key <= 0]).
               [hole_map_of] binds the
               qualifier's parameters and the hole is applied to the atom's
               arguments, so [q] is evaluated there by the solver, together with
               the template parameters.  Substituting the qualifier's truth
               value for the hole instead (the first version of this branch)
               severs the link between the template and its selectors: every
               selector becomes unconstrained and the candidate degenerates to
               [true] — measured on cegis_loop_equality_sat.smt2, where the
               candidate was [P := true] in every one of 3 040 rounds. *)
            fun (key, (_qi, _params, phi)) -> SharedParams.route_a_hole key phi
          else eval_qual tt (atom_row tt fenv qdeps unknowns atom) polarity
        in
        (* the holes' group instances named once per [cgen] call, inside a
           clause that binds the names ([cells.step_exact_name_groups]) *)
        let named =
          match (!hole_naming, ExAtom.args_of atom) with
          | Some table, Some args
            when !naming_clause
                 && List.for_all args ~f:(fun t ->
                        Set.is_empty (Term.fvar_apps_of t)
                        && not
                             (Set.exists (Term.tvs_of t)
                                ~f:(Map.Poly.mem template_map)))
                 && holes_applied_to_params template_map hole_qualifiers_map
                      pvar (List.length args) ->
              CgenProfile.time 9 @@ fun () ->
              HoleNaming.hole_map table
                ~prefix:
                  (sprintf "%s/%b/%b" (Ident.name_of_pvar pvar) polarity
                     symbolic_reading)
                ~subst:cgen_subst ~name_args:symbolic_reading args
                hole_qualifiers_map ~f:eval_hole
          | _ -> None
        in
        let maps =
          match named with
          | Some hole_map -> hole_map
          | None ->
              CgenProfile.time 9 @@ fun () ->
              let args = Option.value_exn (ExAtom.args_of atom) in
              let applications =
                Set.Poly.union_list (List.map args ~f:Term.fvar_apps_of)
              in
              let applied_fvars =
                Set.Poly.map applications ~f:(fun app ->
                    let tvar, _, _, _, _ = Term.let_fvar_app app in
                    tvar)
              in
              let function_holes tvar sargs args =
                match Map.Poly.find qualifiers_map tvar with
                | None when not (Map.Poly.mem template_map tvar) ->
                    (* a function the input defines (a [define-fun-rec]),
                       applied in an example's argument: it is no unknown,
                       so [cgen_subst] puts no template, and no hole, in its
                       place; the term stays as it is and the solver reads
                       it through its definition *)
                    []
                | None ->
                    raise
                      (PCSP.Problem.NoTemplate
                         (sprintf
                            "%s occurs in a predicate argument but has no \
                             function template qualifiers"
                            (Ident.name_of_tvar tvar)))
                | Some quals ->
                    hole_map_of quals sargs
                      ~f:
                        (old_eval_qual polarity unknowns
                           ( ExAtom.params_of atom,
                             Formula.mk_true (),
                             sargs,
                             args ))
              in
              let application_maps =
                List.concat_map (Set.to_list applications) ~f:(fun app ->
                    let tvar, sargs, _, args, _ = Term.let_fvar_app app in
                    function_holes tvar sargs args)
              in
              (* As on the pure-constraint route, a nullary unknown travels as
                 a variable, not a function application. Its substituted
                 template still contains holes, which must be bound here. *)
              let nullary_maps =
                List.concat_map
                  (Set.to_list
                  @@ Set.filter
                       (Set.Poly.union_list (List.map args ~f:Term.tvs_of))
                       ~f:(fun tvar ->
                         Map.Poly.mem template_map tvar
                         && not (Set.mem applied_fvars tvar)))
                  ~f:(fun tvar -> function_holes tvar [] [])
              in
              hole_map_of hole_qualifiers_map sorts ~f:eval_hole
              @ application_maps @ nullary_maps
        in
        match Map.Poly.of_alist maps with
        | `Ok map -> map
        | `Duplicate_key hole ->
            raise
              (PCSP.Problem.NoTemplate
                 (sprintf
                    "hole %s is bound twice: a function variable applied at \
                     several argument lists in one example is not supported"
                    (Ident.name_of_tvar hole)))
      in
      let _, term = ExAtom.to_formula polarity atom in
      if false then
        Debug.print
        @@ lazy ("size before: " ^ string_of_int @@ Logic.ExtTerm.ast_size term);
      let term' = CgenProfile.time 10 (fun () -> cgen_subst template_map term) in
      if false then
        Debug.print
        @@ lazy ("size mid: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
      let term' = CgenProfile.time 11 (fun () -> subst_holes hole_map term') in
      (*if print_log then
      Debug.print
      @@ lazy
           (sprintf "[cgen_from_ppapp] generated constr: %s"
              (LogicOld.Term.str_of
              @@ Logic.ExtTerm.to_old_trm Map.Poly.empty
                   (Map.force_merge param_senv temp_param_senv)
                   term'));*)
      if false then
        Debug.print
        @@ lazy ("size after: " ^ string_of_int @@ Logic.ExtTerm.ast_size term');
      term'

  (* One cgen's per-atom constraints, keyed by everything [cgen_from_ppapp]
     reads that varies within one call: whether the atom is read
     symbolically, its polarity, the atom, and the clause's unknowns.  The
     templates, the qualifiers and the version space are fixed for the call,
     and a truth-table row once added keeps its values, so a second call with
     the same key returns the same term.  On the cell route one example
     clause becomes one clause per head variant, each carrying the same
     celled body, so the same atoms recur: 15,247 of 35,660 atom constraints
     in one celled run were repeats.  [None] outside [cgen], so that nothing
     reads a memo built for other templates.  Keyed by structural
     comparison, which is exact because atoms are built in canonical shape (a
     non-canonical atom can only miss).  A hit skips the fresh names the
     computation would have drawn, which moves later names but not the
     constraint.

     An entry also holds the atom's share of the clause constraints it
     appears in ([DisjunctionAssembly.derived]), one per way of binding the
     clause's parameters, so that the conversion and simplification of the
     body a dozen head variants share is done once.  The share is a function
     of the term, the parameters and the grounding substitution, and of the
     template parameters' sorts, which are fixed for the call. *)
  type atom_entry = {
    term : Logic.term;
    mutable shares :
      (Logic.sort_env_list
      * (Ident.tvar * Logic.term) list option
      * DisjunctionAssembly.derived)
      list;
    shared_slot : SharedParams.slot;
        (** the shares of the shared-parameter reading
            ([SharedParams.constraint_of]), kept apart from [shares]: that
            reading converts under its own environment and substitutions *)
  }

  let atom_constr_memo :
      (bool * bool * bool * ExAtom.t * Ident.tvar list, atom_entry) Map.Poly.t
      ref
      option
      ref =
    ref None

  (* the guards of [cells.step_exact_name_groups]'s names as memo entries,
     one per name, for one [cgen] call *)
  let guard_entries : (Ident.tvar, atom_entry) Hashtbl.t = Hashtbl.Poly.create ()

  (* What [grow_keeping_disjuncts] buys on this side: an atom's constraint
     under a grown template computed from its constraint under the template
     it was grown from, by adding only the new disjuncts' share.

     Contract.  [compute ~full ~delta atom] returns a term equivalent to
     [full ()].  Where the atom's template [T] is registered in
     [TemplateLineage] as grown from [T_old] by [D] and this module holds the
     atom's term [c_old] under [T_old] for the same reading (symbolic or not,
     polarity, clause unknowns), it returns [c_old \/ c_D] for a positive atom
     and [c_old /\ c_D] for a negative one, where [c_D] is the atom's term
     under [D] alone with the qualifier map of [D]'s holes: the atom's term
     mentions the template once, positively in [P(t)] and under one negation in
     [not P(t)], each hole read the same way under either template, so
     [T = T_old \/ D] gives the two forms (a guard [c => .] or [c /\ .]
     around the occurrence distributes over both).  Otherwise it is
     [full ()].  Either way the result is remembered under [T], so the next
     growth step finds it.  The terms are functions of the atom, the reading
     and the template: the holes' qualifier lists are fixed per template and a
     truth-table row keeps its values once added.  Not used while hole naming
     is on, whose names are scoped to one [cgen] call. *)
  module GrownAtoms = struct
    let store :
        ( bool * bool * ExAtom.t * Ident.tvar list,
          (Logic.term * Logic.term) list )
        Map.Poly.t
        ref =
      ref Map.Poly.empty

    let find key tmpl =
      Option.bind (Map.Poly.find !store key) ~f:(fun l ->
          List.find_map l ~f:(fun (t, c) ->
              if phys_equal t tmpl then Some c else None))

    (* the two most recent templates per key: the current one and the one a
       next growth step starts from *)
    let remember key tmpl c =
      store :=
        Map.Poly.update !store key ~f:(fun l ->
            (tmpl, c)
            :: List.take
                 (List.filter (Option.value l ~default:[]) ~f:(fun (t, _) ->
                      not (phys_equal t tmpl)))
                 1)

    (* [COAR_GROWN_ATOM_CHECK] set: every reused term is also computed in
       full and the two are asked of Z3 for equivalence, counted as
       [synthesis/grown-atom/check-<outcome>]; a diagnostic, inert without it *)
    let checking =
      Lazy.from_val
        (match Sys.getenv "COAR_GROWN_ATOM_CHECK" with
        | None | Some "" -> false
        | Some _ -> true)

    let compute ?check ~symbolic ~polarity ~unknowns ~template_map
        ~qualifiers_map atom ~full ~delta =
      match (ExAtom.pvar_of atom, !hole_naming) with
      | Some pvar, None -> (
          let tvar = Ident.pvar_to_tvar pvar in
          match Map.Poly.find template_map tvar with
          | None -> full ()
          | Some tmpl ->
              let key = (symbolic, polarity, atom, Set.to_list unknowns) in
              let c =
                match TemplateLineage.find tmpl with
                | Some e -> (
                    match find key e.TemplateLineage.old with
                    | Some c_old ->
                        Common.PhaseTime.event "synthesis/grown-atom/reused";
                        let holes = e.TemplateLineage.delta_holes in
                        let qualifiers_map =
                          Map.Poly.update qualifiers_map tvar ~f:(function
                            | None -> []
                            | Some l ->
                                List.filter l ~f:(fun (h, _) ->
                                    List.mem holes h ~equal:Ident.tvar_equal))
                        in
                        let c_d =
                          delta
                            (Map.Poly.set template_map ~key:tvar
                               ~data:e.TemplateLineage.delta)
                            qualifiers_map
                        in
                        let c =
                          if polarity then Logic.BoolTerm.or_of [ c_old; c_d ]
                          else Logic.BoolTerm.and_of [ c_old; c_d ]
                        in
                        Option.iter check ~f:(fun check -> check c (full ()));
                        c
                    | None -> full ())
                | None -> full ()
              in
              if TemplateLineage.is_base tmpl then remember key tmpl c;
              c)
      | _ -> full ()
  end

  (* [cgen_from_exatom]'s term together with its memo entry, where there is
     one: an atom read through the truth table inside [cgen].  A formula atom,
     or any atom outside [cgen], has none. *)
  let cgen_from_exatom_entry ?symbolic vs template_map qualifiers_map unknowns
      param_senv temp_param_senv polarity = function
    | ExAtom.FCon (param_senv, phi) ->
        ( (if polarity then Fn.id else Logic.BoolTerm.neg_of)
          @@ cgen_from_fcon template_map qualifiers_map unknowns polarity
               (param_senv, phi),
          None )
    | ExAtom.(PApp ((_, _), _) | PPApp ((_, _), ((_, _), _))) as atom -> (
        let compute () =
          cgen_from_ppapp ?symbolic vs template_map qualifiers_map unknowns
            polarity param_senv temp_param_senv atom
        in
        let compute () =
          if not (TemplateLineage.active ()) then compute ()
          else
            let check =
              if not (Lazy.force GrownAtoms.checking) then None
              else
                Some
                  (fun c f ->
                    let senv = Map.force_merge param_senv temp_param_senv in
                    let old t = Logic.ExtTerm.to_old_fml Map.Poly.empty senv t in
                    let outcome =
                      try
                        match
                          Z3Smt.Z3interface.check_valid ~timeout:(Some 20000)
                            ~id vs.VersionSpace.fenv
                            (Formula.mk_iff (old c) (old f))
                        with
                        | `Valid -> "valid"
                        | `Invalid _ ->
                            Stdlib.Printf.eprintf
                              "[grown-atom-check] NOT EQUIVALENT\n%s\n%s\n%!"
                              (Formula.str_of (old c)) (Formula.str_of (old f));
                            "invalid"
                        | _ -> "undecided"
                      with e when not (Common.Timer.is_async e) -> "error"
                    in
                    Common.PhaseTime.event
                      ("synthesis/grown-atom/check-" ^ outcome))
            in
            GrownAtoms.compute ?check
              ~symbolic:(Option.value symbolic ~default:false)
              ~polarity ~unknowns ~template_map ~qualifiers_map atom
              ~full:compute ~delta:(fun template_map qualifiers_map ->
                cgen_from_ppapp ?symbolic vs template_map qualifiers_map
                  unknowns polarity param_senv temp_param_senv atom)
        in
        match !atom_constr_memo with
        | None -> (compute (), None)
        | Some memo -> (
            let key =
              ( Option.value symbolic ~default:false,
                !naming_clause,
                polarity,
                atom,
                Set.to_list unknowns )
            in
            match Map.Poly.find !memo key with
            | Some e -> incr CgenProfile.memo_hits; (e.term, Some e)
            | None ->
                incr CgenProfile.memo_misses;
                let e =
                  {
                    term = compute ();
                    shares = [];
                    shared_slot = SharedParams.new_slot ();
                  }
                in
                memo := Map.Poly.set !memo ~key ~data:e;
                (e.term, Some e)))

  let cgen_from_exatom ?symbolic vs template_map qualifiers_map unknowns
      param_senv temp_param_senv polarity atom =
    fst
    @@ cgen_from_exatom_entry ?symbolic vs template_map qualifiers_map unknowns
         param_senv temp_param_senv polarity atom

  (* The entry's share for [params] and [sub], computed at the first request. *)
  let share_of_entry ~temp_param_senv ~params ~sub entry =
    let sub_key = Option.map sub ~f:Map.Poly.to_alist in
    match
      List.find entry.shares ~f:(fun (params', sub', _) ->
          Stdlib.(params' = params) && Stdlib.(sub' = sub_key))
    with
    | Some (_, _, d) -> d
    | None ->
        let d =
          CgenProfile.time 13 @@ fun () ->
          DisjunctionAssembly.derive ~subst:cgen_subst ~temp_param_senv ~params
            ~sub entry.term
        in
        entry.shares <- (params, sub_key, d) :: entry.shares;
        d

  let _ = Random.init 0

  (* [separate_conflicting_carriers]: the example clauses whose sort
     variables are renamed apart, by their printed form (a clause holds sets,
     so neither polymorphic equality nor hashing may be used on it), and the
     guard witness each example clause's constraint asserted, by the same key.
     Both live as long as this functor instance, i.e. one solve. *)
  let carrier_separated_set = Hash_set.Poly.create () (* global-ok: one functor application per solve *)

  let clause_witnesses : (string, Logic.term) Hashtbl.Poly.t =
    Hashtbl.Poly.create () (* global-ok: one functor application per solve *)

  let carriers_separated_any () =
    config.separate_conflicting_carriers
    && not (Hash_set.is_empty carrier_separated_set)

  let carrier_separated clause =
    carriers_separated_any ()
    && Hash_set.mem carrier_separated_set (ExClause.str_of clause)

  (* how many of the shared witnesses (a prefix of [witness_order] read
     oldest first, separated ones left out) were last found jointly
     satisfiable; -1 before any *)
  let shared_known_sat = ref (-1) (* global-ok: one functor application per solve *)

  (* the keys of [clause_witnesses], newest first *)
  let witness_order = ref [] (* global-ok: one functor application per solve *)

  let record_witness clause w =
    if config.separate_conflicting_carriers then (
      let k = ExClause.str_of clause in
      if not (Hashtbl.Poly.mem clause_witnesses k) then (
        Common.PhaseTime.event "synthesis/carrier-witness-recorded";
        witness_order := k :: !witness_order);
      Hashtbl.Poly.set clause_witnesses ~key:k ~data:w)

  (* Is the conjunction of these closed witnesses satisfiable over the shared
     sorts?  [Some false] only on Z3's [unsat]; [None] when it is not decided
     within a deterministic resource limit of 4,000,000 units (the budget the
     zero-unknown ladder gives an optional instanced question) or the
     conversion fails.  Each conjunct is a question [witness_satisfiable]
     already asks alone, with no limit, for every example that has one, so
     the conjunction is of a shape the default path asks; it is not refused
     for a sequence-sorted binder as [may_not_return] would.

     The question is asked first with Z3's E-matching off
     ([Z3interface.with_ematching false]: quantifiers instantiated by
     model-based instantiation only) and, when that leaves it undecided, as
     before, each ask under the same resource limit.  Both asks put the same
     assertions, and an [unsat] or a [sat] of either is a decision of that
     question, so the answer read is never other than the plain ask's would
     be where that one decides; the order only decides which strategy is
     tried first.  Why first: the witnesses quantify over the uninterpreted
     sorts the examples share and over ownership-carrier arrays from them,
     and on such conjunctions the matching rules keep producing instances
     until the limit runs out, so the plain ask came back undecided on
     every conflicting set met on a Rust-derived input (14 of 14 questions,
     each also undecided at 60 s in a fresh process) while the same
     questions with E-matching off were [unsat] within the limit; an
     undecided answer leaves the examples shared, and the synthesis round
     then fails the same way at every widening of the templates. *)
  let witnesses_satisfiable ws =
    match
      Formula.and_of
      @@ List.map ws ~f:(Logic.ExtTerm.to_old_fml Map.Poly.empty Map.Poly.empty)
    with
    | exception exn_ when not (Common.Timer.is_async exn_) -> None
    | phi -> (
        let ask ~ematching_off =
          match
            Common.PhaseTime.with_phase "synthesis/carrier-conflict-check"
              (fun () ->
                (if ematching_off then Z3Smt.Z3interface.with_ematching false
                 else fun f -> f ())
                @@ fun () ->
                Z3Smt.Z3interface.with_rlimit ~label:"carrier-conflict"
                  (Some 4_000_000) (fun () ->
                    Z3Smt.Z3interface.check_sat ~id (LogicOld.get_fenv ())
                      [ phi ]))
          with
          | `Unsat -> Some false
          | `Sat _ -> Some true
          | _ -> None
          | exception exn_ when not (Common.Timer.is_async exn_) -> None
        in
        match ask ~ematching_off:true with
        | Some b ->
            Common.PhaseTime.event
              (if b then "synthesis/carrier-conflict-ematching-off/sat"
               else "synthesis/carrier-conflict-ematching-off/unsat");
            Some b
        | None ->
            Common.PhaseTime.event
              "synthesis/carrier-conflict-ematching-off/undecided";
            ask ~ematching_off:false)

  (* Called on an unsat core of a synthesis query.  When the guard witnesses
     of the examples that still share the query's carriers are jointly
     unsatisfiable -- a conflict no template parameter takes part in, so the
     query is unsat for every template and growing the templates cannot help
     -- the examples are walked in the order their witnesses were first
     recorded, each one kept on the shared carriers while the witnesses kept
     so far stay satisfiable with it, and given carriers of its own
     otherwise; then [true] is answered.  Otherwise nothing changes and the
     answer is [false].  The core itself does not name the conflict: the
     query holds the earlier rounds' examples untracked, so a core of two
     tracked examples can stand for a conflict with an untracked one.
     Contract: answers [true] only after adding at least one clause to
     [carrier_separated_set] (the examples kept shared are satisfiable
     together, so the first undecided or conflicting one is separated), so a
     caller that retries on [true] retries finitely often.  A witness is
     closed (its parameters are bound by its own existential), so each
     question mentions only the shared sorts and the theories; an undecided
     question counts as no conflict (the example stays shared), which leaves
     the round as it was without the option. *)
  let separate_conflicting_carriers ~current _ucores =
    if not config.separate_conflicting_carriers then false
    else
      (* only the examples the round fits: a clause recorded in an earlier
         round and since replaced is no part of the query *)
      let current =
        Hash_set.Poly.of_list (List.map (Set.to_list current) ~f:ExClause.str_of)
      in
      let shared =
        List.rev !witness_order
        |> List.filter_map ~f:(fun k ->
               if Hash_set.mem carrier_separated_set k || not (Hash_set.mem current k)
               then None
               else Option.map (Hashtbl.Poly.find clause_witnesses k) ~f:(fun w -> (k, w)))
      in
      Common.PhaseTime.event
        (if List.length shared < 2 then "synthesis/carrier-unsat-round-few"
         else "synthesis/carrier-unsat-round");
      if List.length shared < 2 || List.length shared = !shared_known_sat then
        false
      else
        match witnesses_satisfiable (List.map shared ~f:snd) with
        | Some true ->
            (* witnesses are only added, so this set is known satisfiable
               until one more is recorded *)
            shared_known_sat := List.length shared;
            false
        | None ->
            Common.PhaseTime.event "synthesis/carrier-conflict-undecided";
            false
        | Some false ->
            let separated =
              List.fold shared ~init:([], 0) ~f:(fun (kept, n) (k, w) ->
                  match witnesses_satisfiable (w :: kept) with
                  | Some false ->
                      Hash_set.add carrier_separated_set k;
                      (kept, n + 1)
                  | Some true | None -> (w :: kept, n))
              |> fun (kept, n) ->
              (* the kept ones were found satisfiable together (or undecided:
                 then they are asked again once a witness is added) *)
              shared_known_sat := List.length kept;
              n
            in
            if separated = 0 then false
            else (
              Common.PhaseTime.event "synthesis/carriers-separated";
              Debug.print
              @@ lazy
                   (sprintf
                      "*** %d example(s) get carriers of their own: their \
                       guard witnesses conflict with the shared ones"
                      separated);
              true)

  (* is [exists params. conds] satisfiable?  Cached: the same conditions recur
     across rounds.  A failure to decide counts as "do not assert". *)
  let witness_cache : (string, bool) Hashtbl.Poly.t = Hashtbl.Poly.create ()

  let witness_satisfiable fenv param_senv conds =
    match
      Formula.and_of
      @@ List.map conds ~f:(Logic.ExtTerm.to_old_fml Map.Poly.empty param_senv)
    with
    (* The CONVERSION can raise, and it used to do so outside the guard below,
       which covered only the solver call.  A condition may mention something
       that is not a parameter -- a NULLARY unknown is one, because it is a
       variable rather than an application and so appears in neither the
       parameter environment nor any argument list -- and the conversion then
       fails with that name unbound, out of the synthesizer, where the caller
       wanted a verdict.  It is a failure to decide like any other, so it takes
       the same answer: do not assert the witness.  That is the safe direction,
       since leaving it out only ever WEAKENS the synthesis query (the witness
       is a conjunct), so no candidate the query would accept is lost. *)
    | exception exn_ when not (Common.Timer.is_async exn_) -> false
    | phi ->
    Hashtbl.Poly.find_or_add witness_cache (Formula.str_of phi)
      ~default:(fun () ->
        match Z3Smt.Z3interface.check_sat ~id fenv [ phi ] with
        | `Sat _ -> true
        | _ -> false
        | exception exn_ when not (Common.Timer.is_async exn_) -> false)

  (* ------------------------------------------------------------------
     The other route to a constraint from an example clause, preserved from
     the branch that wrote it: instead of evaluating each hole against the
     truth table, keep the clause's own quantifier structure and hand the
     result to a solver for quantified formulas.  A universal the example
     carries becomes a lambda, the whole is applied to a [QSAT] variable, and
     a clause that still has quantified variables is wrapped in one more
     universal -- the "QSAT hole" -- which is what a strategy-improvement
     solver is given to close.

     Switched by [parametric.qsat_clause_constraints], off by default.  It is unfinished
     on the branch and is kept because the *route* is a design alternative to
     the propositional abstraction and not merely an implementation of it: the
     hole stays a quantified formula rather than a row of a table.

     The polarity is not a defect, although it reads like one: both sides are
     built without a negation and the implication below supplies it, so the
     clause is [/\ negatives => \/ positives], which is what an example clause
     means.  What is genuinely open is *where the marker sits* relative to that
     negation: a negative atom currently yields [not (QSAT phi)], and whether
     the design wants [QSAT (not phi)] cannot be decided until the route runs.
     The vacuous boolean the marker binds makes the two the same formula and
     different queries, since only one of them hands the solver the negation. *)

  (* DEFERRED RATHER THAN ABANDONED.  The near-term goal for this template is
     the case where every index is universally quantified; letting a solver
     choose each quantifier's direction is the step after it.  The question
     that step has to answer before this is built: the argument that the
     abstraction loses nothing is made for a universally closed reading, and
     nothing is known about what an existential position does to it. *)
  (* UNREACHABLE BY DEFAULT (QSAT route). *)
  (* DUBIOUS in two ways, both of them the branch's and both preserved rather
     than repaired, because repairing unexercised code hides what it was. *)
  let replace_concrete_clause_with_QSAT vs template_map qualifiers_map unknowns
      temp_param_senv clause =
    let change_foralls_to_lambdas (term : Logic.term) =
      let open Logic in
      let rec iter (term : Logic.term) =
        match term with
        | Bin (Forall, tv, sort, rest, info) -> Bin (Lambda, tv, sort, iter rest, info)
        | _ -> term
      in
      iter term
    in
    let apply_qsat (term : Logic.term) =
      Logic.Term.mk_var_app (Ident.Tvar "QSAT") [ term ]
    in
    let prepend_qsat_hole (formula : Formula.t) =
      Formula.mk_bind Forall
        [ (Ident.Tvar "QSAT_HOLE", LogicOld.T_bool.SBool) ]
        formula
    in
    (* The QSAT term route, as far as it was taken: an example atom's constraint
       has its universals turned into lambdas and is handed to a single unknown
       [QSAT] applied to that abstraction, so that a solver for quantified
       formulas decides the whole atom instead of the truth table deciding each
       hole.  It is not wired to anything: on the branch this comes from, the
       only caller computed the term and discarded it.  Kept because the
       [QSAT_HOLE] binder below is the other half of the same design. *)
    let _qsat_term_of_exatom param_senv atom =
      apply_qsat @@ change_foralls_to_lambdas
      @@ cgen_from_exatom vs template_map qualifiers_map unknowns param_senv
           temp_param_senv true atom
    in
    let param_senv = Logic.of_old_sort_env_map @@ ExClause.params_of clause in
    (* No polarity parameter: both sides are built positively and
       [mk_imply] below negates the antecedent. *)
    let setup_formula atom =
      let term =
        cgen_from_exatom vs template_map qualifiers_map unknowns param_senv
          temp_param_senv true atom
      in
      let qvars =
        fst @@ Logic.Term.let_quants @@ snd @@ Logic.Term.let_lam term
      in
      let env_map, _ = ExAtom.to_old_formula true atom in
      let env_map = Map.Poly.map env_map ~f:Logic.ExtTerm.of_old_sort in
      let formula =
        Evaluator.simplify
        @@ Logic.ExtTerm.to_old_formula env_map temp_param_senv term []
      in
      let formula =
        if
          Set.exists (Formula.term_sort_env_of formula)
            ~f:(snd >> Term.is_string_sort)
          || Set.exists (Formula.funsyms_of formula) ~f:(function
               | T_string.StrConst _ -> true
               | _ -> false)
        then (* an ite is eliminated where the theory of strings is involved *)
          Evaluator.simplify @@ Formula.elim_ite formula
        else formula
      in
      let formula =
        if List.is_empty qvars then formula else prepend_qsat_hole formula
      in
      formula
    in
    let positives =
      Formula.or_of
      @@ List.map (Set.to_list clause.ExClause.positive) ~f:setup_formula
    in
    let negatives =
      Formula.and_of
      @@ List.map (Set.to_list clause.ExClause.negative) ~f:setup_formula
    in
    Formula.mk_imply negatives positives

  (* [cgen_from_pex]'s term, taken apart where [constr_of_pex] can assemble
     its conversion from shared per-atom pieces: [Disj] stands for

       with_witnesses (forall params (subst sub (or_of terms)))

     (no [subst] where [sub] is [None]), where [witness ()] decides the
     conjunct [with_witnesses] adds, and [entries] are the memo entries the
     terms came from.  [Whole] is every other shape. *)
  type pex_parts =
    | Whole of Logic.term
    | Disj of {
        params : Logic.sort_env_list;
        sub : (Ident.tvar, Logic.term) Map.Poly.t option;
        terms : Logic.term list;
        entries : atom_entry list;
        witness : unit -> Logic.term option;
      }

  let quantified_of_disj ~params ~sub terms =
    let phi = Logic.BoolTerm.or_of terms in
    Logic.BoolTerm.forall params
    @@ match sub with None -> phi | Some sub -> cgen_subst sub phi

  (* the term [cgen_from_pex] always returned; the quantified formula is built
     before the witness is decided, as it was *)
  let term_of_pex_parts = function
    | Whole t -> t
    | Disj { params; sub; terms; witness; _ } -> (
        let quantified = quantified_of_disj ~params ~sub terms in
        match witness () with
        | None -> quantified
        | Some w -> Logic.BoolTerm.and_of [ w; quantified ])

  (* The one-point reading of an example clause over witness results.

     Shape: every atom of [clause] is either a formula atom or a NEGATIVE
     application [g => not F(a, r)] of a functional unknown [F] whose last
     argument is a parameter [r] that occurs in no other argument of any atom
     (it may occur in guards and formula atoms); every parameter of that kind
     is called a result.  Other parameters may occur in the arguments [a].

     Meaning.  A functional unknown's template is the graph [r = t(a)] of a
     term (the template of [FNPredicate], an [ite] chain ending in an
     unguarded branch), so the atom instantiated is [g => r <> t(a)], i.e.
     [not g \/ r <> t(a)], and for a result [r] that occurs in no other
     literal's equation
       [forall r. (r <> t(a) \/ psi(r)) <=> psi(t(a))]    (one-point rule).
     Applied to every result in turn (no [t(a)] mentions a result: the
     results are excluded from the arguments [a]), the clause becomes the
     disjunction of the negated guards and the formula atoms with each result
     replaced by its template term -- for an example from a counterexample,
     the clause's own pure part at the counterexample's arguments, over the
     template's parameters.  The remaining parameters are read as
     [pex_strategy] reads them: a universal for [Quantify], the dummy for a
     parameter of a fixed carrier under the other strategies.

     Contract.  [None] when the clause is not of the shape, when a template
     term cannot be read off the atom's constraint as an equation with the
     result alone on one side (a total predicate's template is a disjunction,
     for one), or when the conversion raises; the caller then keeps its own
     reading.  [Some c]: [c] is equivalent to the per-atom reading of the
     clause under [Quantify], provided the atom's holes take the values its
     truth-table row gives them, which is so when no hole qualifier of [F]
     reads the result position (a row is taken with the parameters at their
     defaults). *)
  (* A shape gate on the size of the elimination below: 2^k conjuncts for k
     reads.  Not a time budget: past it the clause keeps the default reading,
     a sound instance. *)
  let ackermann_max_reads = 6

  (* Eliminate [forall u. phi] for each [u] of [us] (array-sorted variables)
     by Ackermann's reduction over its Boolean reads.

     Assumes: [us] are variables of array sorts free in [phi].  Returns
     [Some psi] with [psi] equivalent to [forall us. phi] in the theory of
     arrays, when every occurrence of each [u] in [phi] outside binders is
     the base of a chain [select (... (select u i_1) ...) i_n] whose sort is
     Boolean, no index mentions a [u] or a read, no [u] occurs under a binder,
     and there are at most [ackermann_max_reads] distinct reads; [None]
     otherwise.  Why it is exact: an array (curried, for a chain) is a total
     function, and any assignment of Booleans to finitely many reads that
     gives equal values to reads at equal index tuples extends to one, so
     [forall u. phi(u[I_1], ..., u[I_k])] holds iff for every [b] in
     {true,false}^k, [phi(b)] holds or two reads given different values are at
     equal index tuples (the same [u], componentwise equal indices).  No
     quantifier is added, so the result is quantifier-free when [phi] is. *)
  let ackermann_bool_reads us phi =
    let rec chain t idxs =
      match t with
      | Term.FunApp (T_array.ASelect _, [ a; i ], _) -> chain a (i :: idxs)
      | Term.Var (u, _, _) when Set.mem us u -> Some (u, idxs)
      | _ -> None
    in
    let reads = (* global-ok: local to one call *) ref [] in
    let ok = (* global-ok: local to one call *) ref true in
    (* Reads sit inside Boolean terms embedded in atoms ([T_bool.Formula],
       the clause's [= true (u x)]), which a scope-aware rewrite does not
       enter; so the rewrite enters every subterm, and is used only on a
       formula with no quantifier and no [let], and every index must be built
       from variables free in [phi] -- an index under an array lambda that
       mentions its bound variable is not, and makes the elimination
       decline *)
    let free = Formula.tvs_of phi in
    if not (Formula.is_quantifier_free phi && Formula.is_let_free phi) then
      ok := false;
    let phi' =
      if not !ok then phi
      else
      Formula.map_term phi ~f:(fun t ->
          match t with
          | Term.FunApp (T_array.ASelect _, _, _) -> (
              match Term.sort_of t with
              | T_bool.SBool -> (
                  match chain t [] with
                  | None -> t
                  | Some (u, idxs) -> (
                      if
                        List.exists idxs ~f:(fun i ->
                            Set.exists (Term.tvs_of i) ~f:(fun x ->
                                Set.mem us x || (not (Set.mem free x))
                                || List.exists !reads ~f:(fun (_, _, b) ->
                                       Ident.tvar_equal x b)))
                      then (
                        ok := false;
                        t)
                      else
                        match
                          List.find !reads ~f:(fun (u', idxs', _) ->
                              Ident.tvar_equal u u'
                              && List.equal Stdlib.( = ) idxs idxs')
                        with
                        | Some (_, _, b) -> Term.mk_var b T_bool.SBool
                        | None ->
                            let b = Ident.mk_fresh_tvar () in
                            reads := (u, idxs, b) :: !reads;
                            Term.mk_var b T_bool.SBool))
              | _ -> t)
          | _ -> t)
    in
    let reads = List.rev !reads in
    (* act counters naming why the elimination declined *)
    if not !ok then (
      Common.PhaseTime.event "synthesis/fn-one-point/universals-declined/index";
      None)
    else if List.length reads > ackermann_max_reads then (
      Common.PhaseTime.event "synthesis/fn-one-point/universals-declined/reads";
      None)
    else if Set.exists (Formula.tvs_of phi') ~f:(Set.mem us) then (
      Common.PhaseTime.event
        "synthesis/fn-one-point/universals-declined/other-occurrence";
      Debug.print
      @@ lazy
           ("[fn-one-point/universals] declined, other occurrence in: "
          ^ Formula.str_of phi');
      None)
    else
      let rec assignments = function
        | [] -> [ [] ]
        | r :: rs ->
            let tl = assignments rs in
            List.map tl ~f:(fun a -> (r, true) :: a)
            @ List.map tl ~f:(fun a -> (r, false) :: a)
      in
      let conjuncts =
        List.map (assignments reads) ~f:(fun asg ->
            let sub =
              Map.Poly.of_alist_exn
              @@ List.map asg ~f:(fun ((_, _, b), v) ->
                  (b, if v then T_bool.mk_true () else T_bool.mk_false ()))
            in
            let collisions =
              List.concat_mapi asg ~f:(fun i ((u, idxs, _), v) ->
                  List.filter_mapi asg ~f:(fun j ((u', idxs', _), v') ->
                      if
                        j <= i || Bool.equal v v'
                        || (not (Ident.tvar_equal u u'))
                        || List.length idxs <> List.length idxs'
                      then None
                      else
                        Some
                          (Formula.and_of
                             (List.map2_exn idxs idxs' ~f:Formula.eq))))
            in
            Formula.or_of (Formula.subst sub phi' :: collisions))
      in
      Some (Formula.and_of conjuncts)

  (* [cell_cuts x phi]: for a qualifier [phi] whose only free variable is the
     integer [x], integers [b_1, ..., b_m] such that every atom of [phi] has
     one truth value on each integer interval free of them; [None] when an
     atom mentioning [x] is not a comparison of terms affine in [x] (or a
     binder, a let, an uninterpreted application is met).  For an atom
     [d(x) op 0] with [d(x) = c * x + k], [c <> 0], the truth value changes
     only across [-k / c]; its floor and ceiling are both returned, so an
     interval free of both lies strictly on one side of it. *)
  let cell_cuts x phi =
    let affine_cuts t1 t2 acc =
      if not (Set.mem (Term.tvs_of t1) x || Set.mem (Term.tvs_of t2) x) then
        Some acc
      else if not (Term.is_int_sort (Term.sort_of t1)) then None
      else
        let d = T_int.mk_sub t1 t2 in
        match AffineTerm.exact_coeff_of x T_int.SInt d with
        | Some (Value.Int c) when Z.equal c Z.zero -> Some acc
        | Some (Value.Int c) -> (
            match
              try
                Some
                  (Evaluator.eval_term
                     (Term.subst (Map.Poly.singleton x (T_int.zero ())) d))
              with exn_ when not (Common.Timer.is_async exn_) -> None
            with
            | Some (Value.Int k) ->
                let num = Z.neg k in
                Some (Z.fdiv num c :: Z.cdiv num c :: acc)
            | _ -> None)
        | _ -> None
    in
    let rec go acc = function
      | Formula.Atom ((Atom.True _ | Atom.False _), _) -> Some acc
      | Formula.Atom
          ( Atom.App
              ( Predicate.Psym
                  ( T_int.Leq | T_int.Geq | T_int.Lt | T_int.Gt | T_bool.Eq
                  | T_bool.Neq ),
                [ t1; t2 ],
                _ ),
            _ ) ->
          if not (Set.is_empty (Term.fvar_apps_of t1) && Set.is_empty (Term.fvar_apps_of t2))
          then None
          else affine_cuts t1 t2 acc
      | Formula.Atom _ as phi ->
          if Set.mem (Formula.tvs_of phi) x then None else Some acc
      | Formula.UnaryOp (Formula.Not, phi, _) -> go acc phi
      | Formula.BinaryOp (_, phi1, phi2, _) ->
          Option.bind (go acc phi1) ~f:(fun acc -> go acc phi2)
      | phi -> if Set.mem (Formula.tvs_of phi) x then None else Some acc
    in
    go [] phi

  (* The integer cells of the line cut at the sorted, duplicate-free [cuts]:
     each a constraint on [x] and a point satisfying it.  The singletons
     [{b_i}], the gaps between consecutive cuts when non-empty, and the two
     rays.  They partition the integers. *)
  let cells_of_cuts x cuts =
    let v = Term.mk_var x T_int.SInt in
    let le a b = Formula.leq a b in
    let int n = T_int.mk_int n in
    match cuts with
    | [] -> [ (Formula.mk_true (), Z.zero) ]
    | first :: _ ->
        let last = List.last_exn cuts in
        let rec gaps = function
          | b1 :: (b2 :: _ as tl) ->
              let gap =
                if Z.(geq (sub b2 b1) (of_int 2)) then
                  [ ( Formula.and_of
                        [ le (int Z.(b1 + one)) v; le v (int Z.(b2 - one)) ],
                      Z.(b1 + one) ) ]
                else []
              in
              gap @ gaps tl
          | _ -> []
        in
        ((le v (int Z.(first - one)), Z.(first - one))
         :: List.map cuts ~f:(fun b -> (Formula.eq v (int b), b)))
        @ gaps cuts
        @ [ (le (int Z.(last + one)) v, Z.(last + one)) ]

  (* The cell reading of an open head (see [fn_one_point_open_heads]):
     [Some phi] with [phi] equivalent to the head [P(.., r, ..)] at every
     integer [r], or [None] when its conditions do not hold.  Conditions: the
     atom's guard is true, its only parameter is one integer result [r] of
     the clause, occurring bare at exactly one argument position [j] and
     nowhere else; the other arguments are ground; [P]'s template applies
     each hole to its own parameters in order ([holes_applied_to_params]),
     takes no tuple-table specialisation or cell columns, and mentions its
     [j]-th parameter only inside hole applications; every qualifier of every
     hole that reads that parameter is, at the other arguments, a formula
     whose atoms are affine in it ([cell_cuts]).  Then the template's value
     at [r] depends on [r] only through those qualifiers, which are constant
     on each cell, so [P(.., r, ..) <=> \/_C (r in C /\ P(.., v_C, ..))].
     Building each [P(.., v_C, ..)] registers its row in the truth table. *)
  let open_head_cells vs template_map qualifiers_map unknowns param_senv
      temp_param_senv senv ~results atm =
    match atm with
    | ExAtom.PPApp ((ps, guard), ((pvar, sorts), args))
      when Formula.is_true guard -> (
        match Map.Poly.to_alist ps with
        | [ (r, srt) ] when Map.Poly.mem results r && Term.is_int_sort srt -> (
            let is_r = function
              | Term.Var (y, _, _) -> Ident.tvar_equal y r
              | _ -> false
            in
            let positions =
              List.filter_mapi args ~f:(fun i t ->
                  if is_r t then Some i else None)
            in
            let others_ground =
              List.for_all args ~f:(fun t ->
                  is_r t
                  || Set.is_empty (Term.tvs_of t)
                     && Set.is_empty (Term.fvar_apps_of t))
            in
            let tvar = Ident.pvar_to_tvar pvar in
            match
              ( positions,
                Map.Poly.find template_map tvar,
                Map.Poly.find qualifiers_map tvar )
            with
            | [ j ], Some template, Some hole_qualifiers_map
              when others_ground
                   && (not (Map.Poly.mem !tuple_tables tvar))
                   && (not (template_has_cells template_map pvar))
                   && holes_applied_to_params template_map hole_qualifiers_map
                        pvar (List.length args) -> (
                let tparams, body = Logic.Term.let_lam template in
                let xj = fst (List.nth_exn tparams j) in
                let holes =
                  Set.Poly.of_list (List.map hole_qualifiers_map ~f:fst)
                in
                (* whether [xj] occurs in [t] outside the hole applications *)
                let rec outside t =
                  match t with
                  | Logic.Var (y, _) -> Ident.tvar_equal y xj
                  | Logic.Con _ -> false
                  | Logic.App _ -> (
                      let h, targs = Logic.Term.let_apps t in
                      match h with
                      | Logic.Var (y, _) when Set.mem holes y -> false
                      | _ -> outside h || List.exists targs ~f:outside)
                  | Logic.Bin (_, y, _, t', _) ->
                      (not (Ident.tvar_equal y xj)) && outside t'
                  | Logic.Let (y, _, t1, t2, _) ->
                      outside t1 || ((not (Ident.tvar_equal y xj)) && outside t2)
                  | Logic.TyApp (t', _, _) | Logic.TyLam (_, t', _) -> outside t'
                in
                if outside body then None
                else
                  let arity = List.length args in
                  let cuts =
                    List.fold hole_qualifiers_map ~init:(Some [])
                      ~f:(fun acc (_, quals) ->
                        List.fold quals ~init:acc
                          ~f:(fun acc (_, (_, qsenv, qphi)) ->
                            Option.bind acc ~f:(fun acc ->
                                if List.length qsenv <> arity then None
                                else
                                  let formals = List.map qsenv ~f:fst in
                                  let x = List.nth_exn formals j in
                                  if not (Set.mem (Formula.tvs_of qphi) x) then
                                    Some acc
                                  else
                                    let sub =
                                      Map.Poly.of_alist_exn
                                      @@ List.filter_mapi
                                           (List.zip_exn formals args)
                                           ~f:(fun i (y, t) ->
                                             if i = j then None else Some (y, t))
                                    in
                                    Option.map
                                      (cell_cuts x (Formula.subst sub qphi))
                                      ~f:(fun cs -> cs @ acc))))
                  in
                  match cuts with
                  | None -> None
                  | Some cuts ->
                      let cuts = List.dedup_and_sort cuts ~compare:Z.compare in
                      Some
                        (Formula.or_of
                        @@ List.map (cells_of_cuts r cuts) ~f:(fun (in_c, v) ->
                               let atm_c =
                                 ExAtom.PApp
                                   ( (pvar, sorts),
                                     List.mapi args ~f:(fun i t ->
                                         if i = j then T_int.mk_int v else t) )
                               in
                               Formula.and_of
                                 [
                                   in_c;
                                   Logic.ExtTerm.to_old_fml Map.Poly.empty senv
                                   @@ cgen_from_exatom vs template_map
                                        qualifiers_map unknowns param_senv
                                        temp_param_senv true atm_c;
                                 ])))
            | _ -> None)
        | _ -> None)
    | _ -> None

  (* The reading of a head on another unknown that takes a result as an
     argument ([fn_one_point_open_heads]): by cells where [open_head_cells]
     applies under [OpenHeadsCells], otherwise with the holes' qualifiers
     symbolic in the parameters. *)
  let open_head_reading vs template_map qualifiers_map unknowns param_senv
      temp_param_senv senv ~params:_ ~results atm =
    match
      match config.fn_one_point_open_heads with
      | OpenHeadsCells ->
          open_head_cells vs template_map qualifiers_map unknowns param_senv
            temp_param_senv senv ~results atm
      | OpenHeadsOff | OpenHeadsSymbolic -> None
    with
    | Some phi ->
        Common.PhaseTime.event "synthesis/fn-one-point/open-head-cells";
        phi
    | None ->
        Common.PhaseTime.event "synthesis/fn-one-point/open-head-symbolic";
        Logic.ExtTerm.to_old_fml Map.Poly.empty senv
        @@ cgen_from_exatom ~symbolic:true vs template_map qualifiers_map
             unknowns param_senv temp_param_senv true atm

  let fn_one_point vs template_map qualifiers_map unknowns temp_param_senv
      clause =
    let params = ExClause.params_of clause in
    if Map.Poly.is_empty params || Set.is_empty clause.ExClause.negative then
      None
    else
      let fns = PCSP.Problem.fnpvs_of APCSP.problem in
      let args_of_atom atm = Option.value ~default:[] (ExAtom.args_of atm) in
      let all_atoms =
        Set.to_list (Set.union clause.ExClause.positive clause.ExClause.negative)
      in
      let mentions x t = Set.mem (Term.tvs_of t) x in
      (* [fn_one_point_open_heads]: a head on another unknown may take a
         result as an argument; it is read below ([open_head_reading]) *)
      let open_heads =
        match config.fn_one_point_open_heads with
        | OpenHeadsOff -> false
        | OpenHeadsSymbolic | OpenHeadsCells -> true
      in
      (* An application of another unknown at a point that mentions none of
         the clause's parameters ([fn_one_point_closed_atoms]).  The results
         [r] do not occur in it ([result_of] checks every other atom), so the
         clause [forall r. \/_i r_i <> t_i \/ pure(r) \/ A] with [A] free of
         [r] is [pure(t) \/ A]: such an atom keeps its ordinary reading as a
         disjunct beside the one-point formula. *)
      let closed atm =
        config.fn_one_point_closed_atoms
        && (not (ExAtom.is_fcon atm))
        && Map.Poly.is_empty (ExAtom.params_of atm)
        && not (Set.exists (ExAtom.tvs_of atm) ~f:(Map.Poly.mem params))
      in
      let result_of atm =
        match atm with
        | ExAtom.PPApp ((ps, _), ((pvar, _), args))
          when Set.mem fns (Ident.pvar_to_tvar pvar) -> (
            match List.rev args with
            | Term.Var (r, _, _) :: rest
              when Map.Poly.mem ps r
                   && (not (List.exists rest ~f:(mentions r)))
                   && List.for_all all_atoms ~f:(fun other ->
                          phys_equal other atm
                          || open_heads
                             && Set.mem clause.ExClause.positive other
                             && (not (ExAtom.is_fcon other))
                             && not (closed other)
                          || not
                               (List.exists (args_of_atom other) ~f:(mentions r)))
              ->
                Some r
            | _ -> None)
        | _ -> None
      in
      let negs, closed_negs =
        List.partition_tf (Set.to_list clause.ExClause.negative) ~f:(fun atm ->
            Option.is_some (result_of atm) || not (closed atm))
      in
      let closed_poss =
        List.filter (Set.to_list clause.ExClause.positive) ~f:closed
      in
      (* the heads on other unknowns that are neither pure nor closed: read
         only under [fn_one_point_open_heads] *)
      let open_poss =
        if not open_heads then []
        else
          List.filter (Set.to_list clause.ExClause.positive) ~f:(fun atm ->
              not (ExAtom.is_fcon atm || closed atm))
      in
      let results = List.map negs ~f:(fun atm -> (atm, result_of atm)) in
      if
        List.is_empty negs
        || (not (List.for_all results ~f:(fun (_, r) -> Option.is_some r)))
        || ((not open_heads)
           && Set.exists clause.ExClause.positive ~f:(fun atm ->
                  not (ExAtom.is_fcon atm || closed atm)))
      then None
      else
        try
          let param_senv = Logic.of_old_sort_env_map params in
          let senv = Map.force_merge param_senv temp_param_senv in
          (* each result's template term, read off the unguarded atom's
             constraint [r = t(a)] *)
          let defs =
            List.map results ~f:(fun (atm, r) ->
                let r = Option.value_exn r in
                let unguarded =
                  match atm with
                  | ExAtom.PPApp ((ps, _), papp) ->
                      ExAtom.PPApp ((ps, Formula.mk_true ()), papp)
                  | _ -> atm
                in
                let c =
                  Logic.ExtTerm.to_old_fml Map.Poly.empty senv
                  @@ cgen_from_exatom vs template_map qualifiers_map unknowns
                       param_senv temp_param_senv true unguarded
                in
                let is_r = function
                  | Term.Var (x, _, _) -> Ident.tvar_equal x r
                  | _ -> false
                in
                match c with
                | Formula.Atom
                    (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) ->
                    if is_r t1 then (r, t2)
                    else if is_r t2 then (r, t1)
                    else raise Stdlib.Exit
                | _ -> raise Stdlib.Exit)
          in
          let sub = Map.Poly.of_alist_exn defs in
          if
            List.exists defs ~f:(fun (_, e) ->
                Set.exists (Term.tvs_of e) ~f:(Map.Poly.mem sub))
          then None
          else
            let disjuncts =
              List.map negs ~f:(fun atm ->
                  let _, cond, _ = ExAtom.to_old_formula_and_cond atm in
                  Formula.mk_neg cond)
              @ List.filter_map (Set.to_list clause.ExClause.positive)
                  ~f:(fun atm ->
                    if not (ExAtom.is_fcon atm) then None
                    else
                      let _, phi, _ = ExAtom.to_old_formula_and_cond atm in
                      Some phi)
              @ List.map open_poss ~f:(fun atm ->
                  open_head_reading vs template_map qualifiers_map unknowns
                    param_senv temp_param_senv senv ~params ~results:sub atm)
            in
            let rest =
              Map.Poly.filter_keys params ~f:(Fn.non (Map.Poly.mem sub))
            in
            (* The results named instead of substituted (see
               [fn_one_point_open_heads]), in a clause with an open head
               only: [exists r. (/\_i r_i = t_i) /\ pure(r)] is [pure(t)] in
               every model because no [r_i] occurs in any [t_i] (checked
               above) and the existential is [r]'s only binder.  Taken only
               where nothing is left universally quantified ([kept] empty,
               decided below; otherwise the existential would sit under the
               universal) and where the universals step cannot apply (it
               reads the substituted formula) *)
            let name_ok =
              (not (List.is_empty open_poss))
              && not
                   (config.fn_one_point_universals
                   && Map.Poly.exists rest ~f:Term.is_array_sort)
            in
            let phi =
              if name_ok then Formula.or_of disjuncts
              else Formula.subst sub (Formula.or_of disjuncts)
            in
            (* the open universal predicates ([fn_one_point_universals]):
               their universal eliminated where [ackermann_bool_reads]
               applies, otherwise left to the reading below *)
            let rest, phi =
              let arrs =
                if config.fn_one_point_universals then
                  Map.Poly.filter rest ~f:Term.is_array_sort
                else Map.Poly.empty
              in
              (* Exactness needs the witnesses' terms to read the open array
                 only through the formula: a hole qualifier of a witness's
                 template that reads an array argument is evaluated in its
                 truth-table row with the parameters at their defaults, so the
                 witness term would see the default array while the clause
                 reads every array, and the elimination would demand of the
                 template what no template can give (observed: a template
                 whose guard reads the predicate at the argument, the
                 solution the control finds, excluded round after round). *)
              let hole_reads_array =
                List.exists results ~f:(fun (atm, _) ->
                    match atm with
                    | ExAtom.PPApp (_, ((pvar, _), _)) -> (
                        match
                          Map.Poly.find qualifiers_map
                            (Ident.pvar_to_tvar pvar)
                        with
                        | None -> false
                        | Some hqs ->
                            List.exists hqs ~f:(fun (_, quals) ->
                                List.exists quals
                                  ~f:(fun (_, (_, qsenv, qphi)) ->
                                    let fv = Formula.tvs_of qphi in
                                    List.exists qsenv ~f:(fun (x, srt) ->
                                        Term.is_array_sort srt && Set.mem fv x))))
                    | _ -> false)
              in
              if Map.Poly.is_empty arrs then (rest, phi)
              else if hole_reads_array then (
                Common.PhaseTime.event
                  "synthesis/fn-one-point/universals-declined/hole-reads-array";
                (rest, phi))
              else
                match ackermann_bool_reads (Map.key_set arrs) phi with
                | Some phi ->
                    Common.PhaseTime.event "synthesis/fn-one-point/universals";
                    ( Map.Poly.filter_keys rest
                        ~f:(Fn.non (Map.Poly.mem arrs)),
                      phi )
                | None ->
                    Common.PhaseTime.event
                      "synthesis/fn-one-point/universals-declined";
                    (rest, phi)
            in
            let ground, kept =
              match config.pex_strategy with
              | Quantify -> (Map.Poly.empty, rest)
              | InstDefault | InstRand _ ->
                  Map.Poly.partition_tf rest ~f:(fun srt ->
                      not (Sort.is_svar srt || T_dt.is_sus srt))
            in
            let named = name_ok && Map.Poly.is_empty kept in
            let phi =
              if not name_ok then phi
              else if named then
                Formula.and_of
                  (List.map defs ~f:(fun (r, e) ->
                       Formula.eq
                         (Term.mk_var r (Map.Poly.find_exn params r))
                         e)
                  @ [ phi ])
              else Formula.subst sub phi
            in
            let phi =
              Formula.subst
                (Map.Poly.map ground ~f:Term.mk_dummy)
                phi
            in
            (* A template's result is often a selector [case s [b_0; ...]],
               which the Z3 encoding has no reading for.  On the ordinary path
               it stands at the top of an atom [r = case s [...]], where
               simplification rewrites it to [\/_i (s = i /\ r = b_i)]; the
               substitution above moves it inside the clause's own atoms (an
               array index, a Boolean argument), where nothing rewrites it and
               the first satisfiability check raises outside this function's
               handler, ending the run.  So simplify the result here, which
               lifts a [case] out of a function application and rewrites it at
               an atom as above, and decline when one survives: declining hands
               the clause to the caller's ordinary reading, which is what the
               clause gets with this rule off. *)
            let phi = Evaluator.simplify phi in
            if
              Set.exists (Formula.funsyms_of phi) ~f:(function
                | T_int.Case _ -> true
                | _ -> false)
            then raise Stdlib.Exit;
            let phi =
              if not named then phi
              else (
                Common.PhaseTime.event "synthesis/fn-one-point/named-results";
                Formula.mk_exists_if_bounded
                  (List.map defs ~f:(fun (r, _) ->
                       (r, Map.Poly.find_exn params r)))
                  phi)
            in
            (* the closed atoms' ordinary readings, built only now that the
               rule applies: building one registers its rows in the truth
               tables *)
            let closed_terms =
              List.map closed_poss ~f:(fun atm ->
                  cgen_from_exatom vs template_map qualifiers_map unknowns
                    param_senv temp_param_senv true atm)
              @ List.map closed_negs ~f:(fun atm ->
                  cgen_from_exatom vs template_map qualifiers_map unknowns
                    param_senv temp_param_senv false atm)
            in
            Common.PhaseTime.event "synthesis/fn-one-point";
            if not (List.is_empty closed_terms) then
              Common.PhaseTime.event "synthesis/fn-one-point/closed-atoms";
            Some
              (Logic.BoolTerm.or_of
                 (Logic.BoolTerm.forall
                    (Map.Poly.to_alist (Logic.of_old_sort_env_map kept))
                    (Logic.ExtTerm.of_old_formula phi)
                 :: closed_terms))
        with
        | Stdlib.Exit ->
            Common.PhaseTime.event "synthesis/fn-one-point-declined";
            None
        | exn_ when not (Common.Timer.is_async exn_) ->
            Common.PhaseTime.event "synthesis/fn-one-point-failed";
            None

  let cgen_from_pex_parts vs template_map qualifiers_map unknowns
      temp_param_senv clause =
    match
      if config.fn_result_one_point then
        fn_one_point vs template_map qualifiers_map unknowns temp_param_senv
          clause
      else None
    with
    | Some c -> Whole c
    | None ->
    let param_senv = Logic.of_old_sort_env_map @@ ExClause.params_of clause in
    let entries = (* global-ok: local to one call *) ref [] in
    (* whether this clause binds the group names of its atoms' holes
       ([cells.step_exact_name_groups]); only the [Quantify] and
       [InstDefault] constraints below bind them.  The names enter only the
       terms [build_terms] builds: the shared-parameter reading builds its
       atoms itself, outside [naming_clause], so they hold no name *)
    let naming =
      config.cells.step_exact_name_groups && config.cells.step_exact
      && Option.is_some !hole_naming
      && (match config.pex_strategy with
         | Quantify | InstDefault -> true
         | InstRand _ -> false)
      && Set.exists
           (Set.union clause.ExClause.positive clause.ExClause.negative)
           ~f:holds_exact_step_index
    in
    let build_terms () =
      let f polarity atom =
        let t, entry =
          cgen_from_exatom_entry vs template_map qualifiers_map unknowns
            param_senv temp_param_senv polarity atom
        in
        Option.iter entry ~f:(fun e -> entries := e :: !entries);
        t
      in
      let outer = !naming_clause in
      naming_clause := naming;
      Exn.protect
        ~finally:(fun () -> naming_clause := outer)
        ~f:(fun () ->
          Set.to_list
          @@ Set.union
               (Set.Poly.map clause.ExClause.positive ~f:(f true))
               (Set.Poly.map clause.ExClause.negative ~f:(f false)))
    in
    (* Built at once, as it always was, unless [parametric.symbolic_shared_params] may
       replace it: building it registers the atoms' rows in the truth tables,
       which the shared-parameter reading of a symbolic atom must not do for
       nothing. *)
    let terms =
      if config.parametric.symbolic_shared_params then lazy (build_terms ())
      else Lazy.from_val (build_terms ())
    in
    let conds_of_clause () =
      Set.to_list
      @@ Set.Poly.filter_map ~f:Fn.id
      @@ Set.Poly.map
           (Set.union clause.ExClause.positive clause.ExClause.negative)
           ~f:(fun atom ->
             let _, cond, _ = ExAtom.to_old_formula_and_cond atom in
             if Formula.is_true cond then None
             else Some (Logic.ExtTerm.of_old_formula cond))
    in
    (* A parametric example's parameters are *witnesses* from a counterexample
       model, not universally quantified variables.  Both strategies bind them
       with [forall] -- [InstDefault] leaves the ones of a sort variable or an
       uninterpreted sort as variables and binds them at the end, exactly as
       [Quantify] does -- so the query says only [forall p. cond p => clause],
       which the solver can satisfy by shrinking an uninterpreted forall-sort to
       one element: there [cond] (typically [$1 <> $2]) is unsatisfiable and the
       example imposes nothing.  Checked directly: [(declare-sort a 0)] with
       [(assert (forall ((x a) (y a)) (=> (distinct x y) false)))] is [sat], and
       the candidate then stays [P := true] for ever.
       Conjoining [exists p. cond p] says that the example is required only of
       the types on which it is not empty, which is what the problem's semantics
       already says (a parametric example denotes every ground instance
       satisfying its condition; on a carrier with no such instance it denotes
       none).  Two guards: only a parameter of a **sort variable** counts — an
       integer's carrier is fixed, and including uninterpreted sorts ([SUS], the
       ADT/[declare-sort] case) cost `list_x_append_5.smt2` its answer
       (`unsat,3` in a second, then no answer in 120 s), the same trap that
       restricted [T_dt.mk_dummy_for] to sort variables — and the
       existential is asserted only when it is satisfiable -- a clause whose conditions cannot hold together is an
       empty example, and asserting them would make the synthesis query unsat
       (the clause-level counterpart of the vacuous parametric atom above). *)
    let witness () =
      if
        Map.Poly.for_all param_senv ~f:(function
          | Logic.Sort.SVar _ -> false
          | _ -> true)
      then None
      else
        match conds_of_clause () with
        | [] -> None
        | conds ->
            if witness_satisfiable vs.fenv param_senv conds then (
              let w =
                Logic.BoolTerm.exists
                  (Map.Poly.to_alist param_senv)
                  (Logic.BoolTerm.and_of conds)
              in
              record_witness clause w;
              Some w)
            else None
    in
    (* [parametric.svar_carrier_witness]: per sort variable with k >= 2
       parameters here, [exists q_1..q_k. distinct], over fresh names so that
       it shares no binder with the clause.  Implied by every carrier of k or
       more elements, hence by every genuine solution. *)
    let carrier_witness () =
      if not config.parametric.svar_carrier_witness then None
      else
        (* only the parameters that an equality or disequality between two
           sort-variable parameters mentions: a one-element carrier makes
           exactly those atoms constant, and asserting a larger carrier for
           every clause with such parameters cost an answer on an input whose
           parameters occur only under unknown functions (its synthesis
           queries ran several times slower) *)
        let compared =
          let is_svar_param x =
            match Map.Poly.find param_senv x with
            | Some (Logic.Sort.SVar _) -> true
            | _ -> false
          in
          Set.fold
            (Set.union clause.ExClause.positive clause.ExClause.negative)
            ~init:Set.Poly.empty ~f:(fun acc atom ->
              let _, cond, phi = ExAtom.to_old_formula_and_cond atom in
              let pos, neg =
                Formula.atoms_of (Formula.and_of [ phi; cond ])
              in
              Set.fold (Set.union pos neg) ~init:acc ~f:(fun acc -> function
                | Atom.App
                    ( Predicate.Psym (T_bool.Eq | T_bool.Neq),
                      [ Term.Var (x, _, _); Term.Var (y, _, _) ],
                      _ )
                  when is_svar_param x && is_svar_param y ->
                    Set.add (Set.add acc x) y
                | _ -> acc))
        in
        let by_svar =
          Map.Poly.fold param_senv ~init:Map.Poly.empty
            ~f:(fun ~key ~data acc ->
              match data with
              | Logic.Sort.SVar _ when Set.mem compared key ->
                  Map.Poly.update acc data ~f:(function
                    | None -> 1
                    | Some n -> n + 1)
              | _ -> acc)
        in
        let conjs =
          Map.Poly.to_alist by_svar
          |> List.filter_map ~f:(fun (srt, k) ->
                 if k < 2 then None
                 else
                   let qs =
                     List.init k ~f:(fun _ -> Ident.mk_fresh_tvar ())
                   in
                   let neqs =
                     List.concat_mapi qs ~f:(fun i qi ->
                         List.filteri qs ~f:(fun j _ -> j > i)
                         |> List.map ~f:(fun qj ->
                                Logic.BoolTerm.neq_of srt
                                  (Logic.Term.mk_var qi)
                                  (Logic.Term.mk_var qj)))
                   in
                   Some
                     (Logic.BoolTerm.exists
                        (List.map qs ~f:(fun q -> (q, srt)))
                        (Logic.BoolTerm.and_of neqs)))
        in
        if List.is_empty conjs then None
        else (
          Common.PhaseTime.event "synthesis/svar-carrier-witness";
          Some (Logic.BoolTerm.and_of conjs))
    in
    let witness () =
      match (witness (), carrier_witness ()) with
      | None, None -> None
      | Some w, None | None, Some w -> Some w
      | Some w1, Some w2 -> Some (Logic.BoolTerm.and_of [ w1; w2 ])
    in
    let with_witnesses quantified =
      match witness () with
      | None -> quantified
      | Some w -> Logic.BoolTerm.and_of [ w; quantified ]
    in
    (* The shared-parameter reading ([SharedParams.constraint_of]; its
       contract: the result implies the clause at every value of the shared
       parameters under the guard, is implied by the per-atom reading below,
       and quantifies no sequence).  A parameter outside the shared set is read
       exactly as the strategy below reads it.  [InstRand] is not covered: it
       conjoins several instances of the whole clause, and which of them a
       shared variable should range over is a question it does not answer. *)
    let shared =
      if not config.parametric.symbolic_shared_params then None
      else
        match config.pex_strategy with
        | InstRand _ -> None
        | (Quantify | InstDefault) as strategy -> (
            match
              try
                SharedParams.analyse
                  ~arity_of:(fun pvar ->
                    Option.map ~f:Logic.Sort.arity_of
                    @@ Map.Poly.find
                         (PCSP.Problem.senv_of APCSP.problem)
                         (Ident.pvar_to_tvar pvar))
                  clause
              with exn_ when not (Common.Timer.is_async exn_) -> None
            with
            | None -> None
            | Some analysis ->
                let ground key data =
                  match (strategy, data) with
                  | Quantify, _ -> None
                  | _, (Logic.DatatypeTerm.SUS _ | Logic.Sort.SVar _) -> None
                  | _, _ when Hash_set.mem exact_step_indices key -> None
                  | _, _ -> Some (Logic.ExtTerm.mk_dummy data)
                in
                (* a failure on the new path declines to the old one rather
                   than ending the run; a timeout is let through *)
                let result =
                  try
                    CgenProfile.time 12 @@ fun () ->
                    SharedParams.constraint_of ~subst:cgen_subst
                      ~temp_param_senv ~ground
                      ~atom_constr:(fun ~symbolic polarity atom ->
                        cgen_from_exatom ~symbolic vs template_map
                          qualifiers_map unknowns param_senv temp_param_senv
                          polarity atom)
                      ~atom_slot:(fun ~symbolic polarity atom ->
                        let term, entry =
                          cgen_from_exatom_entry ~symbolic vs template_map
                            qualifiers_map unknowns param_senv temp_param_senv
                            polarity atom
                        in
                        (term, Option.map entry ~f:(fun e -> e.shared_slot)))
                      analysis clause
                  with exn_ when not (Common.Timer.is_async exn_) -> None
                in
                Debug.print
                @@ lazy
                     (sprintf "[shared params] %s: %s"
                        (if Option.is_some result then
                           (* how many atoms the exact reading covers, which
                              is what bounds its cost; the clause printed
                              after it lists every atom *)
                           sprintf "exact, %d of %d atoms"
                             (Set.length analysis.SharedParams.symbolic)
                             (Set.length clause.ExClause.positive
                             + Set.length clause.ExClause.negative)
                         else "declined, per-atom reading kept")
                        (ExClause.str_of clause));
                result)
    in
    match shared with
    | Some constr -> Whole (with_witnesses constr)
    | None -> (
    let terms = Lazy.force terms in
    (* the names the terms mention, each bound by one more disjunct and one
       more universal ([HoleNaming]: the result is equivalent to the
       constraint with the hole bodies written out) *)
    let terms, name_params =
      match !hole_naming with
      | Some table when naming ->
          let guards = HoleNaming.guards table terms in
          (* a guard is a memo entry like an atom's, so that its share of the
             constraint is converted once per call however many clauses
             mention the name *)
          let gentries =
            List.map guards ~f:(fun ((n, _) as g) ->
                Hashtbl.find_or_add guard_entries n ~default:(fun () ->
                    {
                      term = HoleNaming.guard g;
                      shares = [];
                      shared_slot = SharedParams.new_slot ();
                    }))
          in
          entries := !entries @ gentries;
          ( terms @ List.map gentries ~f:(fun e -> e.term),
            List.map guards ~f:(fun (n, (sort, _)) -> (n, sort)) )
      | _ -> (terms, [])
    in
    if
      Lazy.force SharingCensus.on
      && Set.exists
           (Set.union clause.ExClause.positive clause.ExClause.negative)
           ~f:holds_exact_step_index
    then
      SharingCensus.run_logic
        ~label:(sprintf "terms (%d names)" (List.length name_params))
        (Logic.BoolTerm.or_of terms);
    let disj ~sub =
      Disj
        {
          params = Map.Poly.to_alist param_senv @ name_params;
          sub;
          terms;
          entries = !entries;
          witness;
        }
    in
    match config.pex_strategy with
    | Quantify -> disj ~sub:None
    | InstRand num ->
        let phi = Logic.BoolTerm.or_of terms in
        assert (num > 0);
        Whole
          (if Map.Poly.is_empty param_senv then phi
        else
          let open Ast.Logic in
          BoolTerm.forall (Map.Poly.to_alist param_senv)
          @@ BoolTerm.and_of
          @@ List.init num ~f:(fun k ->
              let sub =
                Map.Poly.mapi param_senv ~f:(fun ~key ~data ->
                    if Hash_set.mem exact_step_indices key then Term.mk_var key
                    else if k = 0 then ExtTerm.mk_dummy data
                    else
                      match data with
                      | IntTerm.SInt ->
                          ExtTerm.mk_int (Z.of_int @@ Integer.rand_int ())
                      | BoolTerm.SBool -> BoolTerm.mk_bool @@ Random.bool ()
                      | _ (*ToDo*) -> ExtTerm.mk_dummy data)
              in
              Term.subst sub phi))
    | InstDefault ->
        (* A COUNT, NOT A CHANGE: whether the default point this branch grounds
           the parameters at falsifies a guard of the example.  Where it does,
           the atom's disjunct is [not false \/ ...] and the whole example says
           nothing to the synthesis query -- a counterexample generalised into
           a region that excludes the default point teaches the synthesizer
           nothing, so the same candidate can come back.  Counted only when the
           phase-time account is on. *)
        if !Common.PhaseTime.on && not (Map.Poly.is_empty param_senv) then begin
          let ground =
            Map.Poly.filter_mapi (ExClause.params_of clause)
              ~f:(fun ~key ~data ->
                if
                  Sort.is_svar data || T_dt.is_sus data
                  || Hash_set.mem exact_step_indices key
                then None
                else Some (Term.mk_dummy data))
          in
          let atoms =
            Set.to_list
              (Set.union clause.ExClause.positive clause.ExClause.negative)
          in
          let guards =
            List.filter_map atoms ~f:(fun atm ->
                let _, cond, _ = ExAtom.to_old_formula_and_cond atm in
                if Formula.is_true cond then None else Some cond)
          in
          let vacuous =
            List.exists guards ~f:(fun cond ->
                try
                  Formula.is_false
                    (Evaluator.simplify (Formula.subst ground cond))
                with exn_ when not (Common.Timer.is_async exn_) -> false)
          in
          Common.PhaseTime.event_here ~in_copy:false
            (if List.is_empty guards then "pex-default-unguarded"
             else if vacuous then "pex-default-guard-false"
             else "pex-default-guard-not-false")
        end;
        let sub =
          Map.Poly.mapi param_senv ~f:(fun ~key ~data ->
              match data with
              | Logic.DatatypeTerm.SUS _ | Logic.Sort.SVar _ ->
                  (* a parameter of an uninterpreted sort or of a sort variable
                     stays a variable, distinct from the others *)
                  Logic.Term.mk_var key
              (* so does a cell index of an exact step expansion: grounding it
                 would ask the head's universal at one index *)
              | _ when Hash_set.mem exact_step_indices key -> Logic.Term.mk_var key
              | _ -> Logic.ExtTerm.mk_dummy data)
        in
        disj ~sub:(if Map.Poly.is_empty sub then None else Some sub))

  (* An example clause's constraint as a term, whole.  UNCALLED: its one
     caller, [constr_of_pex_hinted], takes the parts apart to assemble the
     conversion; kept because it states what that conversion is of. *)
  let[@warning "-32"] cgen_from_pex vs template_map qualifiers_map unknowns
      temp_param_senv clause =
    term_of_pex_parts
    @@ cgen_from_pex_parts vs template_map qualifiers_map unknowns
         temp_param_senv clause

  (* [Config.open_term_free_point]'s point: [Some (d, a)] with [a] the
     clause with each integer parameter at [1], each real one at [1.0] and
     each datatype one at the first constructor with fields (its fields at
     their defaults), and [d] the same parameters at the default point
     [InstDefault] takes; the other parameters stay as they are and are
     read by the strategy as before.  [None] when no parameter is of those
     sorts or the strategy is not [InstDefault].  A cell index of an exact
     step expansion is never grounded, as in the strategy.

     Contract: [a] and [d] are instances of [clause] (a parameter replaced
     by a closed term of its sort), so each is a consequence of it.  The
     values are fixed, not drawn, so the choice is deterministic: [1] is
     the least integer at which a division or a remainder by the
     parameter is defined, and a constructor with fields is the least
     change at which a selector of that constructor is defined. *)
  let open_term_free_point clause =
    match config.pex_strategy with
    | Quantify | InstRand _ -> None
    | InstDefault ->
        let alternative = function
          | T_int.SInt -> Some (T_int.one ())
          | T_real.SReal -> Some (T_real.rone ())
          | T_dt.SDT dt when Datatype.is_dt dt -> (
              match
                List.find (Datatype.conses_of dt) ~f:(fun cons ->
                    not (List.is_empty (Datatype.sels_of_cons cons)))
              with
              | None -> None
              | Some cons -> (
                  try
                    Some
                      (T_dt.mk_cons dt
                         (Datatype.name_of_cons cons)
                         (List.map (Datatype.sorts_of_cons dt cons)
                            ~f:T_dt.mk_dummy))
                  with exn_ when not (Common.Timer.is_async exn_) -> None))
          | _ -> None
        in
        let alt, default =
          Map.Poly.fold (ExClause.params_of clause)
            ~init:(Map.Poly.empty, Map.Poly.empty)
            ~f:(fun ~key ~data (alt, default) ->
              if Hash_set.mem exact_step_indices key then (alt, default)
              else
                match alternative data with
                | None -> (alt, default)
                | Some t ->
                    ( Map.Poly.set alt ~key ~data:t,
                      Map.Poly.set default ~key ~data:(Term.mk_dummy data) ))
        in
        if Map.Poly.is_empty alt then None
        else Some (ExClause.subst default clause, ExClause.subst alt clause)

  (* An example clause's constraint as the synthesis query receives it:
     [cgen_from_pex]'s term, converted and simplified, with every ground term
     the theory leaves open bound universally ([SharedParams.close_open_terms],
     which states the soundness argument).  Such a term reaches the query
     wherever a qualifier is kept symbolic over an atom's arguments -- the
     sort-variable, exact-head, exact-step and shared-parameter readings --
     and one of those arguments is a literal or a parameter the default
     strategy grounded (an integer at [0], a sequence at the empty sequence, a
     datatype at its base constructor): a qualifier [nth x 0 = 7] at an empty
     sequence, [y mod x = 0] at [x = 0], [hd x >= 0] at [nil].  Left ground,
     its value is the solver's choice, so the query accepted a candidate that
     fails the example in some model.  The binding runs here, after the
     conversion and the simplification the query always had, because the term
     is not ground until the qualifier is applied to the atom's arguments and
     the result simplified.  It is the identity on a constraint with no such
     term, and draws no fresh name, so it changes nothing elsewhere.

     The second component is [true] only when the constraint provably
     mentions neither a variable of string sort nor a string constant (see
     [DisjunctionAssembly]); [false] says nothing.

     Where the clause's term is a disjunction of memoised atom terms under
     binders ([Disj]), the conversion and simplification are assembled from
     each atom's share ([DisjunctionAssembly.assemble]), which is the same
     formula; the shares are computed once per call and reused by every clause
     the atom occurs in.  When a witness conjunct is added, the witness is
     decided before the quantified formula is built rather than after, which
     can only move fresh names. *)
  let constr_of_pex_hinted vs template_map qualifiers_map unknowns
      temp_param_senv clause =
    let convert term =
      Evaluator.simplify
      @@ Logic.ExtTerm.to_old_fml Map.Poly.empty temp_param_senv term
    in
    let convert term = CgenProfile.time 4 (fun () -> convert term) in
    let build clause =
    let phi, string_free =
      match
        CgenProfile.time 1 (fun () ->
          let parts = cgen_from_pex_parts vs template_map qualifiers_map unknowns
            temp_param_senv clause in
          (match parts with Disj { terms; _ } -> ignore (terms : Logic.term list) | _ -> ());
          parts)
      with
      | Disj { params; sub; terms; entries; witness }
        when DisjunctionAssembly.applicable terms -> (
          match CgenProfile.time 2 witness with
          | Some w ->
              ( convert
                @@ Logic.BoolTerm.and_of
                     [ w; quantified_of_disj ~params ~sub terms ],
                false )
          | None -> (
              match
                Option.all
                @@ List.map terms ~f:(fun t ->
                       List.find entries ~f:(fun e -> phys_equal e.term t))
              with
              | None -> (convert @@ quantified_of_disj ~params ~sub terms, false)
              | Some es ->
                  CgenProfile.time 3 (fun () ->
                  DisjunctionAssembly.assemble ~params
                  @@ List.map es
                       ~f:(share_of_entry ~temp_param_senv ~params ~sub))))
      | parts -> (convert @@ term_of_pex_parts parts, false)
    in
    (* an integer quantifier of the example's guard whose range two numerals
       bound is replaced by its instances ([Ast.RangePin.expand_ground], an
       equivalence in every model), before the open terms are bound: an
       instance can make a read at the bound index ground, which is then bound
       like any other, where the read under its binder made the binding
       decline for the whole constraint *)
    let phi =
      match config.ground_range_expansion with
      | None -> phi
      | Some max_width ->
          let n = Formula.number_of_quantifiers phi in
          if n = 0 then phi
          else
            let phi' = Ast.RangePin.expand_ground ~max_width phi in
            if Formula.number_of_quantifiers phi' < n then
              Common.PhaseTime.event "synthesis-range-expansion";
            phi'
    in
    (phi, string_free)
    in
    let phi, string_free = build clause in
    (* [Config.open_term_free_point]: the clause at another point when the
       default point makes a term the theory leaves open.  Any point of a
       parametric example is a consequence of it, so the instance's constraint
       is implied by the example's and a solution of the problem satisfies it;
       the clause key the caller tracks stays [clause], and a core holding the
       instance is a core of [clause] for the same reason.  Taken only when
       the instance has no open term (otherwise the default point's
       universal, the exact reading there, is kept) and when it makes no more
       atoms vacuous than the default point does, so the instance constrains
       at least as many atoms; with the counterexample's other values fixed, a
       parameter is a variable the model left don't-care, so every point
       satisfying the guards is a point at which the candidate fails the
       clause and the instance still excludes it. *)
    let phi, string_free =
      if
        (not config.open_term_free_point)
        || not (SharedParams.formula_has_open phi)
      then (phi, string_free)
      else
        match open_term_free_point clause with
        | None ->
            Common.PhaseTime.event "synthesis/open-term-point/no-parameter";
            (phi, string_free)
        | Some (default_instance, instance) ->
            let vacuous c =
              Set.count
                (Set.union c.ExClause.positive c.ExClause.negative)
                ~f:ExAtom.guard_is_false
            in
            if vacuous instance > vacuous default_instance then (
              Common.PhaseTime.event "synthesis/open-term-point/vacuous";
              (phi, string_free))
            else
              let phi2, string_free2 = build instance in
              if SharedParams.formula_has_open phi2 then (
                Common.PhaseTime.event "synthesis/open-term-point/still-open";
                (phi, string_free))
              else (
                Common.PhaseTime.event "synthesis/open-term-point/rechosen";
                Debug.print
                @@ lazy
                     (sprintf "[open-term point] %s read at %s"
                        (ExClause.str_of clause) (ExClause.str_of instance));
                (phi2, string_free2))
    in
    let phi' = CgenProfile.time 5 (fun () -> SharedParams.close_open_terms ~temp_param_senv phi) in
    if not (phys_equal phi' phi) then
      Debug.print
      @@ lazy
           (sprintf "[open terms] bound in the constraint of %s"
              (ExClause.str_of clause));
    (phi', string_free && phys_equal phi' phi)

  let constr_of_pex vs template_map qualifiers_map unknowns temp_param_senv
      clause =
    fst
    @@ constr_of_pex_hinted vs template_map qualifiers_map unknowns
         temp_param_senv clause

  (* for SMT Solver *)

  (* the datatypes [APCSP.problem] mentions, computed once, eagerly (the
     default instance below is created when this module is applied, so
     nothing is saved by delaying it, and a value needs no guard against two
     domains forcing it at once): every solver context this module creates
     declares them *)
  let problem_datatypes_used = PCSP.Problem.datatypes_used APCSP.problem

  (* [config.synthesis_relevancy] where the problem's shape is one it helps,
     [None] (Z3's default level) elsewhere; read once, so every solver this
     module creates is asked at one level from its first check to its last,
     which [Z3interface.add_relevancy_param] requires.
     Contract: the level never changes which questions are satisfiable, only
     which model comes back and how fast; so this choice changes no answer
     of a decided query, only the run's trajectory.
     Why the shape: with the filter off, an unconstrained qualifier key is
     set by the search instead of being left at its default, so a candidate
     can carry every qualifier the examples allow.  On a floating-point
     unknown each extra literal is bit-blasted again by every validation
     check (on one input the candidates grew from at most five literals to
     up to twelve, and its validation checks took 113 s instead of 24 s); a
     bit-vector literal is bit-blasted the same way.  On unknowns over the
     reals, and on real-valued unknowns -- the nullary real parameters of a
     template a caller fixed itself, as the quantitative fixpoint solver
     does -- the template coefficients are real and the synthesis queries
     themselves slowed (one input: the slowest query 0.2 s -> 5.2 s, and
     the answer within 120 s lost on most runs).  The gains the option was
     built for are on integer, Boolean, array and datatype unknowns, so the
     filter is turned off there only.
     An unknown with an argument or result whose sort mentions a sort
     variable keeps Z3's default too: its examples are parametric over
     uninterpreted carriers, so the synthesis query binds those carriers'
     elements under quantifiers, and with the filter off the incremental
     synthesis solver answered such queries "timeout" or "unknown
     (incomplete quantifiers)" after 10-30 s where the default level answered
     every query of the run in under half a second; each undecided query
     counts as a failed template search, so the synthesizer kept widening
     templates and learning qualifiers (one input: a synthesis call open
     after 160-290 s with 30 checks and 29 qualifier-learning rounds, against
     16-21 s over four calls at the default level, in every run of three).
     The same query text, asked of a fresh solver, was decided at both
     levels in about a second, so it is the solver's accumulated state that
     the filter-off level mishandles, and only the level can be chosen before
     the first check.  Over the generated Rust-verification inputs (862 run,
     most of them declaring sort variables) the default level answered seven
     inputs the filter-off level did not in one run each -- two of those
     where this gate applies 3 of 3 against 0 of 3 in repeats -- and lost
     none in repeats. *)
  let synthesis_relevancy_of_problem =
    match config.synthesis_relevancy with
    | None -> None
    | Some _ as level ->
        let costly_arg s =
          match Logic.ExtTerm.to_old_sort s with
          | T_real.SReal | T_fp.SFP _ | T_bv.SBV _ -> true
          | _ -> false
          | exception exn_ when not (Common.Timer.is_async exn_) -> false
        in
        let polymorphic_arg s =
          match Logic.ExtTerm.svs_of_sort s with
          | svs -> not (Set.is_empty svs)
          | exception exn_ when not (Common.Timer.is_async exn_) -> false
        in
        let senv = PCSP.Problem.senv_of APCSP.problem in
        if
          Map.Poly.exists senv ~f:(fun sort ->
              let args, ret = Logic.Sort.args_ret_of sort in
              List.exists (ret :: args) ~f:costly_arg)
        then None
        else if
          Map.Poly.exists senv ~f:(fun sort ->
              let args, ret = Logic.Sort.args_ret_of sort in
              List.exists (ret :: args) ~f:polymorphic_arg)
        then (
          Common.PhaseTime.event "synthesis/relevancy-default-kept-polymorphic";
          None)
        else level

  (* The Boolean alternation depth of the current templates
     ([templates_bool_depth]), set at each template rebuild before the
     synthesis solvers are renewed, so that each new solver's level is chosen
     from the templates it will be asked about. *)
  let template_bool_depth = ref 0 (* global-ok: one per [Make] instance *)

  (* Experimental, off unless [COAR_RELEV_MAX_DEPTH=k]: keep Z3's default
     level for a solver created while the templates' alternation depth is
     above [k]. *)
  let relevancy_max_depth =
    Option.bind (Sys.getenv "COAR_RELEV_MAX_DEPTH") ~f:Int.of_string_opt

  (* the level of a synthesis solver created now *)
  let synthesis_relevancy_now () =
    match synthesis_relevancy_of_problem with
    | None -> None
    | Some _ as level -> (
        match relevancy_max_depth with
        | Some k when !template_bool_depth > k ->
            Common.PhaseTime.event "synthesis/relevancy-default-kept-deep";
            None
        | _ -> level)

  let create_smt_instance ?(ucore = true) ?(collect = true) () =
    (* Qualifier searches and template rebuilds drop whole native contexts.
       Their native heaps do not drive OCaml's collector, so a fast failing
       search can exhaust the resident cap before those contexts are reclaimed.
       Collect before creating the next one once the native part of the
       resident set (the OCaml heap excluded) has grown enough for dropped
       contexts to matter: a collection before every one
       made forced collections a third to a half of a short run's wall clock.
       Live instances remain reachable.  [collect:false]: the caller collects
       itself once the context it replaces is unreachable
       ([renew_all_smt_instances]); collected here, that context would still
       be live. *)
    if collect then Z3Smt.Z3interface.full_major_if_resident_grew ();
    let ctx =
      Common.PhaseTime.with_phase "new-context" (fun () ->
          Z3.mk_context
            (("model", "true")
            :: (if ucore then [ ("unsat_core", "true") ] else [])))
    in
    let solver =
      Z3.Solver.mk_solver ctx None
      (*dummy*)
    in
    (* the problem's datatypes, those it mentions and those of the global
       function environment, and no other: the context declares that function
       environment below and converts template constraints against this
       environment without refreshing it, a problem built by a solver carries
       no datatype environment of its own, and a datatype declared but unused
       still changes the context the search runs in *)
    let z3dtenv =
      Z3Smt.Z3interface.z3_dtenv_of_problem_dtenv ctx
        ~used:problem_datatypes_used
      @@ PCSP.Problem.dtenv_of APCSP.problem
    in
    (* every defined function up front, or, under
       [declare_reached_functions_only], none: [declare_reached_in] then
       declares what each batch of formulas reaches before it is converted *)
    let z3fenv =
      Z3Smt.Z3interface.z3_fenv_of ~id ctx [] []
        (if Z3Smt.Z3interface.reached_functions_only () then Map.Poly.empty
         else LogicOld.get_fenv ())
        z3dtenv
    in
    let smt_timeout = config.smt_timeout in
    {
      ctx;
      solver;
      z3dtenv;
      z3fenv;
      smt_timeout;
      has_param_bounds = false;
      core_tracking = Z3Smt.Z3interface.create_core_tracking_state ();
      tracked_labels = ref [];
      open_universals = Hashtbl.create (module String);
      pin_values = Hashtbl.Poly.create ();
      pin_users = Hashtbl.create (module String);
      relevancy = synthesis_relevancy_now ();
      arith_solver = config.synthesis_arith_solver;
      timed_out_since_renew = false;
    }

  (* Declares in [inst]'s context the defined functions [phis] reach that it
     does not hold yet.  A no-op with [declare_reached_functions_only] off,
     since the instance then holds every function from its creation.  Must
     run before any of [phis] is converted into [inst]'s context: a function
     applied but not declared is converted as an uninterpreted symbol. *)
  let declare_reached_in (inst : smt_solver_instance) phis =
    if Z3Smt.Z3interface.reached_functions_only () then
      inst.z3fenv <-
        Z3Smt.Z3interface.declare_reached ~id inst.ctx inst.z3fenv
          (LogicOld.get_fenv ()) inst.z3dtenv phis

  let default_smt_instance = create_smt_instance ()

  let partial_sol_smt_instance =
    Map.Poly.map ~f:(fun _ -> create_smt_instance ())
    @@ PCSP.Problem.partial_sol_targets_of APCSP.problem

  let partial_sol_checking_smt_instance =
    Map.Poly.map ~f:(fun _ -> create_smt_instance ())
    @@ PCSP.Problem.partial_sol_targets_of APCSP.problem

  (* Does this solver still need the template-parameter bounds?  Answers once
     per solver and remembers, so the caller can write
     [~add_param_cnstrs:(take_param_cnstrs inst)] wherever it hands constraints
     to [csolve].  The instance is the right place to ask: the bounds constrain
     the parameters that solver's accumulated queries share, and a solver built
     fresh for one query needs them as much as the reused one does -- which the
     module counter this replaces could not express, since it is non-zero
     whenever the loop has iterated. *)
  let take_param_cnstrs instance =
    let needed = not instance.has_param_bounds in
    instance.has_param_bounds <- true;
    needed

  (* The unsat-core searches build a solver for one query and drop it, so it
     needs the template-parameter bounds every time -- which is exactly what the
     module counter could not say, being non-zero whenever the loop had
     iterated.  Naming the two together keeps them from drifting apart again. *)
  (* The arithmetic core of such a solver is the one the default synthesis
     solver holds now ([synthesis_arith_solver_after_timeout]): the searches
     ask the template question of an unsat answer again on fewer examples or
     other templates, so when the default solver was renewed with the other
     core because the question timed out under the chosen one, these
     questions are asked under the core that decided it.  Exact for the same
     reason as the switch: both cores decide linear arithmetic.  Why: on one
     termination input, once the switched solver had decided the question
     that timed out, the five learning searches that followed ran out of
     their budgets under the chosen core (about 230 s of a 300 s run) at a
     minor-heap size where the run never answered; with this rule it answered
     in 53-69 s in five of five runs. *)
  let fresh_ucore_instance ~ucore () =
    let inst = create_smt_instance ~ucore () in
    if
      not
        (Option.equal Int.equal inst.arith_solver
           default_smt_instance.arith_solver)
    then
      Common.PhaseTime.event "synthesis/arith-solver-after-timeout/ucore-follows";
    inst.arith_solver <- default_smt_instance.arith_solver;
    inst

  (* superseded by [has_param_bounds] on the instance itself; kept because the
     reset path still clears it and nothing else reads it *)
  let partial_sol_instances_with_bounds : Ident.tvar Hash_set.t =
    Hash_set.Poly.create ()

  (* Not a reset: this builds a whole new [Z3.mk_context] with its datatype and
     function environments, about 10 ms a time, and hands the fields over.  The
     cost is what a caller has to judge, which is why the name says "renew" --
     read as "reset", it made an optimisation look worth planning that is worth
     3.7 s over 51 benchmarks. *)
  let synthesis_timeout_cap =
    SynthesisBudget.cap_of ~configured:config.smt_timeout
      ~max_timeout:config.max_synthesis_timeout

  (* The budget the renewed instance starts with: the configured one, except
     that a rebuild caused only by a synthesis timeout keeps the instance's
     current (doubled, capped by [max_synthesis_timeout]) budget.  It must:
     a timeout labels every predicate [TimeOut], which every template module
     ignores, so that rebuild regenerates the same templates over the same
     examples, and putting the configured budget back would ask the same
     query again at the budget it has just run out of -- the doubling set at
     the timeout would never be read.  Any other rebuild (a changed shape,
     new qualifiers, new examples) returns to [smt_timeout]. *)
  (* The level of a renewed synthesis solver ([synthesis_relevancy_after_timeout]).
     [chosen] is the level a solver created now gets, [current] the level of
     the solver being replaced, [timed_out] whether that solver's own check
     ran out of its budget since it was created.  Returns [chosen] except on
     a timeout-only rebuild of a solver that timed out, where the level
     alternates between [chosen] and the configured other level.  Assumes
     nothing of the arguments; guarantees the result is [chosen] or the
     configured other level, and [chosen] whenever the option is [None] or
     [chosen] is [None] (the problem's shape kept Z3's default). *)
  let relevancy_on_renew ~reason ~timed_out ~chosen ~current =
    match (config.synthesis_relevancy_after_timeout, chosen, reason) with
    | Some alt, Some level, SynthesisBudget.Timeout_only
      when timed_out && alt <> level ->
        if Option.equal Int.equal current chosen then (
          Common.PhaseTime.event "synthesis/relevancy-after-timeout/alternate";
          Some alt)
        else (
          Common.PhaseTime.event "synthesis/relevancy-after-timeout/back";
          chosen)
    | _ -> chosen

  (* The arithmetic core of a renewed synthesis solver
     ([synthesis_arith_solver_after_timeout]), in the shape of
     [relevancy_on_renew]: [chosen] is the core a solver created now gets,
     [current] that of the solver being replaced, [timed_out] whether that
     solver's own check ran out of its budget since it was created, and
     [hold] whether this rebuild is the one at which the relevancy
     alternation moves that solver to its other level.  Returns [chosen]
     except on a timeout-only rebuild of a solver that timed out, where the
     core is kept ([current]) if [hold] and alternates between [chosen] and
     the configured other one otherwise: where the relevancy alternation acts,
     the four combinations are tried in turn -- chosen level and core, other
     level, chosen level with the other core, other level and core -- so a
     question the other level decides under the chosen core is asked as
     before, and the core changes only once both levels have run out under
     it.  Assumes nothing of the arguments; guarantees the result is
     [chosen], [current] or the configured other core, and [chosen] whenever
     the option or [chosen] is [None]. *)
  let arith_solver_on_renew ~reason ~timed_out ~hold ~chosen ~current =
    match (config.synthesis_arith_solver_after_timeout, chosen, reason) with
    | Some alt, Some core, SynthesisBudget.Timeout_only
      when timed_out && alt <> core ->
        if hold then current
        else if Option.equal Int.equal current chosen then (
          Common.PhaseTime.event "synthesis/arith-solver-after-timeout/alternate";
          Some alt)
        else (
          Common.PhaseTime.event "synthesis/arith-solver-after-timeout/back";
          chosen)
    | _ -> chosen

  let renew_smt_instance ~reason instance =
    if config.reset_replaced_solver then
      Common.PhaseTime.with_phase "reset-replaced-solver" (fun () ->
          Z3.Solver.reset instance.solver);
    let instance' = create_smt_instance ~collect:false () in
    instance.ctx <- instance'.ctx;
    instance.solver <- instance'.solver;
    instance.z3dtenv <- instance'.z3dtenv;
    instance.z3fenv <- instance'.z3fenv;
    instance.smt_timeout <-
      SynthesisBudget.on_rebuild
        ~keep:true ~configured:instance'.smt_timeout ~cap:synthesis_timeout_cap
        ~current:instance.smt_timeout reason;
    instance.has_param_bounds <- instance'.has_param_bounds;
    instance.core_tracking <- instance'.core_tracking;
    instance.tracked_labels := [];
    Hashtbl.clear instance.open_universals;
    Hashtbl.clear instance.pin_values;
    Hashtbl.clear instance.pin_users;
    let relevancy' =
      relevancy_on_renew ~reason ~timed_out:instance.timed_out_since_renew
        ~chosen:instance'.relevancy ~current:instance.relevancy
    in
    (* the relevancy alternation moves this solver to its other level now *)
    let hold =
      Option.equal Int.equal instance.relevancy instance'.relevancy
      && not (Option.equal Int.equal relevancy' instance'.relevancy)
    in
    instance.relevancy <- relevancy';
    instance.arith_solver <-
      arith_solver_on_renew ~reason ~timed_out:instance.timed_out_since_renew
        ~hold ~chosen:instance'.arith_solver ~current:instance.arith_solver;
    instance.timed_out_since_renew <- false

  (* The collection the new contexts would have made on creation is made
     after they have replaced the old ones, when nothing here holds the old
     ones any more, with the freed C heap pages returned to the system.  Made
     before, it ran while each instance still held the context it was about
     to drop, so a context that a synthesis query out of its budget had grown
     by 3-4 GB stayed resident through the next query: on a Thrust input whose
     queries ran out of 32 s and 64 s budgets the resident set after a renewal
     was 3.3-4.0 GB, and the next query's growth reached a 6 GB cap.  The
     questions asked are the same; only when memory is released changes. *)
  (* how many constraint generations of the synthesis loop's main question
     have been handed to [default_smt_instance] since its solver was last
     renewed; read by the timeout-only reuse ([timeout_reuse_store]), which
     starts its store at the first and adds the later ones to it *)
  let default_cgens_since_renew = ref 0 (* global-ok: one functor application per solve *)

  let renew_all_smt_instances ~reason () =
    default_cgens_since_renew := 0;
    renew_smt_instance ~reason default_smt_instance;
    Map.Poly.iter partial_sol_smt_instance ~f:(renew_smt_instance ~reason);
    Hash_set.clear partial_sol_instances_with_bounds;
    Z3Smt.Z3interface.full_major_if_resident_grew ~trim:true ()

  (* Set just before a timeout-only failure recurses into a template rebuild,
     read and cleared by that rebuild; cleared at every [synthesize] call, whose
     examples may be new. *)
  let rebuild_after_timeout_only = ref false

  (* Whether the last [csolve] ended in the query's own timeout (Z3's
     [timeout] parameter, answered as [`Timeout]) rather than in [unknown]
     for another reason, which labels every predicate [TimeOut] too but does
     not raise the budget.  The process timer's [Timer.Timeout] never sets it:
     [csolve] re-raises that exception to its caller. *)
  let last_query_timed_out = ref false

  (* Whether the last [csolve] answered unsat: [UnsatCore] is also the
     answer to a timeout or an [unknown], with every predicate labelled
     [TimeOut]. *)
  let last_query_unsat = ref false (* global-ok: one functor application per solve, read right after the call that set it *)

  (* An answer that taught nothing but that the query ran out of time: no
     core, and every predicate labelled [TimeOut] alone. *)
  let timeout_only_labels ucores pvar_labels_map =
    Set.is_empty ucores
    && (not @@ Map.Poly.is_empty pvar_labels_map)
    && Map.Poly.for_all pvar_labels_map ~f:(fun labels ->
        Set.length labels = 1 && Set.mem labels TimeOut)

  (* for restart and templates/quals/terms update *)
  let iters_after_updated = ref 0
  let consecutive_failures = ref 0

  (* for unsat-core-based template update *)
  let ref_key_tvar_update_list_map = ref Map.Poly.empty

  (* for unsat-core-based qualifier learning *)
  let ref_key_clause_map = ref Map.Poly.empty

  (* the example clauses of the last relaxation
     [Config.synthesis_relaxed_core] found unsatisfiable: a later query
     holding them all asks that relaxation first.  Only the order of the
     relaxations depends on it, never an answer, so it is kept across
     template updates and samples (a relaxation that is no longer
     unsatisfiable costs one check and the search goes on as without it). *)
  let ref_relaxed_core_examples : ExClause.t list ref = ref [] (* global-ok: per functor instance; a stale value only reorders *)

  (* for incremental solving *)
  let prev_sample = ref Set.Poly.empty
  let prev_cand = ref Map.Poly.empty

  (* The last candidate handed to validation, including proposals that did not
     come from the ordinary template query.  Undecided rotation rejects this
     candidate; [prev_cand] remains the template-to-template progress state. *)
  let last_proposed_cand = (* global-ok: one functor application per solve *) ref Map.Poly.empty

  (* the template-parameter assignment the last satisfiable synthesis question
     returned, before it is read back into a candidate; what
     [rotate_undecided_tries] excludes *)
  let last_sat_model : ((Ident.tvar * Sort.t) * Term.t option) list ref = ref []

  (* the candidates validation rejected in a round that learnt nothing because
     clause questions were left undecided, newest first, at most 64 *)
  let undecided_rejected : Logic.cand_map list ref = ref []

  (* whether [false_probe_on_negative_examples] has fired; it fires at most
     once per run, so a probe whose counterexamples add no positive example
     cannot be proposed again and again *)
  let false_probe_done = ref false

  let ref_templates =
    ref (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)

  (* Everything [initialize_templates] builds for one template shape: the
     template parameters, the template of each predicate, the constraints on
     those parameters, and, per predicate, the qualifiers behind each hole with
     the truth-table column each qualifier occupies. *)
  type shaped_templates =
    (Ident.tvar, Logic.Sort.t) Map.Poly.t
    * ( Ident.tvar,
        Logic.Sort.t * (parameter_update_type * Logic.term) )
      Map.Poly.t
    * ( Ident.tvar,
        (bool * parameter_update_type * Logic.term) Set.Poly.t )
      Map.Poly.t
    * ( Ident.tvar,
        (Ident.tvar * (Ident.tvar * (int * sort_env_list * Formula.t)) list)
        list )
      Map.Poly.t

  (* One way of learning a qualifier from an unsat core: a shape to give the
     qualifier template, and how to read the solution of that template back as
     qualifiers.  These are the second level of the failure policy described
     above [synthesize]; [templates] holds the templates of that shape, built
     once per hypothesis-space update by [initialize_templates].

     [shape] is one entry per disjunct, giving that disjunct's number of affine
     atoms, so [\[1\]] is a single atom and [\[2; 2\]] two disjuncts of two.
     [eq_atom] makes those atoms affine equalities instead of inequalities, and
     is [false] in every strategy below -- a degree of freedom this level has
     and does not use.  [only_bools] restricts the atoms to boolean qualifiers.
     [learn_whole_formula] takes the template's solution as one disjunctive
     qualifier instead of taking its atoms separately.  [ask_for_core] asks the
     SMT solver for an unsat core when this shape fails, which only the last
     strategy does, because only the last one's failure is reported upwards:
     the labeling map it returns is what the third level grows the templates
     from, and a solver that was not asked for a core returns an empty one, so
     the templates stop growing and the search makes no further progress
     (measured: eighteen of 123 CHC benchmarks stopped answering when all five
     were built alike).

     The order below is the escalation within this level, and it is not an
     order of increasing expressive power: reading a shape as the formulas it
     can state, [\[1\]] is below [\[1; 1\]] is below [\[2; 2\]], while the
     eight-disjunct shape is above [\[1; 1\]] and incomparable with [\[2; 2\]].
     So which order is right here is a question nobody has measured, the same
     question the second and third levels pose between them. *)
  type qualifier_learning_strategy = {
    name : string;
    shape : int list;
    eq_atom : bool;
    only_bools : bool;
    learn_whole_formula : bool;
    ask_for_core : bool;
    mutable templates : shaped_templates;
    mutable summed_templates : shaped_templates option;
        (* for a strategy that asks for a core, when [templates] has atoms in
           the one-term (chain) form: the same templates with summed atoms,
           built from the same hypothesis spaces at the same time.  The core
           of an unsat answer is asked again of these
           ([learn_quals_from_ucore]) *)
  }

  let no_templates () : shaped_templates =
    (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)

  (* The largest number of alternations between conjunction and disjunction
     on a path from the root of a template body to an atom, negation pushed
     inward (an implication read as a disjunction, an if-then-else counted as
     one alternation); 0 for an atom, 1 for a flat conjunction or
     disjunction.  Reads the templates only. *)
  let templates_bool_depth ((_, templates, _, _) : shaped_templates) =
    let rec go ~pos last t =
      match t with
      | Logic.Bin (_, _, _, body, _) -> go ~pos last body
      | Logic.Let (_, _, def, body, _) ->
          max (go ~pos last def) (go ~pos last body)
      | _ -> (
          let h, args = Logic.Term.let_apps t in
          let step op =
            (if Stdlib.(last = Some op) then 0 else 1)
            + List.fold args ~init:0 ~f:(fun acc a ->
                  max acc (go ~pos (Some op) a))
          in
          match h with
          | Logic.Con (Logic.BoolTerm.And, _) -> step (if pos then `And else `Or)
          | Logic.Con (Logic.BoolTerm.Or, _) -> step (if pos then `Or else `And)
          | Logic.Con (Logic.BoolTerm.Imply, _) -> step (if pos then `Or else `And)
          | Logic.Con (Logic.BoolTerm.IfThenElse, _) -> step `Ite
          | Logic.Con (Logic.BoolTerm.Not, _) ->
              List.fold args ~init:0 ~f:(fun acc a ->
                  max acc (go ~pos:(not pos) last a))
          | _ -> 0)
    in
    Map.Poly.fold templates ~init:0 ~f:(fun ~key:_ ~data:(_, (_, t)) acc ->
        max acc (go ~pos:true None t))

  (* whether some template of the set has atoms in the one-term (chain) form,
     which its coefficient bound's label says *)
  let has_chain_atoms ((_, _, temp_param_cnstrs, _) : shaped_templates) =
    Map.Poly.exists temp_param_cnstrs ~f:(fun cnstrs ->
        Set.exists cnstrs ~f:(function
          | _, BoundOfSingleTermAtoms _, _ -> true
          | _ -> false))

  (* The five strategies, tried in this order: a single atom first, then the
     boolean disjunction, then wider conjunctions, and last the one shape whose
     failure is allowed to reach the third level. *)
  let qualifier_learning_strategies =
    [
      {
        name = "ucore1";
        shape = [ 1 ];
        eq_atom = false;
        only_bools = false;
        learn_whole_formula = false;
        ask_for_core = false;
        templates = no_templates ();
        summed_templates = None;
      };
      {
        name = "ucore2";
        shape = [ 1; 1; 1; 1; 1; 1; 1; 1 ] (*ToDo*);
        eq_atom = false;
        only_bools = true;
        (* the disjunction of boolean qualifiers is learned whole: taking its
           atoms would give back the qualifiers it was built from.  This is
           meant, not a switched-off alternative, and it is a field here so
           that it is visible at the list. *)
        learn_whole_formula = true;
        ask_for_core = false;
        templates = no_templates ();
        summed_templates = None;
      };
      {
        name = "ucore3";
        shape = [ 1; 1 ] (*ToDo*);
        eq_atom = false;
        only_bools = false;
        learn_whole_formula = false;
        ask_for_core = false;
        templates = no_templates ();
        summed_templates = None;
      };
      {
        name = "ucore4";
        shape = [ 2; 2 ] (*ToDo*);
        eq_atom = false;
        only_bools = false;
        learn_whole_formula = false;
        ask_for_core = false;
        templates = no_templates ();
        summed_templates = None;
      };
      {
        name = "ucore5";
        shape = [ 1; 1; 1; 1; 1; 1; 1; 1 ] (*ToDo*);
        eq_atom = false;
        only_bools = false;
        learn_whole_formula = false;
        ask_for_core = true;
        templates = no_templates ();
        summed_templates = None;
      };
    ]

  let init_incr () =
    Debug.print @@ lazy "incremental SMT solver initialized";
    iters_after_updated := 0;
    ref_key_tvar_update_list_map := Map.Poly.empty;
    ref_key_clause_map := Map.Poly.empty;
    prev_sample := Set.Poly.empty;
    prev_cand := Map.Poly.empty
  (*
  let initialize () =
    (* for SMT Solver *)
    renew_all_smt_instances ();
    init_incr ();
    (* for incremental solving *)
    ref_templates := no_templates ();
    List.iter qualifier_learning_strategies ~f:(fun strategy ->
        strategy.templates <- no_templates ())
    *)

  (* let sel_env = ref Map.Poly.empty *)

  type lc = { label : string; constr : string } [@@deriving to_yojson]
  type ucores = string list [@@deriving to_yojson]

  (* ------------------------------------------------------------------
     Index/value cells for array-sorted arguments.

     A hypothesis space built over a predicate's own parameters can name an
     array [a] but not a read [a[i]], because a read needs an index and the
     parameter list has none.  These functions add the index and the value as
     extra *columns*: the template's parameter list is extended by [2 * qpa]
     integers per array-sorted parameter, and an example atom is extended by
     as many concrete integers, sampled from the contents of the array the
     example actually carries.  A qualifier over those columns then says
     "the array holds v at i", and [cell_to_array] reads the learned
     candidate back as a formula over [select a i], which is what the
     solution has to be.

     Ported from an abandoned branch; nothing calls it unless
     [celled_examples] is set. *)

  (* The current number of index/value pairs per array.  It is a global
     because the template that generates the extra parameters and the example
     expansion that fills them have to agree on the count, and they are
     reached from different phases. *)
  let current_qpa = ref 1

  (* The same count PER PREDICATE, which is what the read-back needs.  The
     global above is written by every atom the expansion touches, including one
     whose predicate reaches no array and therefore reports zero; the next
     read-back then computed its arity with a count of zero, removed no cell
     binders, and the candidate reached the conversion with the cell columns
     still on it, which fails far from here with "failed to convert term".  A
     shared mutable holding a per-object quantity is the shape this tree has
     paid for before. *)
  let cells_per_pred : (Ident.tvar, int) Hashtbl.Poly.t = Hashtbl.Poly.create ()

  (* How many times the example expansion has written [current_qpa], so that
     the expansion cache can replay the last write on a hit: the global is read
     back as a fallback by [cell_to_array], and a cache hit that skipped the
     write would leave it holding whatever an unrelated atom set last. *)
  let current_qpa_writes = ref 0

  (* the trie reader of an example's array, and the paths it is keyed on: a
     configuration-free module so that a test can reach it *)
  include CellArray

  (* The one list of cell paths every consumer below agrees on, sequences
     included exactly when the configuration asks for them. *)
  let array_paths_of_sorts sorts =
    CellArray.array_paths_of_sorts ~sequences:config.cells.sequence_cells sorts

  (* whether a sequence's cells include the sentinel; the example side and the
     read-back both read this one value, so they cannot disagree *)
  let seq_sentinel = config.cells.sequence_cells && config.cells.sequence_sentinel_cell

  (* The CEGIS round the current synthesis call serves, set on entry to
     [synthesize]; read only by the growing range of a varying array. *)
  let current_round = ref 0

  (* An example atom split into the ground application the cell machinery
     works on and the wrapper that puts its parameters back, with those
     parameters' names.  An atom whose parameters survived instantiation is
     not refused on the ground that the cells read concrete arrays: the
     parameters that survive are exactly those of a quantified sort, so such a
     refusal would exclude every input whose array is a trait predicate over
     one.  A cell at a parameter is as concrete as the example is: the
     example means "for every instantiation of its parameters" and so does the
     celled one, which is why they are carried across rather than fixed. *)
  let split_atom (atom : ExAtom.t) :
      ExAtom.t * (ExAtom.t -> ExAtom.t) * Logic.sort_env_map =
    CellArray.split_example_atom
      ~keep_instance_guards:config.cells.keep_instance_guards atom

  (* The arrays an example atom carries, by argument position. *)
  let celled_example ~params (atom : ExAtom.t) =
    match atom with
    | ExAtom.PApp ((_, sorts), args) ->
        assert (List.length sorts = List.length args);
        (* The paths are already filtered to the arrays a cell can be built
           for -- integer-indexed, and holding something other than an array or
           a function -- so there is nothing to refuse here.  Refusing here is
           what an earlier version did, and it was wrong in a way worth
           remembering: an atom may carry a cellable array BESIDE one that is
           not, and one input does exactly that (a data array over a quantified
           sort, next to a trait predicate encoded as an array indexed by that
           sort).  A refusal is about the atom; the property is about one
           array. *)
        List.mapi (array_paths_of_sorts sorts) ~f:(fun k path ->
            ( k,
              eval_path ~sentinel:seq_sentinel ~params path @@ array_of_path path
              @@ List.nth_exn args path.CellQual.param ))
    (* a pure literal carries no arguments and so no arrays *)
    | _ -> []

  (* The indices worth offering at an INTEGER level, taken from the array
     itself: every index it stores, its two neighbours, and a small prefix.

     The neighbours are not arbitrary -- a region holding the array's default
     value is indistinguishable from the inside and distinguishable only at a
     boundary, so an offer set of stored indices alone can miss the very cell
     that refutes an example.

     This is the candidate set, and the exhaustive expansions consume it whole
     rather than sampling from it, which is what makes an example's demand the
     weakest sound reading on the body side and the strongest available one on
     the head side.  It is a fallback for the index the CLAUSE names: the index
     that makes an example false is known where the example is born, and an
     example atom records only the predicate's arguments, so it is lost.  An
     input whose witness index is outside this fixed set will still fail, and
     nothing here would say so. *)
  (* The candidate set is a guess, and this is where a wrong guess becomes
     visible: a refutation from an earlier round named an index, and either it is
     in the set just built or it is not.  A miss separates "the space could not
     say it" from "the space was never asked", which no verdict distinguishes and
     which an earlier measurement of this mechanism left open for exactly one
     index. *)
  let note_offer (cands : Z.t list) =
    match CellQual.note_offer CellWitnessState.state cands with
    | [] -> ()
    | missed ->
        Debug.print
        @@ lazy
             (sprintf "[cell] refuting index not offered: %s"
                (String.concat ~sep:", " (List.map missed ~f:Z.to_string)))

  (* see [cells.candidates_below_zero] *)
  let below_zero_candidates () =
    List.init (max 0 config.cells.candidates_below_zero) ~f:(fun k ->
        Logic.IntTerm.mk_from_int (-(k + 1)))

  (* What the atom's own arguments contribute to the candidate indices, per
     level of the array: for an integer level the integers among the arguments
     with their neighbours, when [ints] asks for them; for any other level the
     terms of that sort the arguments reach, always, since there is no other
     source -- an invariant [forall b. q_p(cur x, b, v)] is the cell whose
     first and third indices are the argument terms [cur x] and [v]. *)
  let extra_candidates ~ints (atom : ExAtom.t) (path : CellQual.array_path) :
      Logic.term list list =
    match atom with
    | ExAtom.PApp ((_, sorts), terms) ->
        let args = List.zip_exn terms sorts in
        List.map path.CellQual.index_sorts ~f:(fun si ->
            if Term.is_int_sort si then
              (if not ints then []
              else
                List.concat_map terms ~f:(fun t ->
                    (* in [Z]: an argument is a model integer and may exceed a
                       native int *)
                    match LogicOld.T_int.let_int t with
                    | v -> List.map [ Z.pred v; v; Z.succ v ] ~f:Logic.IntTerm.mk_int
                    | exception exn_ when not (Common.Timer.is_async exn_) -> [])
                @
                if not config.cells.candidates_from_arg_sums then []
                else List.map (CellArray.argument_indices [ atom ]) ~f:Logic.IntTerm.mk_int)
              @ below_zero_candidates ()
            else
              List.map (CellQual.terms_of_sort si args) ~f:(fun t ->
                  Logic.ExtTerm.of_old_term @@ Evaluator.simplify_term t))
    | _ -> []

  (* The candidate cells of one array: an index tuple per combination of the
     per-level candidates, with the value the array holds there.

     An INTEGER level offers what it always did -- every stored index, its two
     neighbours, a short prefix, and the indices refutations have named -- plus
     whatever [extra] the caller collected from the atom.  A level of a sort
     that cannot be counted offers what the array stores at that level and the
     [extra] terms of that sort; nothing else can propose an index there.  A
     level with no candidate at all makes the array offer no cell, which the
     callers report and fall back from. *)
  let per_level_candidates ~(path : CellQual.array_path) ~extra ~from_array
      (array : cell_array) =
    level_candidates ~path ~extra ~from_array
      ~witnesses:
        (if not config.cells.witness_indices then []
         else
           (* the indices a refutation actually named, which is the one part
              of this set that is not a guess *)
           CellQual.witnesses CellWitnessState.state)
      array

  let make_cells ~(path : CellQual.array_path) ~(extra : Logic.term list list)
      ~from_array (array : cell_array) : (Logic.term list * Logic.term) list =
    let per_level = per_level_candidates ~path ~extra ~from_array array in
    (* the offer is noted where it is BUILT, which is the set the recorded
       measurement of this mechanism compared against; only an integer level
       has witnesses to compare against *)
    List.iter2_exn path.CellQual.index_sorts per_level ~f:(fun si cands ->
        if Term.is_int_sort si then
          note_offer
            (List.filter_map cands ~f:(function
              | Logic.Con (Logic.IntTerm.Int z, _) -> Some z
              | _ -> None)));
    cell_tuples ~path array per_level

  (* [extra_of k path] -- the caller's extra candidates for the [k]-th array of
     an atom -- with, when [cells.candidates_from_cell_values] is positive, the
     integer values the atom's OTHER arrays hold at the cells they offer added
     at every integer level (see that field).  The other arrays' cells are
     built from their own [extra_of] without this addition, so the values are
     one step deep, and without noting the offer, which is noted once where the
     array's own cells are built. *)
  let extra_with_cell_values ~from_array ~extra_of paths arrays k path =
    let extra = extra_of k path in
    let limit = config.cells.candidates_from_cell_values in
    if limit <= 0 then extra
    else
      let others =
        List.filter_mapi paths ~f:(fun k' path' ->
            if k' = k then None
            else
              let arr = Stdlib.List.assoc k' arrays in
              Some
                (cell_tuples ~path:path' arr
                   (per_level_candidates ~path:path' ~extra:(extra_of k' path')
                      ~from_array arr)))
      in
      add_at_int_levels ~path extra (int_values_of_cells ~limit others)

  (* [term_cell_key], [cell_key] and [dedup_cells] are [CellArray]'s, included
     above. *)

  (* NOT USED BY THE METHOD THIS TEMPLATE IS BEING BUILT FOR: it samples,
     and the method enumerates a set fixed by the clause.  The random source
     the cell sampling draws from.  It is this module's own, seeded by a constant, so that which cells
     a run offers is a function of the input alone: two runs of one binary on
     one file offer the same cells, while the several variants *within* a run
     still differ, which is what makes one clause worth more than one row.
     Drawing from the global [Random] instead made the choice depend on
     whatever else had drawn from it. *)
  let cell_random =
    (* COAR_CELL_SEED replaces the constant for a measurement: the seed is a
       coin the name-offset build family holds fixed, so a claim about one file
       under this route has to vary it too.  Unset, the constant stands. *)
    let seed =
      match Sys.getenv "COAR_CELL_SEED" with
      | Some s -> ( match Int.of_string_opt s with Some n -> n | None -> 20260921)
      | None -> 20260921
    in
    Random.State.make [| seed |]

  (* Which of the candidate cells to offer, where the shape does not admit
     taking them all: more than one array argument or more than one cell
     column, since the enumeration is then over tuples and the count is a
     product.  Without replacement: a repeated cell would spend two of the
     template's columns saying the same thing.  Fewer candidates than columns
     is not an error -- a short array has few indices worth offering -- so it
     offers what there is.

     Where it is reached, its weaknesses are the ones the exhaustive path
     exists to avoid: a sampled body atom demands falsity at a cell the example
     never claimed one, and a sampled head atom constrains a candidate at one
     cell out of several. *)
  (* How many times the sampler has drawn.  The expansion cache compares it
     before and after an expansion to tell a deterministic expansion, which it
     may reuse, from a sampled one, which it must not: reusing a sample would
     hand every later attempt the same draw where it would otherwise receive a
     fresh one, and skipping the draw would shift every draw after it. *)
  let cell_random_draws = ref 0

  let random_select qpa cells =
    let rec take n pool acc =
      if n <= 0 || List.is_empty pool then List.rev acc
      else
        let i =
          incr cell_random_draws;
          Random.State.int cell_random (List.length pool)
        in
        let chosen = List.nth_exn pool i in
        take (n - 1) (List.filteri pool ~f:(fun j _ -> j <> i)) (chosen :: acc)
    in
    take qpa (dedup_cells cells) []

  (* Exactly [qpa] cells from the ones sampled, for an atom whose sort list
     has already been widened by [qpa] cell columns: the atom's terms must
     fill every column, or the next array of the same atom is expanded from
     an atom whose terms and sorts disagree and every consumer that pairs
     them positionally breaks.  Fewer cells than columns is ordinary -- a
     short array has few indices worth offering, and an array over a sort
     that cannot be counted offers none at all when nothing is stored at
     some level and the atom's arguments reach no term of that sort (a
     constant array indexed by a quantified sort is such a one).

     Offered cells are repeated in order, which states nothing new: every one
     is a true index and value of the array.  With none offered, one cell is
     made: at each level its first candidate, and at a level with no
     candidate the plain constant of the level's sort, whose value is exact
     whatever that constant denotes because no node at that level stores
     anything.  A sequence is the exception, since a position outside its
     length reads a value the theory leaves open; it takes the sentinel cell,
     whose index is negative and whose value never reads the sequence, so no
     open term enters an example. *)
  let fill_cells qpa ~(path : CellQual.array_path) (arr : cell_array)
      (cells : (Logic.term list * Logic.term) list) :
      (Logic.term list * Logic.term) list =
    if qpa <= 0 || List.length cells >= qpa then cells
    else
      let cells =
        if not (List.is_empty cells) then cells
        else if CellQual.is_sequence path then
          [
            ( [ Logic.IntTerm.mk_from_int seq_sentinel_index ],
              seq_sentinel_value path.CellQual.elem_sort );
          ]
        else
          let per_level =
            level_candidates ~path ~extra:[] ~from_array:true ~witnesses:[] arr
          in
          let idxs =
            List.map2_exn path.CellQual.index_sorts per_level ~f:(fun si -> function
              | c :: _ -> c
              | [] -> Logic.ExtTerm.of_old_term (Term.mk_dummy si))
          in
          [
            ( idxs,
              value_at ~index_sorts:path.CellQual.index_sorts
                ~elem_sort:path.CellQual.elem_sort (Node arr) idxs );
          ]
      in
      List.init qpa ~f:(fun i -> List.nth_exn cells (i % List.length cells))

  (* Append [qpa] cells -- each an index tuple and a value, sampled from the
     array at path position [idx] -- to the atom, and return the indices so
     that the qualifier generator can see them. *)
  let expand (atom : ExAtom.t) qpa idx ~(path : CellQual.array_path) arrays :
      ExAtom.t * Term.t list =
    match atom with
    | ExAtom.PApp ((pvar, sorts), terms) ->
        (* the columns take the ARRAY's sorts, matching what the template
           generates for this path *)
        let cell_sorts =
          path.CellQual.index_sorts @ [ path.CellQual.elem_sort ]
        in
        let new_sorts =
          sorts @ List.concat (List.init qpa ~f:(fun _ -> cell_sorts))
        in
        let arr = Stdlib.List.assoc idx arrays in
        let pairs =
          fill_cells qpa ~path arr
          @@ random_select qpa
          @@ make_cells ~path ~extra:(extra_candidates ~ints:false atom path)
               ~from_array:true arr
        in
        (* converted with the example's parameters in scope: a cell's index or
           value may be one of them *)
        let to_old = to_old_in arr in
        let idxs = List.concat_map pairs ~f:(fun (is, _) -> List.map is ~f:to_old) in
        let terms =
          terms
          @ List.concat_map pairs ~f:(fun (is, v) -> List.map (is @ [ v ]) ~f:to_old)
        in
        (ExAtom.PApp ((pvar, new_sorts), terms), idxs)
    | _ -> assert false

  (* Every candidate cell of the one array argument, as one atom each.  The
     caller puts them on the body side of a single clause, where they read as a
     disjunction.  [None] where the shape does not admit the enumeration -- no
     array argument, more than one, or more than one cell column -- and the
     caller then samples as before. *)
  (* Per level of the [k]-th array path of [atom]: the forms through which the
     candidate space of [atom]'s predicate reads that level's index column, or
     [None] where it reads it some other way or the level is not constant --
     or, with [defaults], not a level [default_level] admits -- the [forms]
     argument of [collapse_constant_levels] and [collapse_default_levels];
     beside it, per level, the value substituted for the value column when
     those forms were computed, which is the [values] argument of the
     latter.

     The space is the template in [template_map] together with the qualifiers
     of its holes in [qualifiers_map].  The index column is found by POSITION
     in the template's binder list -- the predicate's own parameters, then one
     group of cell columns per path in path order, each as wide as its path,
     one group since the exhaustive expansion requires one cell per array --
     and by NAME in the qualifiers, whose parameter lists are built over the
     same variables; a qualifier whose list does not contain the column is a
     disagreement between the two and refuses the level.  The predicate's
     parameters are replaced by the atom's arguments; the cell's value column
     is replaced by the value only when every cell of the array holds the same
     one, and otherwise left, so an atom reading it beside the index refuses. *)
  let collapse_forms ?(defaults = false) ~qualifiers_map ~template_map
      (atom : ExAtom.t) paths k (arr : cell_array)
      (cells : (Logic.term list * Logic.term) list) :
      (Z.t * Z.t) list option list * Logic.term option list =
    match atom with
    | ExAtom.PApp ((pvar, sorts), args) -> (
        let tvar = Ident.pvar_to_tvar pvar in
        let path = List.nth_exn paths k in
        let nlevels = List.length path.CellQual.index_sorts in
        let refuse =
          (List.init nlevels ~f:(fun _ -> None), List.init nlevels ~f:(fun _ -> None))
        in
        match
          (Map.Poly.find template_map tvar, Map.Poly.find qualifiers_map tvar)
        with
        | Some template, Some hole_quals ->
            let binders, body = Logic.Term.let_lam template in
            let nsorts = List.length sorts in
            let offset =
              nsorts
              + List.sum (module Int) (List.take paths k) ~f:CellQual.cell_width
            in
            if List.length binders < offset + nlevels + 1 then refuse
            else
              let binder n = fst (List.nth_exn binders n) in
              let holes = Set.Poly.of_list (List.map hole_quals ~f:fst) in
              let quals =
                List.concat_map hole_quals ~f:(fun (_, qs) ->
                    List.map qs ~f:(fun (_, (_, qsenv, phi)) -> (qsenv, phi)))
              in
              (* the one value every cell holds, if there is one *)
              let uniform =
                match List.dedup_and_sort cells ~compare:(fun (_, a) (_, b) ->
                          String.compare (term_key a) (term_key b)) with
                | [ (_, v) ] -> Some v
                | _ -> None
              in
              (* Per level, the value substituted for the value column when that
                 level's forms are computed: the uniform value where there is
                 one; otherwise, under [defaults], at a level that stores values
                 and is the last one, the default its non-stored cells all hold
                 -- the collapse then gives a class only to cells holding it. *)
              let value_of j =
                match uniform with
                | Some v -> Some v
                | None ->
                    if defaults && j = nlevels - 1 && not (constant_level arr j)
                    then default_value arr j
                    else None
              in
              let arg_subst =
                List.zip_exn (List.map (List.take binders nsorts) ~f:fst) args
              in
              let values = List.init nlevels ~f:value_of in
              ( List.init nlevels ~f:(fun j ->
                    let idx = binder (offset + j) in
                    let admitted =
                      constant_level arr j || (defaults && default_level arr j)
                    in
                    if not admitted then None
                    else if mentions_outside_holes ~holes ~x:idx body then None
                    else
                      let subst =
                        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
                        @@ (match List.nth_exn values j with
                           | Some v -> [ (binder (offset + nlevels), to_old_in arr v) ]
                           | None -> [])
                        @ arg_subst
                      in
                      Option.map ~f:List.concat @@ Option.all
                      @@ List.map quals ~f:(fun (qsenv, phi) ->
                             if
                               not
                                 (List.exists qsenv ~f:(fun (x, _) ->
                                      Stdlib.( = ) x idx))
                             then None
                             else index_forms ~idx ~subst phi)),
                values )
        | _ -> refuse)
    | _ -> ([], [])

  (* The number of parameters a template abstracts over: its LEADING lambda
     binders, which are the predicate's own arguments followed by the cell
     columns.  Not every binder of the term -- a template that quantifies
     inside its body (quantifiers per array) has [forall] binders under the
     lambdas, and counting those as parameters took them for cell columns and
     built a sort the celled atoms disagree with. *)
  let lambda_params_of term = List.length (fst (Logic.Term.let_lam term))

  (* The celled atoms of [atom], one per tuple: [tuple] is one cell per path,
     in the order [paths] gives, which is the order the template's cell columns
     are generated in -- so the columns' sorts are that path's -- and each cell's
     indices and value are appended to the atom's arguments. *)
  let celled_atoms_of_tuples (atom : ExAtom.t) paths arrays tuples =
    List.map tuples ~f:(fun tuple ->
        match atom with
        | ExAtom.PApp ((pvar, sorts), terms) ->
            let with_sorts = List.zip_exn paths tuple in
            ExAtom.PApp
              ( ( pvar,
                  sorts
                  @ List.concat_map with_sorts ~f:(fun (path, _) ->
                        path.CellQual.index_sorts @ [ path.CellQual.elem_sort ]) ),
                terms
                @ List.concat_mapi tuple ~f:(fun k (is, v) ->
                      List.map (is @ [ v ]) ~f:(to_old_in (Stdlib.List.assoc k arrays))) )
        | _ -> assert false)

  (* What [expand_all_outcome] made of an atom: its expanded atoms; or, where
     the product of the per-array candidates is over [cells.product_bound],
     those candidates (and the relatedness offsets the product would filter
     by) so that a caller can sweep them; or nothing, where the shape declines
     the expansion or an array offered no cell. *)
  type expansion_outcome =
    | Expanded of ExAtom.t list
    | Over_bound of {
        paths : CellQual.array_path list;
        per_array : (Logic.term list * Logic.term) list list;
        related : Z.t list option;
      }
    | Declined

  let expand_all_outcome ?(wide = true) ?(extra_indices = []) ?qualifiers_map
      (atom : ExAtom.t) arrays (template_map : (Ident.tvar, Logic.term) Map.Poly.t)
      : expansion_outcome =
    match atom with
    | ExAtom.PApp ((pvar, sorts), _) ->
        let paths = array_paths_of_sorts sorts in
        let qpa =
          let extras =
            lambda_params_of
              (Map.Poly.find_exn template_map (Ident.pvar_to_tvar pvar))
            - List.length sorts
          in
          let denom = CellQual.total_cell_width paths in
          if denom = 0 || extras % denom <> 0 then 0 else extras / denom
        in
        if List.is_empty paths || qpa <> 1 then (
          (* Reported, because the caller's fallback is SILENT and weaker: the
             atom keeps a sampled cell instead of every candidate one, which is
             exactly the approximation the exhaustive route exists to remove.
             Three experiments on the candidate set were run and reported no
             difference while this was declining on every atom of the inputs
             they were about. *)
          Debug.print
          @@ lazy
               (sprintf
                  "celled expansion declined: %s paths=%d qpa=%d (a zero count \
                   here is usually an ALREADY celled clause coming back through \
                   the unsat-core restart, where re-expanding is a no-op)"
                  (Ident.name_of_pvar pvar) (List.length paths) qpa);
          Declined)
        else
          (* The candidates of EVERY array together, as the product.  With one
             array this is the list it always was; with two it is the pairs,
             and that is the case the single-array restriction written here
             first was hiding: an invariant relating two arrays is refuted at a
             PAIR of indices, so an expansion that draws each array's cell
             independently has the witness only by luck.  Measured on a slice
             walk, whose witness pair is (0, 0): the drawn pairs were (5,2),
             (2,1), (3,2), (1,1), and the correct invariant was rejected by all
             of them.

             The product is bounded, because it is a product: past the cap the
             atom keeps the sampled path, which is weaker and sound. *)
          let per_array =
            let from_array = not (config.cells.candidates_from_args_only && wide) in
            let extra_of _ path =
              extra_candidates ~ints:(config.cells.candidates_from_args && wide) atom path
            in
            List.mapi paths ~f:(fun k path ->
                make_cells ~path
                  ~extra:
                    (CellArray.add_at_int_levels ~path
                       (extra_with_cell_values ~from_array ~extra_of paths arrays k path)
                       (List.map extra_indices ~f:Logic.IntTerm.mk_int))
                  ~from_array
                  (Stdlib.List.assoc k arrays))
          in
          let per_array =
            match qualifiers_map with
            | Some qualifiers_map
              when (config.cells.collapse_constant_indices
                   || config.cells.collapse_default_indices)
                   && not
                        (config.cells.tuples_related
                        && List.length per_array >= 2) ->
                List.mapi per_array ~f:(fun k cells ->
                    let arr = Stdlib.List.assoc k arrays in
                    let defaults = config.cells.collapse_default_indices in
                    let forms, values =
                      collapse_forms ~defaults ~qualifiers_map ~template_map atom
                        paths k arr cells
                    in
                    let collapsed =
                      if defaults then collapse_default_levels ~forms ~values arr cells
                      else collapse_constant_levels ~forms arr cells
                    in
                    Debug.print
                    @@ lazy
                         (sprintf
                            "celled collapse: array %d, %d cell(s) to %d (%s)" k
                            (List.length cells) (List.length collapsed)
                            (String.concat ~sep:","
                               (List.map forms ~f:(function
                                 | None -> "-"
                                 | Some fs -> Int.to_string (List.length fs)))));
                    collapsed)
            | _ -> per_array
          in
          let related =
            if (not config.cells.tuples_related) || List.length per_array < 2 then None
            else
              Some
                (Z.zero
                ::
                (match atom with
                | ExAtom.PApp (_, terms) ->
                    List.filter_map terms ~f:(fun t ->
                        match LogicOld.T_int.let_int t with
                        | v -> Some v
                        | exception exn_ when not (Common.Timer.is_async exn_) -> None)
                | _ -> []))
          in
          (match array_product ~bound:config.cells.product_bound ?related per_array with
          | Empty ->
              Debug.print @@ lazy "celled expansion declined: an array offered no cells";
              Declined
          | Over size ->
              Debug.print
              @@ lazy
                   (sprintf
                      "celled expansion declined: product %d over bound %d (%d \
                       arrays)"
                      size config.cells.product_bound (List.length per_array));
              Over_bound { paths; per_array; related }
          | Tuples tuples -> Expanded (celled_atoms_of_tuples atom paths arrays tuples))
    | _ -> Declined

  let expand_all ?wide ?extra_indices ?qualifiers_map atom arrays template_map :
      ExAtom.t list option =
    match expand_all_outcome ?wide ?extra_indices ?qualifiers_map atom arrays template_map with
    | Expanded atoms -> Some atoms
    | Over_bound _ | Declined -> None

  (* The cells the sampler [expand] would draw for [atom] with one cell column
     per array: per array, in path order, the same pool, the same
     [random_select] and the same [fill_cells], so the draws taken -- and the
     cells drawn -- are exactly those of [extend_with_cells] on that atom. *)
  let sampled_cells (atom : ExAtom.t) paths arrays : (Logic.term list * Logic.term) list =
    List.mapi paths ~f:(fun k path ->
        let arr = Stdlib.List.assoc k arrays in
        match
          fill_cells 1 ~path arr
          @@ random_select 1
          @@ make_cells ~path ~extra:(extra_candidates ~ints:false atom path)
               ~from_array:true arr
        with
        | cell :: _ -> cell
        | [] -> assert false (* [fill_cells 1] always offers one cell *))

  (* The sweep [cells.over_bound_sweep] offers a body atom whose product is
     over the bound: per variant, the sampled tuple and the tuples that vary
     one array at a time over its candidates ([CellArray.array_sweep]).

     Contract.  Body atoms are premises, so a set [T] of offered tuples
     constrains a candidate by the disjunction of [not phi(t)] over [t] in
     [T]; a larger set is a weaker constraint.  With [S] the sampled tuples
     the fallback would offer, [W] the sweep and [P] the product,
     [S <= W <= P]: the sampled tuple is in its sweep by construction, and
     every varied tuple has one array's cell from that array's candidates and
     the others from the sample, which lie among their candidates whenever
     the sampler's pool is inside the exhaustive one (the ordinary
     configuration; a candidate set narrowed by collapsing equivalent cells or
     by the atom's arguments alone can leave a sampled cell outside, and then
     the sweep holds tuples outside the product, each still a true cell tuple
     of the counterexample).  Hence the sweep's constraint is implied by the
     sample's and implies the product's: it admits every candidate the
     sampled fallback admits, and admits nothing the exhaustive expansion
     rejects.

     Bounded by [m * cells.product_bound] tuples for [m] arrays -- each array
     ranging alone at most as wide as the bound allows one atom -- since the
     sweep is linear in the candidates; past that, [None], and the caller
     samples as before.  The draws are taken first, so a declined sweep
     draws exactly what the sampler then draws again, as it does today. *)
  let sweep_atoms ~num (atom : ExAtom.t) arrays ~paths ~per_array ~related :
      ExAtom.t list option =
    let m = List.length per_array in
    let size = List.sum (module Int) per_array ~f:List.length - (m - 1) in
    if size > m * config.cells.product_bound then (
      Debug.print
      @@ lazy
           (sprintf "celled sweep declined: %d tuples over bound %d (%d arrays)" size
              (m * config.cells.product_bound) m);
      None)
    else
      let tuples =
        List.concat
        @@ List.init num ~f:(fun _ ->
               CellArray.array_sweep ?related
                 ~base:(sampled_cells atom paths arrays)
                 per_array)
      in
      let tuples =
        List.dedup_and_sort tuples ~compare:(fun a b ->
            List.compare compare_cell_key (List.map a ~f:cell_key)
              (List.map b ~f:cell_key))
      in
      Debug.print
      @@ lazy
           (sprintf "celled sweep: %s, %d tuple(s) for a product of %d (%d arrays: %s)"
              (ExAtom.str_of atom) (List.length tuples)
              (List.fold per_array ~init:1 ~f:(fun a l -> a * List.length l))
              m
              (String.concat ~sep:"x"
                 (List.map per_array ~f:(fun l -> Int.to_string (List.length l)))));
      Some (celled_atoms_of_tuples atom paths arrays tuples)

  (* How many cells per array the template of an atom's predicate took, read off
     the template's leading binders; 0 where the count does not divide. *)
  let cells_per_array_of template_map pvar sorts paths =
    let extras =
      lambda_params_of (Map.Poly.find_exn template_map (Ident.pvar_to_tvar pvar))
      - List.length sorts
    in
    let denom = CellQual.total_cell_width paths in
    if denom = 0 || extras % denom <> 0 then 0 else extras / denom

  (* A goal example's body atom at the cells its clause read ([cells.goal_at_reads]):
     the tuples [GoalReads.cells_at_reads] gives for the atom's records, with
     every other array at the cells the exhaustive expansion would offer it.
     Any set of cells gives a constraint that implies the example (see
     [GoalReads.cells_at_reads]), so this is sound whatever the records hold.
     [None] -- the caller keeps its ordinary expansion -- where the atom has no
     cellable array, its template took other than one cell per array, or the
     tuples are empty or past [cells.product_bound]. *)
  let expand_at_goal_reads (atom : ExAtom.t) arrays template_map
      (records : GoalReads.record list) : ExAtom.t list option =
    match atom with
    | ExAtom.PApp ((pvar, sorts), _) ->
        let paths = array_paths_of_sorts sorts in
        if List.is_empty paths || cells_per_array_of template_map pvar sorts paths <> 1
        then None
        else
          let default_cells k path =
            let from_array = not config.cells.candidates_from_args_only in
            let extra_of _ path =
              extra_candidates ~ints:config.cells.candidates_from_args atom path
            in
            make_cells ~path
              ~extra:(extra_with_cell_values ~from_array ~extra_of paths arrays k path)
              ~from_array
              (Stdlib.List.assoc k arrays)
          in
          (match
             GoalReads.cells_at_reads ~paths ~arrays ~default_cells
               ~bound:config.cells.product_bound records
           with
          | Tuples tuples ->
              Debug.print
              @@ lazy
                   (sprintf "celled goal at reads: %s, %d record(s), %d tuple(s)"
                      (ExAtom.str_of atom) (List.length records) (List.length tuples));
              Some (celled_atoms_of_tuples atom paths arrays tuples)
          | Over size ->
              Debug.print
              @@ lazy
                   (sprintf "celled goal at reads declined: %d tuples over bound %d" size
                      config.cells.product_bound);
              None
          | Empty -> None)
    | _ -> None

  (* A head atom's cells as parameters: append, per cellable array and per cell
     column, a fresh index variable [j] and the value the atom's own array holds
     at [j].  The result is a parametric example, which [cgen_from_pex] binds
     with [forall] under the [Quantify] strategy.  That is meant to say what
     the concretization says the example means, [forall j. P#(j, a[j], x..)],
     and does not: the holes are evaluated at the atom's truth-table row, where
     [j] is at its default, and [a] is the array the example was grounded at
     ([cells.head_exact] is the form that keeps both).  [None] where the
     atom has no cellable array or the template took no cell columns, and the
     caller then leaves the atom alone. *)
  let expand_parametric ~full (atom : ExAtom.t) arrays
      (template_map : (Ident.tvar, Logic.term) Map.Poly.t) : ExAtom.t option =
    match atom with
    | ExAtom.PApp ((pvar, sorts), orig_args)
      when not (List.is_empty (array_paths_of_sorts sorts)) ->
        let paths = array_paths_of_sorts sorts in
        let qpa =
          let extras =
            lambda_params_of
              (Map.Poly.find_exn template_map (Ident.pvar_to_tvar pvar))
            - List.length sorts
          in
          let denom = CellQual.total_cell_width paths in
          assert (extras mod denom = 0);
          extras / denom
        in
        if qpa <= 0 then None
        else
          let params = (* global-ok: local to one call *) ref [] and extra_sorts = ref [] and extra_args = ref [] in
          let conds = ref [] in
          List.iteri paths ~f:(fun k path ->
              let ps, ss, args, cs =
                parametric_cells ~full ~path (Stdlib.List.assoc k arrays) ~qpa
              in
              params := !params @ ps;
              extra_sorts := !extra_sorts @ ss;
              extra_args := !extra_args @ args;
              conds := !conds @ cs);
          Some
            (ExAtom.mk_ppapp
               (Map.Poly.of_alist_exn !params, Formula.and_of !conds)
               pvar
               (sorts @ !extra_sorts)
               (orig_args @ !extra_args))
    | _ -> None

  (* The exact form of a parametric head atom ([cells.head_exact]): the
     atom's parameters stay variables, and per cellable array and per cell
     column a fresh index variable [j] and the read [t[j]] of the atom's own
     array argument [t] are appended; the index variables join the atom's
     parameters, with its guard unchanged.  [None] where the atom is not
     parametric, has no cellable array, its template took no cell column, or an
     array is a sequence -- the caller then keeps its other paths. *)
  let expand_exact (atom : ExAtom.t)
      (template_map : (Ident.tvar, Logic.term) Map.Poly.t) : ExAtom.t option =
    match atom with
    | ExAtom.PPApp ((senv, cond), ((pvar, sorts), orig_args))
      when not (List.is_empty (array_paths_of_sorts sorts)) -> (
        let paths = array_paths_of_sorts sorts in
        match Map.Poly.find template_map (Ident.pvar_to_tvar pvar) with
        | None -> None
        | Some template ->
            let extras = lambda_params_of template - List.length sorts in
            let denom = CellQual.total_cell_width paths in
            if extras <= 0 || extras mod denom <> 0 then None
            else
              let qpa = extras / denom in
              let cells =
                List.map paths ~f:(fun path ->
                    let arg = List.nth_exn orig_args path.CellQual.param in
                    (* an array the example itself quantifies over gets its
                       cell values as fresh universals, which keeps the
                       synthesis query free of a universal over an array sort;
                       exact for a vocabulary that reads arrays only through
                       cells, a strengthening otherwise *)
                    let fresh_values =
                      match arg with
                      | Term.Var (x, _, _) -> Map.Poly.mem senv x
                      | _ -> false
                    in
                    CellArray.exact_parametric_cells ~fresh_values ~path arg ~qpa)
              in
              if List.exists cells ~f:Option.is_none then None
              else
                let cells = List.filter_map cells ~f:Fn.id in
                let params =
                  List.fold cells ~init:senv ~f:(fun acc (vars, _, _, _) ->
                      List.fold vars ~init:acc ~f:(fun acc (j, s) ->
                          Map.Poly.set acc ~key:j ~data:s))
                in
                let cond =
                  Formula.and_of
                    (cond :: List.concat_map cells ~f:(fun (_, _, _, cs) -> cs))
                in
                Some
                  (ExAtom.mk_ppapp (params, cond) pvar
                     (sorts @ List.concat_map cells ~f:(fun (_, ss, _, _) -> ss))
                     (orig_args
                     @ List.concat_map cells ~f:(fun (_, _, a, _) -> a))))
    | _ -> None

  (* The exact form of a step example ([cells.step_exact]): one body atom and
     one head atom, each over a predicate whose template took cell columns.
     The head gets its cells at fresh index variables, registered in
     [exact_step_indices] so that constraint generation keeps them universal;
     the body becomes one atom per instance [CellArray.exact_step_cells]
     returns, those that mention a head index carrying it as a parameter.  The
     result is ONE clause, the body instances being premises of it together.
     Taken after [split_atom], so the arrays read are the ones the other
     expansions read.  [None] where the helper declines or the shape is any
     other; the caller then keeps the ordinary expansion. *)
  let expand_exact_step (clause : ExClause.t)
      (template_map : (Ident.tvar, Logic.term) Map.Poly.t) : ExClause.t option =
    let qpa_of pvar sorts paths =
      match Map.Poly.find template_map (Ident.pvar_to_tvar pvar) with
      | None -> 0
      | Some template ->
          let extras = lambda_params_of template - List.length sorts in
          let denom = CellQual.total_cell_width paths in
          if denom = 0 || extras <= 0 || extras mod denom <> 0 then 0
          else extras / denom
    in
    let cell_sorts paths qpa =
      List.concat_map paths ~f:(fun (path : CellQual.array_path) ->
          List.concat
          @@ List.init qpa ~f:(fun _ -> path.index_sorts @ [ path.elem_sort ]))
    in
    let with_params params = function
      | ExAtom.PApp ((pvar, sorts), args) ->
          ExAtom.mk_ppapp (params, Formula.mk_true ()) pvar sorts args
      | ExAtom.PPApp ((senv, cond), ((pvar, sorts), args)) ->
          ExAtom.mk_ppapp
            ( Map.Poly.fold params ~init:senv ~f:(fun ~key ~data acc ->
                  Map.Poly.set acc ~key ~data),
              cond )
            pvar sorts args
      | a -> a
    in
    match
      (Set.to_list clause.ExClause.negative, Set.to_list clause.ExClause.positive)
    with
    | [ body ], [ head ] -> (
        let core_b, wrap_b, params_b = split_atom body in
        let core_h, wrap_h, params_h = split_atom head in
        match (core_b, core_h) with
        | ExAtom.PApp ((pb, sb), args_b), ExAtom.PApp ((ph, sh), args_h) -> (
            let paths_b = array_paths_of_sorts sb
            and paths_h = array_paths_of_sorts sh in
            let qpa_b = qpa_of pb sb paths_b and qpa_h = qpa_of ph sh paths_h in
            if qpa_b <= 0 || qpa_h <= 0 then None
            else
              let arrays atom params paths =
                List.map2_exn paths
                  (List.map ~f:snd (celled_example ~params atom))
                  ~f:(fun path arr -> (path, arr))
              in
              match
                CellArray.exact_step_cells
                  ~body:(arrays core_b params_b paths_b)
                  ~qpa_body:qpa_b
                  ~head:(arrays core_h params_h paths_h)
                  ~qpa_head:qpa_h
                  ~literals:
                    (CellArray.argument_indices ~cap:Int.max_value
                       [ core_b; core_h ])
                  ~bound:config.cells.product_bound
              with
              | None ->
                  (* printed because the fallback is silent and a run that
                     never took the exact form has not tested it *)
                  Debug.print
                  @@ lazy
                       (sprintf "celled step (exact): declined, %s"
                          (ExClause.str_of clause));
                  None
              | Some (js, head_args, instances) ->
                  List.iter js ~f:(fun (j, _) -> Hash_set.add exact_step_indices j);
                  let jparams = Map.Poly.of_alist_exn js in
                  let jset = Set.Poly.of_list (List.map js ~f:fst) in
                  let head_atom =
                    with_params jparams
                    @@ wrap_h
                         (ExAtom.PApp
                            ((ph, sh @ cell_sorts paths_h qpa_h), args_h @ head_args))
                  in
                  let body_atoms =
                    List.map instances ~f:(fun appended ->
                        let atom =
                          wrap_b
                            (ExAtom.PApp
                               ((pb, sb @ cell_sorts paths_b qpa_b), args_b @ appended))
                        in
                        let mentioned =
                          Set.inter jset
                            (Set.Poly.map ~f:fst
                            @@ Set.Poly.union_list
                            @@ List.map appended ~f:Term.term_sort_env_of)
                        in
                        if Set.is_empty mentioned then atom
                        else
                          with_params
                            (Map.Poly.filter_keys jparams ~f:(Set.mem mentioned))
                            atom)
                  in
                  Debug.print
                  @@ lazy
                       (sprintf "celled step (exact): %d body instance(s), head %s"
                          (List.length body_atoms) (ExAtom.str_of head_atom));
                  Some
                    (ExClause.canon
                       {
                         positive = Set.Poly.singleton head_atom;
                         negative = Set.Poly.of_list body_atoms;
                       }))
        | _ -> None)
    | _ -> None

  let extend_with_cells (atom : ExAtom.t) arrays
      (template_map : (Ident.tvar, Logic.term) Map.Poly.t) :
      ExAtom.t * int * Term.t list =
    match atom with
    | ExAtom.PApp ((pvar, sorts), orig_args)
      when not (List.is_empty (array_paths_of_sorts sorts)) ->
        let paths = array_paths_of_sorts sorts in
        let qpa =
          let extras =
            lambda_params_of
              (Map.Poly.find_exn template_map (Ident.pvar_to_tvar pvar))
            - List.length sorts
          in
          let denom = CellQual.total_cell_width paths in
          assert (extras mod denom = 0);
          extras / denom
        in
        let new_atom = ref atom and args = ref orig_args in
        List.iteri paths ~f:(fun k path ->
            let atom, idxes = expand !new_atom qpa k ~path arrays in
            new_atom := atom;
            args := !args @ idxes);
        (!new_atom, qpa, !args)
    (* A predicate with no array argument has no cells and no columns in its
       template, so the arithmetic above has nothing to divide by: it is left
       alone rather than expanded. *)
    | ExAtom.PApp _ -> (atom, 0, [])
    (* likewise a pure literal, which carries no arguments at all *)
    | _ -> (atom, 0, [])

  (* Replace each cell variable of a learned candidate by the read it stands
     for, and drop the cell binders: the candidate is then a formula over
     [select a i] and has the predicate's original arity again. *)
  let cell_var_to_array term assoc array_args =
    let substmap =
      Map.Poly.of_alist_exn
      @@ List.map assoc ~f:(fun (array_i, idxs, tvar) ->
             let arr, (path : CellQual.array_path) =
               List.nth_exn array_args array_i
             in
             ( tvar,
               cell_read ~sentinel:seq_sentinel ~path arr
                 (List.map idxs ~f:Logic.Term.mk_var) ))
    in
    let is_value_binder arg =
      List.exists assoc ~f:(fun (_, _, a) -> Stdlib.(a = arg))
    in
    let is_index_binder arg =
      List.exists assoc ~f:(fun (_, is, _) -> List.mem is arg ~equal:Stdlib.( = ))
    in
    let rec inner t =
      match t with
      | Logic.Bin (Logic.Lambda, arg, sort, rest, info) ->
          if is_value_binder arg then
            (* the value column is what [substmap] replaces by the array read,
               so its binder goes away with it *)
            inner rest
          else if is_index_binder arg then
            (* The index column does NOT become an argument of the predicate:
               the predicate's signature is the one the problem declared.  An
               example was expanded into one row per sampled index and every
               row had to be fitted, so a candidate that fits them all is being
               asserted at each of those indices, and the statement it makes
               about the array is a universal one -- which is the whole point
               of learning over cells, [P(v..)] defined as
               [forall i. phi(v.., i, a[i])].

               Universal rather than existential is what the examples justify
               (each sampled row is a separate constraint, all of which the
               candidate must satisfy), and it is a *candidate* either way:
               the validator checks it against the real clauses, so a reading
               that is too strong costs an answer and never soundness. *)
            (* a sequence cell's index ranges over the sequence's positions
               only: the read at any other index is a value the theory leaves
               open, so the universal takes the range as its premise *)
            let owner =
              List.find_map assoc ~f:(fun (array_i, is, _) ->
                  if List.mem is arg ~equal:Stdlib.( = ) then
                    Some (List.nth_exn array_args array_i)
                  else None)
            in
            let guard =
              Option.bind owner ~f:(fun (arr, path) ->
                  cell_read_guard ~sentinel:seq_sentinel ~path arr
                    [ Logic.Term.mk_var arg ])
            in
            let body = inner rest in
            if
              config.cells.readback_drops_unused_cells
              && not (Logic.Term.occurs_free arg body)
            then
              (* [body] is [inner rest] after the value column was replaced by
                 the read, so an index that no longer occurs is used neither
                 as an index nor through its cell's value: the universal is
                 vacuous and [forall j. guard j => body] is
                 [(exists j. guard j) => body] *)
              match
                Option.bind owner ~f:(fun (arr, path) ->
                    cell_read_guard_satisfiable ~sentinel:seq_sentinel ~path arr)
              with
              | None -> body
              | Some nonempty -> Logic.BoolTerm.imply_of nonempty body
            else
              Logic.Term.mk_bind Logic.Forall arg sort
                (match guard with
                | None -> body
                | Some g -> Logic.BoolTerm.imply_of g body)
          else Logic.Bin (Logic.Lambda, arg, sort, inner rest, info)
      | _ -> Logic.Term.subst substmap t
    in
    inner term

  (* The inverse of [extend_sort_with_sorts]: drop the [n] arguments it
     appended.  The candidate that comes back from [cell_var_to_array] has the
     predicate's own arity again -- the cells were columns of the hypothesis
     space, never arguments -- so the sort recorded beside it has to lose them
     too, or the next consumer reads an arity the term does not have. *)
  let drop_cells_from_sort (sort : Logic.Sort.t) n =
    let rec inner sort k =
      match sort with
      | Logic.Sort.SArrow (t, c) when k > 0 ->
          Logic.Sort.SArrow (t, { c with val_type = inner c.val_type (k - 1) })
      | Logic.Sort.SArrow (_, c) -> inner c.val_type 0 (* an appended cell *)
      | sort -> sort
    in
    let keep = Logic.Sort.arity_of sort - n in
    if n <= 0 || keep < 0 then sort else inner sort keep

  (* UNREACHABLE BY DEFAULT (cells), and only by default: [celled_examples]
     is 0 in the default configuration, but an entry configuration whose
     synthesizer sets it runs this on every candidate (the TLA+ MuVal
     configuration is one).  The last step of the mechanism: a candidate
     learned over cell columns is rewritten into one over reads of the array,
     and loses the cell binders, so it has the predicate's own arity again.

     Contract: for each predicate, [sort] and [term] are the template's own,
     extended by [with_cells_in_sort] -- the declared arguments, then [qpa]
     cells per path of [array_paths_of_sorts] over the DECLARED argument
     sorts, each cell its index binders and then its value binder.  The
     result has the declared arity and mentions no cell binder.  A predicate
     whose term has no binder beyond its declared arity is returned as
     given. *)
  let cell_to_array (cand : Logic.cand_map) : Logic.cand_map =
    Map.Poly.mapi cand ~f:(fun ~key:pred ~data:(sort, term) ->
        (* a predicate whose template took no cell columns is left exactly as
           the model gave it -- not even alpha-renamed by the substitution
           below *)
        let declared_arity =
          Option.value_map ~default:(Logic.Sort.arity_of sort)
            ~f:Logic.Sort.arity_of
          @@ Map.Poly.find (PCSP.Problem.senv_of APCSP.problem) pred
        in
        if not (CellArray.has_cell_columns ~arity:declared_arity term) then
          (sort, term)
        else
        let args = fst @@ Logic.Term.let_lam term in
        (* The paths are taken from the DECLARED arguments only, as the
           template took them when it appended the cells.  A cell's value
           column has the array's element sort, which need not be a scalar:
           for an array of a one-constructor datatype with array fields
           ([Array Int D], D holding two arrays) the value column is itself a
           D, so a walk over every binder finds two more arrays in each value
           column, counts a width larger than the cells appended, and the
           offset of the first cell comes out negative. *)
        let paths =
          array_paths_of_sorts
          @@ List.map (List.take args declared_arity)
               ~f:(snd >> Logic.ExtTerm.to_old_sort)
        in
        let width = CellQual.total_cell_width paths in
        let qpa =
          Option.value ~default:!current_qpa @@ Hashtbl.find cells_per_pred pred
        in
        let arity = Logic.Sort.arity_of sort - (qpa * width) in
        let array_args =
          List.map paths ~f:(fun path ->
              let x, xsort = List.nth_exn args path.CellQual.param in
              ( Logic.ExtTerm.of_old_term
                @@ CellQual.read_path path
                @@ LogicOld.Term.mk_var x (Logic.ExtTerm.to_old_sort xsort),
                path ))
        in
        (* the cells lie after the original arguments, path-major and then
           cell by cell, each of its path's width: its index binders and then
           its value binder *)
        let assoc =
          let offset = (* global-ok: local to one call *) ref arity in
          List.concat_mapi paths ~f:(fun i path ->
              List.init qpa ~f:(fun _ ->
                  let base = !offset in
                  offset := base + CellQual.cell_width path;
                  let nidx = List.length path.CellQual.index_sorts in
                  ( i,
                    List.init nidx ~f:(fun k -> fst @@ List.nth_exn args (base + k)),
                    fst @@ List.nth_exn args (base + nidx) )))
        in
        ( drop_cells_from_sort sort (qpa * width),
          cell_var_to_array term assoc array_args ))

  (* Add arguments of the given sorts, in order, in front of a predicate's
     result sort. *)
  let extend_sort_with_sorts (sort : Logic.Sort.t) (sorts : Logic.Sort.t list) =
    let rec inner = function
      | Logic.Sort.SArrow (t, c) ->
          Logic.Sort.SArrow (t, { c with val_type = inner c.val_type })
      | sort ->
          List.fold (List.rev sorts) ~init:sort ~f:(fun acc s ->
              Logic.Sort.mk_arrow s acc)
    in
    inner sort

  (* The celled variants of one example clause.  Each atom's array-sorted
     arguments are given concrete (index, value) pairs drawn from the array
     that example actually carries, and the variants differ because the
     sampling is random -- one clause is worth several rows of the truth
     table once the columns are cells.

     The polarities are kept, and which side an atom is on decides how its
     cells may be used, because a celled predicate means [forall j. phi(j,
     a[j])] and the two sides quantify it in opposite directions.

     An atom in the body is an ASSUMPTION of that shape, so every sampled cell
     is available at once and they all go into one clause: more assumptions
     make the clause easier to satisfy, and each is implied by the universal,
     so this is sound.

     An atom in the head is a GOAL of that shape.  Asking for it at one sampled
     cell is only a necessary condition, which is why the variants are separate
     clauses -- their conjunction is the closest the samples come to the
     universal -- and why a candidate that meets them still has to survive
     validation.  On the body side the same separation would be a strengthening
     instead: [not (forall j. phi)] is implied by [not phi(k)] at any single
     [k], so demanding it at every sampled [k] can reject a solution the
     problem admits, which costs answers rather than soundness.  Collecting
     them as one clause's assumptions is the weaker and therefore right
     reading.

     An earlier prototype put every atom on the positive side, which turns
     [P(a) => false] into [=> P(a)]: the head is then satisfied by the
     candidate that is true everywhere, no counterexample can refute it, and
     the loop proposes [true] for as long as it is given. *)
  (* Ground an example clause's parametric arrays (and, under their own
     switch, sequences) at values that vary; [CellArray.ground_varying] holds
     the construction and the argument that the result is an instance. *)
  let ground_arrays_varying_at ~inst (clause : ExClause.t) : ExClause.t =
    let grounded =
      CellArray.ground_varying ~arrays:config.cells.varying_array_instances
        ~sequences:config.cells.varying_sequence_instances
        ~width:config.cells.varying_array_width
        ~at_args:config.cells.varying_array_at_args
        ~growing:config.cells.varying_array_growing ~round:!current_round ~inst
        clause
    in
    (* printed because nothing else in a run says whether any example had a
       parameter this could ground *)
    if not (phys_equal grounded clause) then
      Debug.print
      @@ lazy
           (sprintf "grounded parametric containers at varying values: %s"
              (ExClause.str_of grounded));
    grounded

  let head_witnesses_of_clause (clause : ExClause.t) : Z.t list =
    if not config.cells.head_at_witnesses then []
    else
      List.dedup_and_sort ~compare:Z.compare
      @@ List.concat_map (Set.to_list clause.ExClause.positive)
           ~f:(GoalReads.head_witnesses_of_atom GoalReadsState.state)

  let celled_clauses_of_uncached ?qualifiers_map ~num template_map (clause : ExClause.t) :
      ExClause.t list =
    (* [cells.head_at_witnesses]: the indices the refutations behind this
       example named in its head, read with the example as it is stored --
       before any grounding below, which would change the key -- and offered to
       every head atom of every instance; with one head atom, the usual shape,
       that is the atom they were recorded for *)
    let head_witnesses = head_witnesses_of_clause clause in
    if not (List.is_empty head_witnesses) then
      Debug.print
      @@ lazy
           (sprintf "celled head at witnesses: %s"
              (String.concat_map_list ~sep:"," head_witnesses ~f:Z.to_string));
    (* the exact head: one parametric head atom and no body, so no parameter
       is shared with an atom grounded below, and the atom is taken before any
       grounding of its arrays *)
    let exact =
      if config.cells.head_exact && Set.is_empty clause.ExClause.negative then
        match Set.to_list clause.ExClause.positive with
        | [ atom ] ->
            Option.map (expand_exact atom template_map) ~f:(fun atom ->
                Debug.print
                @@ lazy (sprintf "celled head (exact): %s" (ExAtom.str_of atom));
                [
                  ExClause.canon
                    { positive = Set.Poly.singleton atom; negative = Set.Poly.empty };
                ])
        | _ -> None
      else None
    in
    match exact with
    | Some clauses -> clauses
    | None ->
    let instances =
      if
        not
          (config.cells.varying_array_instances
          || config.cells.varying_sequence_instances)
      then [ clause ]
      else
        List.map (List.init (max 1 config.cells.array_instances) ~f:Fn.id)
          ~f:(fun inst -> ground_arrays_varying_at ~inst clause)
    in
    (* [cells.open_body_sequences]: a body atom over an open sequence is read
       at an instance whose body sequences are literals, or the clause gives
       no celled constraint; never at the sentinel alone, which is stronger
       than the example (see [CellArray.ground_open_body_sequences]) *)
    let instances =
      match config.cells.open_body_sequences with
      | Sentinel_only -> instances
      | Ground_instance when not seq_sentinel -> instances
      | Ground_instance ->
          let celled atom =
            match ExAtom.pvar_sorts_of atom with
            | Some (pvar, sorts) -> (
                match Map.Poly.find template_map (Ident.pvar_to_tvar pvar) with
                | Some t -> lambda_params_of t > List.length sorts
                | None -> false)
            | None -> false
          in
          List.concat_map instances ~f:(fun clause ->
              match CellArray.ground_open_body_sequences ~celled clause with
              | CellArray.Unchanged -> [ clause ]
              | CellArray.Grounded grounded ->
                  Debug.print
                  @@ lazy
                       (sprintf "open body sequence grounded: %s"
                          (ExClause.str_of grounded));
                  [ grounded ]
              | CellArray.Dropped ->
                  Debug.print
                  @@ lazy
                       (sprintf "open body sequence, clause left uncelled: %s"
                          (ExClause.str_of clause));
                  [])
    in
    List.concat_map instances ~f:(fun clause ->
    match
      if config.cells.step_exact then expand_exact_step clause template_map
      else None
    with
    | Some exact -> [ exact ]
    | None ->
    (* Each atom's arrays are read from THAT atom at the point it is expanded
       ([own_arrays]).  They used to be read once per side and concatenated,
       keyed by path position, so with two array-carrying atoms on one side the
       second atom's cells were drawn from the first atom's array -- the
       candidate indices, the appended values and a parametric expansion's
       guard all describing an array the atom does not hold.  No tracked input
       has that shape, which is why it went unseen. *)
    let own_arrays core params = celled_example ~params core in
    (* An atom over an EMPTY sequence whose predicate's template has cells is
       true under every candidate the template can read back -- the universal
       over its positions has none -- so as a body assumption it says nothing
       and as a head it satisfies the clause outright.  Dropping it is exact
       for the family of candidates this expansion serves, and it is also what
       keeps an empty sequence from declining the exhaustive expansion, since
       it offers no cell to enumerate. *)
    let vacuous atom =
      match split_atom atom with
      | (ExAtom.PApp ((pvar, sorts), _) as core), _, params ->
          (match Map.Poly.find template_map (Ident.pvar_to_tvar pvar) with
          | Some t -> lambda_params_of t > List.length sorts
          | None -> false)
          && List.exists (own_arrays core params) ~f:(fun (_, arr) ->
                 vacuous_sequence arr)
      | _ -> false
    in
    if Set.exists clause.ExClause.positive ~f:vacuous then []
    else
    let clause =
      { clause with ExClause.negative = Set.filter clause.ExClause.negative ~f:(Fn.non vacuous) }
    in
    (* every head atom's arrays together, for the print below only *)
    let pos_arrays =
      List.concat_map (Set.to_list clause.ExClause.positive) ~f:(fun atom ->
          let core, _, params = split_atom atom in
          own_arrays core params)
    in
    (* What the abstraction is being given to learn from.  A cell abstraction
       reads the CONTENTS of the counterexample's array, so an array that is
       constant -- no stored index, one default everywhere -- is empty data: it
       cannot distinguish any index from any other, and an invariant whose
       content is a relation between indices is then unreachable from it however
       rich the qualifier space or however many index tuples are enumerated.
       Printed because nothing else in a run says it, and because it is the
       difference between an input the method can learn from and one it
       cannot. *)
    if not (List.is_empty pos_arrays) then
      Debug.print
      @@ lazy
           (sprintf "head example arrays: %s"
              (String.concat ~sep:" "
                 (List.map pos_arrays ~f:(fun (k, arr) ->
                      (* stores at EVERY level: a curried array written
                         [const (store ...)] stores nothing at the outermost
                         level and varies below it *)
                      let rec stores = function
                        | Leaf _ | Lam _ -> 0
                        | Node a ->
                            List.length a.stored
                            + stores a.defv
                            + List.sum (module Int) a.stored ~f:(fun (_, (_, n)) ->
                                  stores n)
                      in
                      sprintf "a%d(default=%s,stored=%d)" k
                        (match arr.defv with
                        | Leaf v -> Term.str_of (to_old_in arr v)
                        | Node _ -> "<array>"
                        | Lam _ -> "<lambda>")
                        (stores (Node arr))))));
    let expand_side atoms =
      List.map (Set.to_list atoms) ~f:(fun atom ->
          let core, wrap, params = split_atom atom in
          let updated, qpa, _idxs =
            extend_with_cells core (own_arrays core params) template_map
          in
          current_qpa := qpa;
          incr current_qpa_writes;
          wrap updated)
    in
    (* A goal example's body atoms at the cells their clause read, where a
       record exists ([cells.goal_at_reads]); the others, and every atom when
       the switch is off or the clause has a head, go through the ordinary
       expansion below exactly as before. *)
    let at_reads, rest_negative =
      if not (config.cells.goal_at_reads && Set.is_empty clause.ExClause.positive)
      then ([], clause.ExClause.negative)
      else
        Set.fold clause.ExClause.negative ~init:([], Set.Poly.empty)
          ~f:(fun (expanded, rest) atom ->
            match GoalReads.records_of_atom GoalReadsState.state atom with
            | [] -> (expanded, Set.add rest atom)
            | records -> (
                let core, wrap, params = split_atom atom in
                match
                  expand_at_goal_reads core (own_arrays core params) template_map records
                with
                | Some atoms -> (expanded @ List.map atoms ~f:wrap, rest)
                | None -> (expanded, Set.add rest atom)))
    in
    let negative =
      let sampled () =
        List.concat
        @@ List.init num ~f:(fun _ ->
               expand_side rest_negative)
      in
      Set.Poly.of_list
      @@ (fun ordinary -> at_reads @ ordinary)
      @@
      if not config.celled_negative_exhaustive then sampled ()
      else if config.cells.over_bound_sweep then
        (* per atom: exhaustive where its product fits, the sweep where it is
           over the bound, and the sampler only for an atom that declines both
           -- one atom over the bound no longer samples the others *)
        List.concat_map (Set.to_list rest_negative) ~f:(fun atom ->
            let core, wrap, params = split_atom atom in
            let arrays = own_arrays core params in
            let sample_this () =
              List.concat
              @@ List.init num ~f:(fun _ -> expand_side (Set.Poly.singleton atom))
            in
            match expand_all_outcome ?qualifiers_map core arrays template_map with
            | Expanded atoms -> List.map atoms ~f:wrap
            | Declined -> sample_this ()
            | Over_bound { paths; per_array; related } -> (
                match sweep_atoms ~num core arrays ~paths ~per_array ~related with
                | Some atoms ->
                    current_qpa := 1;
                    incr current_qpa_writes;
                    List.map atoms ~f:wrap
                | None -> sample_this ()))
      else
        let enumerated =
          List.map (Set.to_list rest_negative) ~f:(fun atom ->
              let core, wrap, params = split_atom atom in
              Option.map ~f:(List.map ~f:wrap)
              @@ expand_all ?qualifiers_map core (own_arrays core params) template_map)
        in
        if List.exists enumerated ~f:Option.is_none then sampled ()
        else List.concat @@ List.filter_map enumerated ~f:Fn.id
    in
    (* [cells.goal_value_variants]: a goal example's celled body atoms (and,
       with [cells.step_body_value_variants], a step example's), each
       with its variants beside it.  An expanded atom is matched to the atom it
       was expanded from by predicate and by its leading arguments, which the
       expansion leaves as they were; one that matches none is kept alone. *)
    let negative =
      if
        not
          (offers_value_variants ~limit:config.cells.goal_value_variants
             ~step_bodies:config.cells.step_body_value_variants
             ~has_positive:(not (Set.is_empty clause.ExClause.positive)))
      then negative
      else
        let originals =
          List.filter_map (Set.to_list clause.ExClause.negative) ~f:(fun atom ->
              match split_atom atom with
              | (ExAtom.PApp ((pvar, sorts), args) as core), wrap, params ->
                  let paths = array_paths_of_sorts sorts in
                  if List.is_empty paths then None
                  else Some (pvar, args, paths, own_arrays core params, wrap)
              | _ -> None)
        in
        let extra_values args =
          List.filter_map args ~f:(fun t ->
              match LogicOld.T_int.let_int t with
              | v -> Some (Logic.IntTerm.mk_int v)
              | exception exn_ when not (Common.Timer.is_async exn_) -> None)
          @ List.init (max 1 config.cells.candidates_below_zero) ~f:(fun k ->
                Logic.IntTerm.mk_from_int (-(k + 1)))
        in
        let variants_of ((pvar, sorts), terms) =
          match
            List.find originals ~f:(fun (pvar', args, _, _, _) ->
                Stdlib.( = ) pvar pvar'
                && List.length terms > List.length args
                && Stdlib.( = ) (List.take terms (List.length args)) args)
          with
          | None -> []
          | Some (_, args, paths, arrays, wrap) ->
              let width = CellQual.total_cell_width paths in
              let extra = List.length terms - List.length args in
              if width = 0 || extra % width <> 0 then []
              else
                let qpa = extra / width in
                (* the cells in the order [expand] and [celled_atoms_of_tuples]
                   append them: per path, [qpa] columns of indices then value *)
                let segments =
                  List.concat_mapi paths ~f:(fun k path ->
                      List.init qpa ~f:(fun _ -> (k, CellQual.cell_width path)))
                in
                let _, slots =
                  List.fold_map segments ~init:(List.drop terms (List.length args))
                    ~f:(fun rest (k, w) ->
                      let seg, rest = List.split_n rest w in
                      let seg = List.map seg ~f:Logic.ExtTerm.of_old_term in
                      (rest, (k, (List.drop_last_exn seg, List.last_exn seg))))
                in
                List.map
                  (goal_cell_variants ~linked_first:config.cells.goal_linked_variants_first
                     ~paths ~arrays ~extra_values:(extra_values args)
                     ~level_terms:(fun si ->
                       List.map
                         (CellQual.terms_of_sort si (List.zip_exn args (List.take sorts (List.length args))))
                         ~f:(fun t -> Logic.ExtTerm.of_old_term @@ Evaluator.simplify_term t))
                     ~limit:config.cells.goal_value_variants slots)
                  ~f:(fun changes ->
                    let _, cells =
                      List.fold_map (List.zip_exn segments changes)
                        ~init:(List.drop terms (List.length args))
                        ~f:(fun rest ((k, w), change) ->
                          let seg, rest = List.split_n rest w in
                          ( rest,
                            match change with
                            | None -> seg
                            | Some (idxs, v) ->
                                let arr = Stdlib.List.assoc k arrays in
                                List.map (idxs @ [ v ]) ~f:(to_old_in arr) ))
                    in
                    wrap (ExAtom.PApp ((pvar, sorts), args @ List.concat cells)))
        in
        let added =
          List.concat_map (Set.to_list negative) ~f:(fun a ->
              match a with
              | ExAtom.PApp papp | ExAtom.PPApp (_, papp) -> variants_of papp
              | _ -> [])
        in
        Debug.print
        @@ lazy
             (sprintf "celled goal value variants: %d body atom(s), %d added"
                (Set.length negative) (List.length added));
        Set.union negative (Set.Poly.of_list added)
    in
    Debug.print
    @@ lazy
         (sprintf
            "celled expansion: %d body atom(s) from %d (%s), %d head atom(s), %d variant(s)"
            (Set.length negative)
            (Set.length clause.ExClause.negative)
            (if config.celled_negative_exhaustive then "every candidate cell"
             else "sampled")
            (Set.length clause.ExClause.positive)
            num);
    (* What a celled atom's cell columns actually hold, printed so that the
       question "do the candidate cells of two arrays ever line up the way the
       intended invariant relates them" can be answered from a run instead of
       argued about.  With one array it is the index and value of each atom;
       with two it is the pair, and whether any pair satisfies a relation is
       what decides whether the examples admit an invariant that states one. *)
    Debug.print
    @@ lazy
         (String.concat ~sep:"\n"
         @@ List.map (Set.to_list negative) ~f:(fun a ->
                sprintf "celled body atom: %s" (ExAtom.str_of a)));
    let head_variants =
      let sampled () =
        List.init num ~f:(fun _ ->
            expand_side clause.ExClause.positive)
      in
      if config.cells.head_parametric then
        let parametric =
          List.map (Set.to_list clause.ExClause.positive) ~f:(fun atom ->
              let ground, wrap, params = split_atom atom in
              let arrays = own_arrays ground params in
              wrap
                (match
                   expand_parametric ~full:config.cells.head_parametric_full
                     ground arrays template_map
                 with
                | Some a -> a
                | None ->
                    let updated, _, _ =
                      extend_with_cells ground arrays template_map
                    in
                    updated))
        in
        if config.cells.head_parametric_full then
          (* the read is written out against the array, so this one clause is
             the whole of [forall j. phi] and nothing else is needed *)
          [ parametric ]
        else
          (* the quantified clause covers only the indices the array does not
             store; the stored ones are covered by the ground expansion, which
             is why both are emitted *)
          parametric
          :: (let enumerated =
                List.map (Set.to_list clause.ExClause.positive) ~f:(fun atom ->
                    let core, wrap, params = split_atom atom in
                    Option.map ~f:(List.map ~f:wrap)
                    @@ expand_all ?qualifiers_map ~wide:config.cells.candidates_from_args_in_head
                         core (own_arrays core params) template_map)
              in
              if List.exists enumerated ~f:Option.is_none then sampled ()
              else
                match List.filter_map enumerated ~f:Fn.id with
                | [] -> sampled ()
                | first :: _ as columns ->
                    List.init (List.length first) ~f:(fun k ->
                        List.filter_map columns ~f:(fun atoms -> List.nth atoms k)))
      else if not config.cells.positive_exhaustive then sampled ()
      else
        let enumerated =
          List.map (Set.to_list clause.ExClause.positive) ~f:(fun atom ->
              let core, wrap, params = split_atom atom in
              let arrays = own_arrays core params in
              Option.map ~f:(List.map ~f:wrap)
              @@
              if not config.cells.head_over_bound_sweep then
                expand_all ?qualifiers_map
                  ~wide:config.cells.candidates_from_args_in_head
                  ~extra_indices:head_witnesses core arrays template_map
              else
                (* [cells.head_over_bound_sweep]: over the bound, the
                   sweep's tuples are separate demands, each an instance of
                   the head's universal *)
                match
                  expand_all_outcome ?qualifiers_map
                    ~wide:config.cells.candidates_from_args_in_head
                    ~extra_indices:head_witnesses core arrays template_map
                with
                | Expanded atoms -> Some atoms
                | Declined -> None
                | Over_bound { paths; per_array; related } -> (
                    match
                      sweep_atoms ~num core arrays ~paths ~per_array ~related
                    with
                    | Some atoms ->
                        current_qpa := 1;
                        incr current_qpa_writes;
                        Some atoms
                    | None -> None))
        in
        if List.exists enumerated ~f:Option.is_none then sampled ()
        else
          match List.filter_map enumerated ~f:Fn.id with
          | [] -> sampled ()
          | first :: _ as columns ->
              List.init (List.length first) ~f:(fun k ->
                  List.filter_map columns ~f:(fun atoms -> List.nth atoms k))
    in
    List.map head_variants ~f:(fun positive ->
        ExClause.canon { positive = Set.Poly.of_list positive; negative }))

  (* The cache behind [cells.expansion_cache]: an example clause's celled
     expansion, reused across synthesis attempts.

     What the expansion reads, and therefore what the key must hold:
     - the example clause itself;
     - of the template map, only the number of binders of each template the
       clause's predicates have, which decides how many cells each atom takes
       -- so the key holds that count per predicate rather than the templates;
     - the indices earlier refutations named, when [cells.witness_indices]
       offers them, since they join every integer candidate set and they only
       grow during a run;
     - the recorded reads of the clause's body atoms, when
       [cells.goal_at_reads] expands a goal example at them, since they grow
       during a run too;
     - the indices recorded for the clause's head atoms, when
       [cells.head_at_witnesses] offers them, for the same reason;
     - the configuration, which is fixed for this module instance, and the
       process-global datatype and function environments, which the
       evaluation reads and which no synthesis attempt changes;
     - the cell sampler.  An expansion that drew from it is never stored:
       reusing it would hand every later attempt one draw where each would
       otherwise receive its own, and skipping the draw would shift every draw
       after it.  So only an expansion that consumed nothing from the sampler
       -- the exhaustive enumerations on both sides, or an atom with no cell --
       is reused, and with the flag on the constraints an attempt receives are
       those it would have built.
     Two things differ on a hit, neither of them the meaning: a parametric head
     expansion's index variables keep the names they were given when first
     built, which is a renaming of variables that the parametric example binds
     itself; and the diagnostics the expansion prints, the refuting-index
     report among them, are not printed again.  [current_qpa]'s last write is
     replayed, since the read-back falls back on it.

     Keyed by polymorphic comparison, which is structural here: an example
     clause is built in canonical shape, so equal clauses compare equal, and a
     clause that is not canonical can only miss, never hit the wrong entry.
     Per module instance, so per problem, and unguarded like the other state of
     this module ([cells_per_pred], [cell_random]): one instance is driven by
     one synthesis loop. *)
  let celled_expansion_cache :
      ( ExClause.t
        * (Ident.pvar * int option) list
        * Z.t list option
        * (GoalReads.record list list option * Z.t list),
        ExClause.t list * int option )
      Map.Poly.t
      ref =
    ref Map.Poly.empty

  let celled_clauses_of ?qualifiers_map ~num template_map (clause : ExClause.t) :
      ExClause.t list =
    (* The cache's key does not include the qualifiers, and either collapse of
       indices reads them, so the two are not combined: with the
       collapse on, every attempt expands afresh. *)
    if
      (not config.cells.expansion_cache)
      || config.cells.collapse_constant_indices
      || config.cells.collapse_default_indices
    then
      celled_clauses_of_uncached ?qualifiers_map ~num template_map clause
    else
      let key =
        ( clause,
          List.map (Set.to_list (ExClause.pvs_of clause)) ~f:(fun pvar ->
              ( pvar,
                Option.map ~f:Logic.Term.num_binds
                @@ Map.Poly.find template_map (Ident.pvar_to_tvar pvar) )),
          (if config.cells.witness_indices then
             Some (CellQual.witnesses CellWitnessState.state)
           else None),
          (* the recorded reads grow during a run (the resolver can add a
             record for an example already expanded), so they are part of what
             the expansion read *)
          ( (if config.cells.goal_at_reads then
               Some
                 (List.map (Set.to_list clause.ExClause.negative)
                    ~f:(GoalReads.records_of_atom GoalReadsState.state))
             else None),
            (* the head witnesses grow during a run too *)
            head_witnesses_of_clause clause ) )
      in
      match Map.Poly.find !celled_expansion_cache key with
      | Some (clauses, qpa_write) ->
          Option.iter qpa_write ~f:(fun q -> current_qpa := q);
          Debug.print
          @@ lazy
               (sprintf "celled expansion reused: %d clause(s)"
                  (List.length clauses));
          clauses
      | None ->
          let draws = !cell_random_draws and writes = !current_qpa_writes in
          let clauses = celled_clauses_of_uncached ?qualifiers_map ~num template_map clause in
          (if !cell_random_draws = draws then
             let qpa_write =
               if !current_qpa_writes = writes then None else Some !current_qpa
             in
             celled_expansion_cache :=
               Map.Poly.set !celled_expansion_cache ~key
                 ~data:(clauses, qpa_write));
          clauses

  (* Reconcile a predicate's recorded sort with the template generated for
     it: where the template took cell parameters, the sort has to admit them
     too, or every consumer that reads the arity off the sort disagrees with
     the term.  The count is read back from the term rather than from the
     template module's configuration, so the two halves cannot drift. *)
  let with_cells_in_sort ?pred sort term =
    let paths =
      array_paths_of_sorts
      @@ List.map ~f:Logic.ExtTerm.to_old_sort
      @@ Logic.Sort.args_of sort
    in
    let width = CellQual.total_cell_width paths in
    let arity = Logic.Sort.arity_of sort in
    let extras = lambda_params_of term - arity in
    if width = 0 || extras <= 0 then sort
    else begin
      assert (extras mod width = 0);
      current_qpa := extras / width;
      Option.iter pred ~f:(fun p ->
          Hashtbl.set cells_per_pred ~key:p ~data:(extras / width));
      (* the appended arguments take the sorts of the template's own cell
         binders, read off the term, which need not be integers *)
      let appended =
        List.map ~f:snd @@ List.drop (fst @@ Logic.Term.let_lam term) arity
      in
      let appended =
        if List.length appended = extras then appended
        else List.init extras ~f:(fun _ -> Logic.IntTerm.SInt)
      in
      extend_sort_with_sorts sort appended
    end

  (* Consecutive unsat cores whose labels blamed neither, for
     [learning.blame.force_after]. *)
  let unsats_without_updating_coefficients = ref 0
  let unsats_without_updating_consts = ref 0

  (* the (unknown, label) pairs of the bound constraints the latest candidate
     search (the query asked of [default_smt_instance]) carried: the bounds
     the template in use states, which a core of that search could name.
     Read only by the starvation relaxation; empty until the first search *)
  let main_query_offered :
      (Ident.tvar * Template.Function.parameter_update_type) Set.Poly.t Lazy.t
      ref =
    ref (lazy Set.Poly.empty)

  (* ------------------------------------------------------------------
     Reading back the quantifier prefix the solver chose.

     Where the template fixes [forall i_1..i_n], the QSAT route leaves the
     prefix open: the query declares one boolean [Q_i] per index and a [perm]
     asserted to be a bijection of [1..n], and the model says which quantifier
     each index got and in what order they are applied.  These rebuild the
     template's binders from that answer.

     Ported from an abandoned branch. *)

  (* [\ params. Q_1 x_1. … Q_n x_n. body] split into its three parts. *)
  let prefix_binds_of (t : Logic.term) =
    let params, quantified = Logic.Term.let_lam t in
    let binds, body = Logic.Term.let_quants quantified in
    (params, binds, body)

  let extract_permutation (model : Logic.model) : (int * int) list =
    List.filter_map model ~f:(fun ((tvar, _), term) ->
        match
          (Scanf.sscanf_opt (Ident.name_of_tvar tvar) "#perm-%d" Fun.id, term)
        with
        | Some pos, Some (Logic.Con (Logic.IntTerm.Int z, _)) ->
            (* [Z.to_int] is safe: the query asserts [perm] a bijection of
               [1..n], [n] the template's number of indices, so the model's
               value is a small position *)
            Some (pos, Z.to_int z)
        | _ -> None)

  (* [Q_i] true is universal.  A [Q_i] the model does not mention is a
     don't-care, and existential is the weaker reading of it. *)
  let extract_quantifiers (model : Logic.model) (t : Logic.term) =
    let _, binds, _ = prefix_binds_of t in
    List.init (List.length binds) ~f:(fun i ->
        match
          Logic.model_find model
            (Ident.Tvar (sprintf "Q%d" (i + 1)), Logic.BoolTerm.SBool)
        with
        | Some (Some term) ->
            if Logic.BoolTerm.is_true term then Logic.Forall else Logic.Exists
        | _ -> Logic.Exists)

  (* UNREACHABLE BY DEFAULT (prefix synthesis). Replace the template's own
     prefix by the one the solver chose, binder for binder. *)
  let instantiate_quantifiers quantifiers (t : Logic.term) : Logic.term =
    let params, binds, body = prefix_binds_of t in
    assert (List.length binds = List.length quantifiers);
    Logic.Term.mk_lambda params @@ Logic.Term.mk_mixed_binds
      (List.map (List.zip_exn binds quantifiers) ~f:(fun ((_, tv, sort), q) ->
           (q, tv, sort)))
      body

  (* Apply the permutation by renaming the body's index variables, leaving the
     binders where they are -- which is the same predicate with its indices
     read in the chosen order. *)
  let reorder (perm : (int * int) list) (t : Logic.term) : Logic.term =
    let params, binds, body = prefix_binds_of t in
    let tvars = List.map binds ~f:(fun (_, v, _) -> v) in
    if List.length tvars <> List.length perm then t
    else
      let rename =
        Map.Poly.of_alist_exn
        @@ List.mapi tvars ~f:(fun i tv ->
               (tv, List.nth_exn tvars (Stdlib.List.assoc (i + 1) perm - 1)))
      in
      Logic.Term.mk_lambda params
      @@ Logic.Term.mk_mixed_binds binds (Logic.Term.rename rename body)

  (* The two together, for every template that has a prefix to choose.  The
     branch this comes from applied them to the one unknown its own benchmark
     named; every template that binds indices of its own is the general form
     of the same test. *)
  let with_chosen_prefix (model : Logic.model) (cand : Logic.cand_map) :
      Logic.cand_map =
    let perm = extract_permutation model in
    if List.is_empty perm then cand
    else
      Map.Poly.map cand ~f:(fun (sort, term) ->
          let _, binds, _ = prefix_binds_of term in
          if List.is_empty binds then (sort, term)
          else
            let term = reorder perm term in
            (sort, instantiate_quantifiers (extract_quantifiers model term) term))

  let get_key =
    let key_cnt = ref 0 in
    fun () ->
      incr key_cnt;
      sprintf "#S%d_%d" (match id with Some id -> id | None -> 0) !key_cnt

  type constr = parameter_update_type * Logic.term

  let threshold_ignore_bounds_constrs = Templ.soft_bounds_arity_limit (*ToDo*)

  (* [oracle_example_probe]'s state: the verdict per example clause as the
     synthesis query stated it (a celled clause is its own key, so a clause
     expanded at other cells is checked afresh), the clauses of the current
     round, and what has been printed.  Written by [oracle_probe] and
     [oracle_probe_report] alone and read by nothing that decides. *)
  let oracle_probe_memo :
      (ExClause.t, OracleProbe.verdict * string list) Map.Poly.t ref =
    ref Map.Poly.empty

  let oracle_probe_round = ref (-1)

  (* the example clauses the constraints were generated from in the current
     round, each once however many synthesis attempts the round makes *)
  let oracle_probe_seen : (ExClause.t, OracleProbe.verdict) Map.Poly.t ref =
    ref Map.Poly.empty
  let oracle_probe_first_in_round : string option ref = ref None
  let oracle_probe_printed = ref None
  let oracle_probe_first_reported = ref false
  let oracle_probe_skips_reported : string Hash_set.t = Hash_set.create (module String)

  let oracle_probe (vs : VersionSpace.t) (clause : ExClause.t) =
    match vs.VersionSpace.oracle with
    | None ->
        if Hash_set.strict_add oracle_probe_skips_reported "none" |> Result.is_ok
        then
          Stdlib.prerr_endline
            "[oracle-probe] no oracle solution is loaded (set load_oracle_sol)"
    | Some (_, sol) ->
        if !oracle_probe_round <> !current_round then (
          oracle_probe_round := !current_round;
          oracle_probe_seen := Map.Poly.empty;
          oracle_probe_first_in_round := None);
        let oracle =
          Set.fold sol ~init:Map.Poly.empty ~f:(fun acc (pvar, pred) ->
              Map.Poly.set acc ~key:pvar ~data:pred)
        in
        let arity_of pvar =
          Option.map ~f:(Logic.Sort.args_of >> List.length)
          @@ Map.Poly.find (PCSP.Problem.senv_of APCSP.problem)
               (Ident.pvar_to_tvar pvar)
        in
        let paths_of = array_paths_of_sorts in
        let verdict, notes =
          match Map.Poly.find !oracle_probe_memo clause with
          | Some r -> r
          | None ->
              let eval phi =
                let phi = Evaluator.simplify phi in
                if Formula.is_true phi then Some true
                else if Formula.is_false phi then Some false
                  (* a quantifier left over a sequence, or a regular
                     expression, is a query Z3 may not return from within
                     any budget, and the alarm cannot interrupt it: a
                     diagnostic does not ask it *)
                else if Z3Smt.Z3interface.may_not_return phi then None
                else
                  try
                    match
                      Z3Smt.Z3interface.check_valid ~timeout:(Some 2000) ~id
                        vs.VersionSpace.fenv phi
                    with
                    | `Valid -> Some true
                    | `Invalid _ -> Some false
                    | _ -> None
                  with exn when not (Common.Timer.is_async exn) -> None
              in
              let r =
                OracleProbe.check ~eval ~oracle_of:(Map.Poly.find oracle)
                  ~arity_of ~paths_of clause
              in
              oracle_probe_memo := Map.Poly.set !oracle_probe_memo ~key:clause ~data:r;
              (match r with
              | OracleProbe.Violated, notes ->
                  Debug.print
                  @@ lazy
                       (sprintf
                          "[oracle probe] round %d: the oracle solution violates \
                           the example %s\n  offered cells: %s%s"
                          !current_round (ExClause.str_of clause)
                          (OracleProbe.str_of_offered ~arity_of ~paths_of clause)
                          (if List.is_empty notes then ""
                           else "\n  notes: " ^ String.concat ~sep:"; " notes))
              | OracleProbe.Undecided, _ ->
                  Debug.print
                  @@ lazy
                       (sprintf "[oracle probe] undecided on the example %s"
                          (ExClause.str_of clause))
              | OracleProbe.Skipped why, _ ->
                  if Hash_set.strict_add oracle_probe_skips_reported why |> Result.is_ok
                  then Stdlib.prerr_endline ("[oracle-probe] cannot check: " ^ why)
              | OracleProbe.Holds, _ -> ());
              r
        in
        oracle_probe_seen :=
          Map.Poly.set !oracle_probe_seen ~key:clause ~data:verdict;
        match verdict with
        | OracleProbe.Violated ->
            let preds =
              String.concat_map_set ~sep:"," (ExClause.pvs_of clause)
                ~f:Ident.name_of_pvar
            in
            if Option.is_none !oracle_probe_first_in_round then
              oracle_probe_first_in_round := Some preds;
            if not !oracle_probe_first_reported then (
              oracle_probe_first_reported := true;
              Stdlib.prerr_endline
              @@ sprintf
                   "[oracle-probe] first violated example (round %d, predicate(s) \
                    %s): %s\n[oracle-probe]   offered cells: %s%s"
                   !current_round preds (ExClause.str_of clause)
                   (OracleProbe.str_of_offered ~arity_of ~paths_of clause)
                   (if List.is_empty notes then ""
                    else "\n[oracle-probe]   notes: " ^ String.concat ~sep:"; " notes))
        | _ -> ()

  (* the round's tally, printed when it has changed since it was last printed *)
  let oracle_probe_report () =
    let line =
      let count f = Map.Poly.count !oracle_probe_seen ~f in
      let c, v, u, k =
        ( count (function OracleProbe.Skipped _ -> false | _ -> true),
          count (function OracleProbe.Violated -> true | _ -> false),
          count (function OracleProbe.Undecided -> true | _ -> false),
          count (function OracleProbe.Skipped _ -> true | _ -> false) )
      in
      sprintf
        "[oracle-probe] round %d: examples checked %d, violated %d, undecided \
         %d, skipped %d%s"
        !oracle_probe_round c v u k
        (match !oracle_probe_first_in_round with
        | None -> ""
        | Some p -> "; first violated on " ^ p)
    in
    if not (Option.equal String.equal (Some line) !oracle_probe_printed) then (
      oracle_probe_printed := Some line;
      Stdlib.prerr_endline line)

  let cgen_body ?(incremental = false) ?(temporary_sample = Set.Poly.empty)
      (* every caller now answers this from the instance its [csolve] will
         use ([take_param_cnstrs]); the default is [false] so that a caller
         which forgets adds nothing rather than adding bounds to a solver that
         already holds them *)
      ?(add_param_cnstrs = false) sample (vs : VersionSpace.t)
      ( (temp_param_senv : Logic.sort_env_map),
        (templates : (Ident.tvar, Logic.Sort.t * constr) Map.Poly.t),
        (temp_param_cnstrs :
          ( Ident.tvar,
            (bool * parameter_update_type * Logic.term) Set.Poly.t )
          Map.Poly.t),
        (qualifiers_map : qualifiers_map) ) =
    let templates =
      if true (*ToDo*) then templates
      else
        let pvs = ExClauseSet.pvs_of (Set.union sample temporary_sample) in
        Map.Poly.filter_keys templates ~f:(fun key ->
            Set.mem pvs (Ident.tvar_to_pvar key))
    in
    let tvar_update_map = Map.Poly.map templates ~f:(snd >> fst) in
    let templates =
      Map.Poly.map templates ~f:(fun (sort, (_, term)) -> (sort, term))
    in
    let template_map = Map.Poly.map templates ~f:snd in
    let temporary_constrs =
      Set.Poly.map temporary_sample ~f:(fun clause ->
          if print_log then
            Debug.print
            @@ lazy
                 (sprintf "gen temporary_constrs of temporary example: %s"
                 @@ ExClause.str_of clause);
          let constr =
            let unknowns =
              Set.filter (ExClause.tvs_of clause) ~f:(Map.Poly.mem templates)
            in
            if config.parametric.qsat_clause_constraints then
              Evaluator.simplify
              @@ replace_concrete_clause_with_QSAT vs template_map
                   qualifiers_map unknowns temp_param_senv clause
            else
              constr_of_pex vs template_map qualifiers_map unknowns
                temp_param_senv clause
          in
          if print_log then
            Debug.print
            @@ lazy (sprintf "temporary constr: %s" @@ Formula.str_of constr);
          constr)
    in
    let key_constr_map, key_tvar_update_list_map, key_clause_map =
      Set.fold
        ~init:
          (if incremental then
             (Map.Poly.empty, !ref_key_tvar_update_list_map, !ref_key_clause_map)
           else (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty))
        sample
        ~f:(fun maps clause ->
          (* REACHABLE ON THE DEFAULT PATH, and unchanged there. The body below
             is the fold's former body verbatim; it is named so that the celled
             route can fold it over the several clauses one example becomes.
             With [celled_examples] at 0 it is applied exactly once per clause,
             as before. *)
          let update
              (key_constr_map, key_tvar_update_list_map, key_clause_map)
              (clause : ExClause.t) =
            let clause_started = Common.Clock.now_float () in
            if config.oracle_example_probe then oracle_probe vs clause;
            if print_log then
              Debug.print
              @@ lazy
                   (sprintf "gen constr of example: %s" @@ ExClause.str_of clause);
            (*let templates =
                  Map.Poly.mapi templates ~f:(fun ~key:tvar ~data:(sort, term) ->
                      let hole_qualifiers_map =
                        Map.Poly.find_exn qualifiers_map tvar
                      in
                      let hole_template_map =
                        hole_template_map_of hole_qualifiers_map
                          (Logic.Sort.args_of sort) ~f:(fun _senv -> Fn.id)
                      in
                      let sargs =
                        Logic.sort_env_list_of_sorts @@ Logic.Sort.args_of sort
                      in
                      ( sort,
                        Evaluator.simplify
                        @@ Logic.ExtTerm.to_old_formula Map.Poly.empty
                             (Map.force_merge temp_param_senv
                                (Map.Poly.of_alist_exn sargs))
                             (Logic.ExtTerm.subst hole_template_map term)
                             (List.map ~f:Logic.ExtTerm.of_old_term
                             @@ Term.of_sort_env
                             @@ List.map
                                  ~f:(fun (x, s) ->
                                    (x, Logic.ExtTerm.to_old_sort s))
                                  sargs) ))
                in
                Debug.print
                @@ lazy
                     (sprintf "templates: %s"
                     @@ String.concat_map_list ~sep:"\n" (Map.to_alist templates)
                          ~f:(fun (x, (_s, t)) ->
                            sprintf "%s: %s" (Ident.name_of_tvar x)
                              (Formula.str_of t)));*)
            let unknowns =
              Set.filter (ExClause.tvs_of clause) ~f:(Map.Poly.mem templates)
            in
            let update_map =
              List.concat_map ~f:(fun tvar ->
                  row_labels_of clause tvar
                    (Map.Poly.find_exn tvar_update_map tvar))
              @@ Set.to_list
              @@ Set.union unknowns
                   (Set.Poly.map (ExClause.pvs_of clause) ~f:Ident.pvar_to_tvar)
            in
            let key = get_key () in
            let constr =
              let constr, string_free =
                constr_of_pex_hinted vs template_map qualifiers_map unknowns
                  temp_param_senv clause
              in
              let constr =
                if config.parametric.seq_exist_instances <= 0 then constr
                else
                  CgenProfile.time 6 (fun () ->
                  Ast.SeqExistInst.rewrite
                    ~max_instances:config.parametric.seq_exist_instances constr)
              in
              incr CgenProfile.clauses;
              (*Z3Smt.Z3interface.simplify ~id (LogicOld.get_fenv ())
              @@*)
              (* [string_free] answers the question below without a traversal
                 where the constraint was assembled from shared pieces whose
                 own answers are known; it is never [true] where the question
                 would answer [true] *)
              if
                CgenProfile.time 7 (fun () -> (not string_free)
                && (if StringMention.may_mention constr then
                      Set.exists
                        (Formula.term_sort_env_of constr)
                        ~f:(snd >> Term.is_string_sort)
                      || Set.exists (Formula.funsyms_of constr) ~f:(function
                           | T_string.StrConst _ -> true
                           | _ -> false)
                    else (
                      if PropLogic.Formula.crosscheck then
                        StringMention.crosscheck constr;
                      false)))
              then
                (* ite expressions are eliminated if string theory is involved *)
                (* this causes a significant performance degradation when applied to other theories *)
                Evaluator.simplify @@ Formula.elim_ite constr
              else
                (* [constr] is already simplified; a second pass over it was
                   measured to change nothing on 49,405 constraints while costing
                   17% of constraint generation.  Only the [elim_ite] branch has
                   new structure to simplify.  Skipping the pass renames the
                   fresh variables allocated afterwards, which moves individual
                   CEGIS runs either way but not the aggregate (118 CHC files:
                   wall 0.91x, iterations 622 to 552, the same-binary control at
                   0.97x). *)
                constr
            in
            let constr =
              if
                not
                  (config.per_example_sorts
                  || config.separate_conflicting_carriers
                     && carrier_separated clause)
              then constr
              else
                let svs = Formula.svs_of constr in
                if Set.is_empty svs then constr
                else
                  Datatype.with_changed_members_renamed
                    (fun name -> sprintf "%s_ex_%s" name key)
                  @@ fun () ->
                  Formula.subst_sorts
                    (Map.Poly.of_alist_exn
                    @@ List.map (Set.to_list svs) ~f:(fun sv ->
                           ( sv,
                             Sort.SVar
                               (Ident.Svar
                                  (sprintf "%s_ex_%s" (Ident.name_of_svar sv) key))
                           )))
                    constr
            in
            if RLCfg.config.enable && RLCfg.config.show_unsat_core then (
              RLConfig.with_lock (fun () ->
              Debug.print_stdout
              @@ lazy
                   (sprintf "labeled constraint: %s"
                   @@ Yojson.Safe.to_string
                   @@ lc_to_yojson { label = key; constr = Formula.str_of constr }
                   );
              ()));
            if print_log then
              Debug.print
              @@ lazy (sprintf "** constr: [%s] %s" key (Formula.str_of constr));
            (if
               Lazy.force SharingCensus.on
               && Set.exists
                    (Set.union clause.ExClause.positive clause.ExClause.negative)
                    ~f:holds_exact_step_index
             then
               SharingCensus.run
                 ~label:
                   (sprintf "constraint, %d positive, %d negative"
                      (Set.length clause.ExClause.positive)
                      (Set.length clause.ExClause.negative))
                 constr);
            (if Lazy.force CgenProfile.on then
               let d =
                 Time_float.Span.to_sec
                   (Time_float.diff (Common.Clock.now_float ()) clause_started)
               in
               if Float.(d >= 2.) then
                 Stdlib.prerr_endline
                 @@ sprintf
                      "[cgen-profile] slow clause %.3f s: %d positive, %d negative atoms, constraint size %d"
                      d
                      (Set.length clause.ExClause.positive)
                      (Set.length clause.ExClause.negative)
                      (Formula.ast_size constr));
            ( Map.Poly.add_exn key_constr_map ~key ~data:constr,
              Map.Poly.add_exn key_tvar_update_list_map ~key ~data:update_map,
              Map.Poly.add_exn key_clause_map ~key ~data:clause )
          in
          if config.celled_examples <= 0 then update maps clause
          else
            (* one clause becomes several, each with its own concrete cells *)
            List.fold ~init:maps ~f:update
            @@ (fun l -> CgenProfile.celled := !CgenProfile.celled + List.length l; l)
            @@ CgenProfile.time 0 @@ fun () -> CellArray.expand_if_celled
                 ~celled:(template_has_cells template_map)
                 ~expand:
                   (celled_clauses_of ~qualifiers_map
                      ~num:config.celled_examples template_map)
                 clause)
    in
    if config.oracle_example_probe && Option.is_some vs.VersionSpace.oracle then
      oracle_probe_report ();
    let key_constr_map, key_tvar_update_list_map =
      (* the fn-predicate and template-parameter bounds constraints are
         asserted once per (incremental) SMT instance: by default on the first
         call after the templates were (re)initialized, which serves the default
         instance; a caller using another instance must ask for them itself *)
      if add_param_cnstrs then
        let key_constr_map, key_tvar_update_list_map =
          (* The fn-goal constraint is asserted in parts, each under its own
             tracking key labelled with the fn unknowns it concerns, so that an
             unsat core names (and the update grows) only those unknowns.

             Contract: the conjunction of the parts is equivalent to the
             constraint asserted as one formula, [forall uni. eqs => phi] for
             every fn-goal clause [neg => phi]; only the granularity of the
             unsat core changes.  Argument: [eqs => C1 /\ ... /\ Cn] is
             [(eqs => C1) /\ ... /\ (eqs => Cn)], and both the substitution and
             the universal closure distribute over a conjunction (a variable a
             conjunct does not mention is closed over vacuously).

             Labels: a conjunct is labelled with the fn unknowns whose result
             variable it mentions; the conjuncts mentioning none share one part
             labelled with all of the clause's fn unknowns, as the whole
             constraint was.  With one key for the whole constraint every core
             naming it grew every fn unknown's template, and each grown query
             was larger again: the per-unknown Skolem template copies of one
             clause multiplied with each refinement. *)
          let parts =
            CgenProfile.time 14 @@ fun () ->
            if Stdlib.(config.parametric.fn_goal_constraint = Config.Omit) then
              []
            else if
              Map.Poly.existsi templates ~f:(fun ~key ~data:_ ->
                  match
                    Map.Poly.find (PCSP.Problem.kind_map_of APCSP.problem) key
                  with
                  | Some k -> Kind.(is_int_fun k || is_real_fun k || is_regex k)
                  | _ -> false)
            then []
            else
              let fn_templates =
                CgenProfile.time 15 @@ fun () ->
                Map.Poly.filter_mapi templates
                  ~f:(fun ~key:tvar ~data:(sort, term) ->
                    match
                      Map.Poly.find
                        (PCSP.Problem.kind_map_of APCSP.problem)
                        tvar
                    with
                    | Some k when Kind.is_fn k ->
                        let hole_qualifiers_map =
                          Map.Poly.find_exn qualifiers_map tvar
                        in
                        let hole_template_map =
                          hole_template_map_of hole_qualifiers_map
                            (Logic.Sort.args_of sort) ~f:(fun _senv -> Fn.id)
                        in
                        Some (sort, Logic.ExtTerm.subst hole_template_map term)
                    | _ -> None)
              in
              if Lazy.force CgenProfile.on then (
                CgenProfile.fn_templ_n := Map.Poly.length fn_templates;
                CgenProfile.fn_templ_size :=
                  Map.Poly.fold fn_templates ~init:0
                    ~f:(fun ~key:_ ~data:(_, t) acc ->
                      acc + Logic.ExtTerm.ast_size t));
              List.concat_map
                (Set.to_list (PCSP.Problem.clauses_of APCSP.problem))
                ~f:(fun (uni_senv, pos, neg, phi) ->
                       if
                         FnGoalClosure.is_fn_goal_clause
                           ~is_fn:(fun tvar ->
                             match
                               Map.Poly.find
                                 (PCSP.Problem.kind_map_of APCSP.problem)
                                 tvar
                             with
                             | Some k -> Kind.is_fn k
                             | _ -> false)
                           (pos, neg)
                       then (
                         if false then
                           Debug.print
                           @@ lazy
                                (sprintf "fn clause: %s"
                                   (Clause.str_of
                                      (PCSP.Problem.senv_of APCSP.problem)
                                      (uni_senv, pos, neg, phi)));
                         (* an fn atom [F(a)] to [(r, t)], [r = t] being the
                            atom with [F]'s template substituted *)
                         if Lazy.force CgenProfile.on then (
                           incr CgenProfile.fn_clauses;
                           incr CgenProfile.fn_gen;
                           CgenProfile.fn_atoms :=
                             !CgenProfile.fn_atoms + Set.length neg);
                         let fngoal_conv0 =
                                    ( Logic.ExtTerm.subst
                                        (Map.Poly.map fn_templates ~f:snd)
                                    >> Logic.ExtTerm.to_old_fml Map.Poly.empty
                                         (Map.force_merge uni_senv
                                            temp_param_senv)
                                    >> Formula.let_atom >> fst
                                    >> Atom.let_psym_app
                                    >> function
                                      | T_bool.Eq, [ Term.Var (x, _s, _); t ], _
                                        ->
                                          if false then
                                            Debug.print
                                            @@ lazy
                                                 (sprintf "fn pred sub: %s = %s"
                                                    (Ident.name_of_tvar x)
                                                    (Term.str_of t));
                                          (x, t)
                                      | _ -> assert false )
                         in
                         let fngoal_conv a =
                           CgenProfile.time 16 (fun () -> fngoal_conv0 a)
                         in
                         let eqs, sub =
                           let map =
                             Set.to_list @@ Set.Poly.map neg ~f:fngoal_conv
                           in
                           List.fold ~init:([], Map.Poly.empty)
                             ~f:(fun (eqs, map) -> function
                             | [] -> assert false
                             | (x, t) :: xtss ->
                                 let ys =
                                   List.map xtss ~f:(fun _ ->
                                       Ident.mk_fresh_tvar ())
                                 in
                                 let s = Term.sort_of t in
                                 let ytss =
                                   (x, t)
                                   :: List.map2_exn ys xtss ~f:(fun y (_, s) ->
                                       (y, s))
                                 in
                                 ( eqs
                                   @ List.map ys ~f:(fun y ->
                                       Formula.eq (Term.mk_var x s)
                                         (Term.mk_var y s)),
                                   Map.force_merge map
                                     (Map.Poly.of_alist_exn ytss) ))
                           @@ List.classify
                                (fun (x1, _) (x2, _) -> Ident.tvar_equal x1 x2)
                                map
                         in
                         if Lazy.force CgenProfile.on then
                           Map.Poly.iteri sub ~f:(fun ~key:x ~data:t ->
                               let c =
                                 CgenProfile.census
                                   (Formula.eq (Term.mk_var x (Term.sort_of t)) t)
                               in
                               Stdlib.prerr_endline
                               @@ sprintf "[fn-templ-census] gen %d var %s eqs %d term-size %d ite %d atoms-in-conds %d case %d copies %d"
                                    !CgenProfile.fn_gen (Ident.name_of_tvar x)
                                    (List.length eqs) (Term.ast_size t) c.ites
                                    (c.atoms - 1) c.cases c.lift_bound);
                         let tvs =
                           Set.Poly.filter_map neg
                             ~f:
                               ( Logic.Term.let_apps >> function
                                 | Var (tvar, _), [ Var _ ] -> (
                                     match
                                       Map.Poly.find
                                         (PCSP.Problem.kind_map_of APCSP.problem)
                                         tvar
                                     with
                                     | Some k ->
                                         if Kind.is_fn k then Some tvar
                                         else None
                                     | _ -> None)
                                 | _ -> None )
                         in
                         (* the clause's variables the substitution left are
                            universal in the clause; free here they would be
                            existential to the solver *)
                         let close fml =
                           match config.parametric.fn_goal_constraint with
                           | Config.Universal ->
                               FnGoalClosure.close ~uni_senv fml
                           | Config.Existential | Config.Omit -> fml
                         in
                         (* the census's view of the last [Substitute] part:
                            the part before and after substitution *)
                         let census_pre = ref None in
                         let census_largest = ref (0, None) in
                         let rec part c =
                           let r = CgenProfile.time 17 (fun () -> part0 c) in
                           if Lazy.force CgenProfile.on then (
                             incr CgenProfile.fn_parts;
                             let size_r = Formula.ast_size r in
                             CgenProfile.fn_part_size :=
                               !CgenProfile.fn_part_size + size_r;
                             let is_res x = Map.Poly.mem sub x in
                             let cr = CgenProfile.census r in
                             let pre =
                               match !census_pre with
                               | None -> "pre - | subst -"
                               | Some (fml, s) ->
                                   let cf = CgenProfile.census ~is_res fml in
                                   let cs = CgenProfile.census s in
                                   sprintf "res-occ %d pre %s | subst %s"
                                     cf.res_occ
                                     (CgenProfile.str_of_census
                                        (Formula.ast_size fml) cf)
                                     (CgenProfile.str_of_census
                                        (Formula.ast_size s) cs)
                             in
                             if Lazy.force SharingCensus.on
                                && size_r > fst !census_largest then
                               census_largest :=
                                 (size_r, Some (r, Option.map ~f:snd !census_pre));
                             census_pre := None;
                             Stdlib.prerr_endline
                             @@ sprintf "[fn-part-census] gen %d part %d %s | simp %s"
                                  !CgenProfile.fn_gen !CgenProfile.fn_parts pre
                                  (CgenProfile.str_of_census size_r cr));
                           r
                         and part0 c =
                           let fml =
                             Formula.mk_imply (Formula.and_of eqs) c
                           in
                           match config.parametric.fn_goal_result with
                           | Config.Substitute ->
                               let s = Formula.subst sub fml in
                               if Lazy.force CgenProfile.on then
                                 census_pre := Some (fml, s);
                               close
                               @@ Evaluator.simplify (*@@ Formula.elim_ite*)
                               @@ s
                           | Config.Bind ->
                               (* [fn_goal_result] in Config: each result
                                  variable the part mentions is renamed to a
                                  variable private to the part and equated
                                  with its template; one not mentioned is
                                  dropped, since [exists r'. r' = t] and
                                  [forall r'. r' = t => true] add nothing *)
                               let fv = Formula.tvs_of fml in
                               let binds =
                                 Map.Poly.fold sub ~init:[]
                                   ~f:(fun ~key:x ~data:t acc ->
                                     if Set.mem fv x then
                                       (x, Ident.mk_fresh_tvar (), t) :: acc
                                     else acc)
                               in
                               let ren =
                                 Map.Poly.of_alist_exn
                                 @@ List.map binds ~f:(fun (x, x', t) ->
                                     (x, Term.mk_var x' (Term.sort_of t)))
                               in
                               let defs =
                                 Formula.and_of
                                 @@ List.map binds ~f:(fun (_, x', t) ->
                                     Formula.eq
                                       (Term.mk_var x' (Term.sort_of t))
                                       t)
                               in
                               let body = Formula.subst ren fml in
                               (match
                                  config.parametric.fn_goal_constraint
                                with
                               | Config.Universal ->
                                   close
                                   @@ Formula.mk_forall_if_bounded
                                        (List.map binds ~f:(fun (_, x', t) ->
                                             (x', Term.sort_of t)))
                                   @@ Evaluator.simplify
                                   @@ Formula.mk_imply defs body
                               | Config.Existential | Config.Omit ->
                                   Evaluator.simplify
                                   @@ Formula.mk_and defs body)
                         in
                         let ret_of =
                           List.filter_map (Set.to_list neg) ~f:(fun a ->
                               match Logic.Term.let_apps a with
                               | Var (tvar, _), _ when Set.mem tvs tvar ->
                                   Some (tvar, fst (fngoal_conv a))
                               | _ -> None)
                         in
                         let with_ret, without =
                           List.partition_map
                             (Formula.conjuncts_list_of
                             @@ Logic.ExtTerm.to_old_fml
                                  (PCSP.Problem.senv_of APCSP.problem)
                                  uni_senv phi)
                             ~f:(fun c ->
                               let fv = Formula.tvs_of c in
                               let ts =
                                 Set.Poly.of_list
                                 @@ List.filter_map ret_of ~f:(fun (tv, r) ->
                                     if Set.mem fv r then Some tv else None)
                               in
                               if Set.is_empty ts then Either.Second c
                               else Either.First (part c, ts))
                         in
                         let parts =
                           with_ret
                           @ (if List.is_empty without then []
                              else [ (part (Formula.and_of without), tvs) ])
                         in
                         (* the sharing census interns every node of the
                            largest part, tens of millions after a few
                            widenings, so it has its own switch *)
                         (if Lazy.force CgenProfile.on
                             && Lazy.force SharingCensus.on then
                            match !census_largest with
                            | _, Some (r, s) ->
                                Option.iter s ~f:(fun s ->
                                    SharingCensus.run
                                      ~label:
                                        (sprintf "fn-part-largest-subst gen %d"
                                           !CgenProfile.fn_gen)
                                      s);
                                SharingCensus.run
                                  ~label:
                                    (sprintf "fn-part-largest-simp gen %d"
                                       !CgenProfile.fn_gen)
                                  r
                            | _, None -> ());
                         parts)
                       else [])
          in
          List.fold parts ~init:(key_constr_map, key_tvar_update_list_map)
            ~f:(fun (key_constr_map, key_tvar_update_list_map) (constr, tvs) ->
              if Formula.is_true constr then
                (key_constr_map, key_tvar_update_list_map)
              else
                let key = get_key () in
                if print_log then
                  Debug.print
                  @@ lazy
                       (sprintf "** fn pred constr: [%s] %s" key
                          (Formula.str_of constr));
                ( Map.Poly.add_exn key_constr_map ~key ~data:constr,
                  Map.Poly.add_exn key_tvar_update_list_map ~key
                    ~data:
                      (Set.to_list
                      @@ Set.Poly.map tvs ~f:(fun tvar -> (tvar, Shape))) ))
        in
        CgenProfile.time 18 @@ fun () ->
        Map.Poly.fold temp_param_cnstrs
          ~init:(key_constr_map, key_tvar_update_list_map)
          ~f:(fun ~key:tvar ~data (key_constr_map, key_tvar_update_list_map) ->
            Set.fold ~init:(key_constr_map, key_tvar_update_list_map) data
              ~f:(fun
                  (key_constr_map, key_tvar_update_list_map)
                  (is_hard, update_label, cnstr)
                ->
                let param_constr =
                  Evaluator.simplify
                  @@ Logic.ExtTerm.to_old_fml Map.Poly.empty temp_param_senv
                       cnstr
                in
                if
                  Formula.is_true param_constr
                  || (not is_hard)
                     &&
                     match Map.Poly.find templates tvar with
                     | None -> false (*ToDo*)
                     | Some (s, _) ->
                         List.length (Logic.Sort.args_of s)
                         >= threshold_ignore_bounds_constrs
                then (key_constr_map, key_tvar_update_list_map)
                else
                  let key = get_key () in
                  if Lazy.force CgenProfile.on then (
                    incr CgenProfile.bounds_n;
                    CgenProfile.bounds_size :=
                      !CgenProfile.bounds_size + Formula.ast_size param_constr);
                  if RLCfg.config.enable && RLCfg.config.show_unsat_core then (
                    RLConfig.with_lock (fun () ->
                    Debug.print_stdout
                    @@ lazy
                         (sprintf "labeled bounds constraint: %s"
                         @@ Yojson.Safe.to_string
                         @@ lc_to_yojson
                              {
                                label = key;
                                constr = Formula.str_of param_constr;
                              });
                    ()));
                  if print_log then
                    Debug.print
                    @@ lazy
                         (sprintf "** bounds constr: [%s] %s" key
                            (Formula.str_of param_constr));
                  ( Map.Poly.add_exn key_constr_map ~key ~data:param_constr,
                    Map.Poly.add_exn key_tvar_update_list_map ~key
                      ~data:[ (tvar, update_label) ] )))
      else (key_constr_map, key_tvar_update_list_map)
    in
    let key_constr_map =
      if true then key_constr_map
      else
        let phi = UTermEnv.to_formula vs.uenv in
        if Formula.is_true phi then key_constr_map
        else if
          Map.Poly.exists key_constr_map ~f:(fun phi1 ->
              Stdlib.(Formula.str_of phi1 = Formula.str_of phi))
        then key_constr_map
        else
          let key = get_key () in
          if print_log then
            Debug.print
            @@ lazy (sprintf "uterm_constr %s: %s" key (Formula.str_of phi));
          Map.Poly.add_exn key_constr_map ~key ~data:phi
    in
    if incremental then (
      ref_key_tvar_update_list_map := key_tvar_update_list_map;
      ref_key_clause_map := key_clause_map);
    Debug.print @@ lazy "constraints generated";
    ( temporary_constrs,
      key_constr_map,
      key_tvar_update_list_map,
      key_clause_map,
      templates,
      tvar_update_map,
      temp_param_senv,
      qualifiers_map )

  (* [cgen_body] with the per-atom memo active for exactly its duration, and
     inside one datatype-conversion scope ([Logic.ExtTerm.with_shared_datatype_conversion]):
     every term and formula conversion between the two representations the
     call makes -- one per literal of a shared-parameter reading, one per
     clause constraint, one per qualifier share -- reuses the datatype values
     already converted instead of converting each datatype graph again.  The
     scope's contract is that sharing changes no result (a conversion is a
     function of its argument and datatype values are immutable), so the
     constraints are the same values; only the time differs.  Measured on a
     Thrust input whose clauses carry nested tuple, reference and option
     datatypes, the datatype conversion was about a sixth of constraint
     generation.  It also runs inside one scope of
     [Evaluator.with_check_simplify_memo], whose contract is likewise that
     every cell of a truth-table row added here gets the value it gets
     without it: the rows added in one call evaluate the same instantiated
     qualifiers again and again, and the scope simplifies each once. *)
  let cgen ?incremental ?temporary_sample ?add_param_cnstrs sample vs arg =
    Logic.ExtTerm.with_shared_datatype_conversion @@ fun () ->
    Evaluator.with_check_simplify_memo @@ fun () ->
    atom_constr_memo := Some (ref Map.Poly.empty);
    hole_naming :=
      if config.cells.step_exact_name_groups then Some (HoleNaming.create ())
      else None;
    Hashtbl.clear template_shape_ok;
    Hashtbl.clear guard_entries;
    CgenProfile.reset ();
    (* the call's start on the phase-time clock, so that a generation still
       running when the run is killed is placed and told apart *)
    if Lazy.force CgenProfile.on then
      Stdlib.prerr_endline
      @@ sprintf "[cgen-profile] start at %.2f incremental %b"
           (Common.PhaseTime.now () -. Common.PhaseTime.t0)
           (Option.value incremental ~default:false);
    let t0 = Common.Clock.now_float () in
    let draws0 = !cell_random_draws in
    Exn.protect
      ~finally:(fun () -> atom_constr_memo := None; hole_naming := None;
        if Lazy.force CgenProfile.on then
          Stdlib.prerr_endline
          @@ sprintf "[cgen-profile] cell sampler draws %d"
               (!cell_random_draws - draws0);
        CgenProfile.report ~incremental:(Option.value incremental ~default:false)
          (Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) t0)))
      ~f:(fun () ->
        Common.PhaseTime.with_phase "cgen" (fun () ->
            cgen_body ?incremental ?temporary_sample ?add_param_cnstrs sample vs
              arg))

  (* Reusing the constraints across a timeout-only rebuild
     ([timeout_rebuild_reuses_constraints]).

     A synthesis question that ran out of its budget teaches nothing, so the
     rebuild it leads to regenerates the templates from the same hypothesis
     spaces and the constraints from the same examples, and asks the same
     question again under template parameters drawn afresh.  The constraint
     generation is the costly part of that cycle (40-50 s over 281 examples
     on one liveness input, where the cycle repeated until the run's end), and
     what it changes is the names.

     [timeout_reuse_store] holds the output of the generations the default
     solver's question was built from since that solver was renewed, with the
     templates and the sample they were generated for.  It starts at the first
     generation into the renewed solver, over the whole sample (nothing
     generated incrementally before it), with the parameter bounds included,
     no random cell draw made during it, and no partial-solution solver to
     fill.  Each later generation into the same solver is added to it -- the
     union of the samples, the union of the outputs, whose keys are distinct
     because every key is drawn afresh -- when it is made under the very same
     templates (physically equal), over exactly the examples not yet in the
     store (the previous sample is the stored one), without the parameter
     bounds (already among the stored constraints) and without a random cell
     draw; any other generation into the same solver drops the store.  Why the
     later generations: a round that answers adds its examples by an
     incremental generation, so after a few rounds the question is the sum of
     several, and keeping only the first made the first timeout-only rebuild
     regenerate the whole sum -- 484 examples in 35 s, 603 in 174 s, on one
     liveness input.

     Contract of the accumulation: constraint generation is a function of the
     templates and each example alone (the memo tables of one call only share
     work; a fresh name drawn for one example is bound inside that example's
     constraint), so the output of a generation over a union of samples is the
     union of the outputs over the parts, up to the names generation draws.

     A timeout-only rebuild whose new templates equal the stored ones up to a
     renaming of names private to each side ([templates_renaming]) hands the
     stored constraints, renamed, to the renewed solver instead of generating
     them again ([take_timeout_reuse]).

     Contract (exactness): the constraints handed over are those the stored
     generation produced with each private name of the old templates replaced
     by its counterpart in the new ones, over the same examples; constraint
     generation is a function of the templates and the examples up to the
     names it draws itself, so these are the constraints a fresh generation
     would produce, up to those names.  The new templates, not the old, become
     the current ones, so every table the rebuild updated (truth-table
     columns, certificate templates) agrees with them.  This is checked, not
     only argued: with COAR_TIMEOUT_REUSE_CHECK=1 every reuse also generates
     the constraints afresh and prints one [timeout-reuse-check] line saying
     whether the two agree up to fresh names. *)
  let timeout_reuse_store = ref None (* global-ok: one functor application per solve *)
  let timeout_reuse_pending = ref None (* global-ok: one functor application per solve *)

  let timeout_reuse_check_on =
    lazy
      (match Sys.getenv "COAR_TIMEOUT_REUSE_CHECK" with
      | Some ("" | "0") | None -> false
      | Some _ -> true)

  (* [s] cut into maximal runs of identifier characters and runs of the
     others, in order, each tagged with whether it is an identifier run *)
  let ident_runs s =
    let is_ident c =
      Char.is_alphanum c
      || List.mem [ '_'; '#'; '\''; '.'; '$'; '@'; '!' ] c ~equal:Char.equal
    in
    let n = String.length s in
    let rec go i acc =
      if i >= n then List.rev acc
      else
        let id = is_ident s.[i] in
        let j = ref i in
        while !j < n && Bool.equal (is_ident s.[!j]) id do
          incr j
        done;
        go !j ((id, String.sub s ~pos:i ~len:(!j - i)) :: acc)
    in
    go 0 []

  (* a name of the shape fresh names have: at least one run of digits and at
     least one character that is not a digit, the digits being the counter a
     fresh name draws (["#paramvar12"], ["cell_idx7"], and a name derived from
     a fresh one by a suffix, ["hole728607_y"], which a qualifier hole's
     parameters carry); [Some shape] is the name with each maximal run of
     digits replaced by one ['%'] (not an identifier character, so no name
     has it), and two fresh names may be paired only when their shapes agree *)
  let fresh_shaped tok =
    let n = String.length tok in
    let b = Buffer.create n in
    let digits = ref false and other = ref false in
    String.iteri tok ~f:(fun i c ->
        if Char.is_digit c then (
          digits := true;
          if i = 0 || not (Char.is_digit tok.[i - 1]) then Buffer.add_char b '%')
        else (
          other := true;
          Buffer.add_char b c));
    if !digits && !other then Some (Buffer.contents b) else None

  (* [match_renaming fwd bwd old_s new_s]: whether [new_s] is [old_s] with
     some identifiers renamed, extending the renaming in [fwd] (old to new)
     and its inverse [bwd].  Every identifier met is recorded on both sides,
     unchanged ones as themselves, so a name both sides share at matching
     positions (a function symbol, a variable of the problem) is never
     renamed, and only names of the same fresh shape ([fresh_shaped]) are
     paired.  A consistent swap of two shared names passes here; the caller
     ([templates_renaming]) refuses a pairing that renames a name the other
     side also has.
     A refusal leaves the tables partly extended; the caller then gives up.
     On a refusal [why] is set to the first token pair that refused it and
     the kind of refusal: [text] (two different non-identifier runs, or an
     identifier against a non-identifier run), [not-fresh] (two different
     identifiers not both of one fresh shape and prefix), [conflict] (a pair
     contradicting one already recorded, which is printed beside it) or
     [length] (one side ran out of tokens first). *)
  let match_renaming ?(why = ref None) fwd bwd old_s new_s =
    let refuse kind a b =
      why := Some (sprintf "%s old=%S new=%S" kind a b);
      false
    in
    let record a b =
      let ok tbl k v =
        match Hashtbl.find tbl k with
        | Some v' -> String.equal v v'
        | None ->
            Hashtbl.set tbl ~key:k ~data:v;
            true
      in
      if ok fwd a b && ok bwd b a then true
      else
        refuse
          (sprintf "conflict(recorded %s->%s, %s<-%s)" a
             (Option.value ~default:"-" (Hashtbl.find fwd a))
             b
             (Option.value ~default:"-" (Hashtbl.find bwd b)))
          a b
    in
    let rec go = function
      | [], [] -> true
      | (ia, a) :: ra, (ib, b) :: rb when Bool.equal ia ib ->
          (if not ia then String.equal a b || refuse "text" a b
           else if String.equal a b then record a b
           else
             match (fresh_shaped a, fresh_shaped b) with
             | Some pa, Some pb when String.equal pa pb -> record a b
             | _ -> refuse "not-fresh" a b)
          && go (ra, rb)
      | (_, a) :: _, (_, b) :: _ -> refuse "text" a b
      | (_, a) :: _, [] -> refuse "length" a ""
      | [], (_, b) :: _ -> refuse "length" "" b
    in
    go (ident_runs old_s, ident_runs new_s)

  (* [s] with every identifier [fwd] renames replaced *)
  let apply_renaming_str fwd s =
    String.concat
    @@ List.map (ident_runs s) ~f:(fun (id, tok) ->
        if id then Option.value ~default:tok (Hashtbl.find fwd tok) else tok)

  (* [templates_renaming old_t new_t]: the renaming of names private to each
     side under which [new_t] is [old_t], if there is one, as a map from old
     to new names (only the names that change).  Decided on the printed
     forms: the templates of each predicate (key, sort, term, and the
     template's update label compared as a value) and its qualifiers (hole
     and selector names, environment and formula; not the truth-table column,
     which a renamed qualifier occupies afresh) fix the renaming in their own
     order; the parameter constraints and the parameter sorts, which sets and
     maps keyed by names would list in a name-dependent order, are then
     compared as sorted lists after renaming.  [Error (part, detail)]
     whenever anything differs otherwise, which only gives the reuse up:
     [part] names the first component that differed -- [template-keys],
     [qualifier-keys], [constraint-keys] (the predicates or parameters
     present), [template-update], [template-sort], [template-term],
     [qualifier-count], [qualifier], [shared-name-renamed] (a pairing that
     renames a name the other side also has), [parameter-constraints],
     [parameter-sorts] -- and [detail] the predicate and the first token pair
     or element that differed, for a trace. *)
  let templates_renaming
      ((old_senv, old_tmpl, old_cnstrs, old_quals) : shaped_templates)
      ((new_senv, new_tmpl, new_cnstrs, new_quals) : shaped_templates) =
    let fwd = Hashtbl.create (module String) in
    let bwd = Hashtbl.create (module String) in
    let keys_diff m1 m2 =
      let k1 = Map.Poly.keys m1 and k2 = Map.Poly.keys m2 in
      if List.equal Ident.tvar_equal k1 k2 then None
      else
        let names ks = String.concat ~sep:"," (List.map ks ~f:Ident.name_of_tvar) in
        let only a b =
          names (List.filter a ~f:(fun k -> not (List.mem b k ~equal:Ident.tvar_equal)))
        in
        Some
          (sprintf "old %d new %d; only-old [%s] only-new [%s]" (List.length k1)
             (List.length k2) (only k1 k2) (only k2 k1))
    in
    let str_of_quals quals =
      String.concat ~sep:";"
      @@ List.map quals ~f:(fun (hole, sels) ->
          Ident.name_of_tvar hole ^ "{"
          ^ String.concat ~sep:","
              (List.map sels ~f:(fun (sel, (_qi, env, phi)) ->
                   sprintf "%s:%s:%s" (Ident.name_of_tvar sel)
                     (str_of_sort_env_list Term.str_of_sort env)
                     (Formula.str_of phi)))
          ^ "}")
    in
    (* the first position at which two sorted lists differ, as a detail *)
    let first_sorted_diff olds news =
      let rec go i = function
        | a :: ra, b :: rb ->
            if String.equal a b then go (i + 1) (ra, rb)
            else sprintf "at %d: old=%S new=%S" i a b
        | a :: _, [] -> sprintf "at %d: old=%S new=(end)" i a
        | [], b :: _ -> sprintf "at %d: old=(end) new=%S" i b
        | [], [] -> "equal"
      in
      sprintf "old %d new %d; %s" (List.length olds) (List.length news)
        (go 0 (olds, news))
    in
    let ( let* ) r f = match r with Ok x -> f x | Error e -> Error e in
    let check_keys part m1 m2 =
      match keys_diff m1 m2 with
      | None -> Ok ()
      | Some d -> Error (part, d)
    in
    let* () = check_keys "template-keys" old_tmpl new_tmpl in
    let* () = check_keys "qualifier-keys" old_quals new_quals in
    let* () = check_keys "constraint-keys" old_cnstrs new_cnstrs in
    let* () =
      List.fold2_exn (Map.Poly.to_alist old_tmpl) (Map.Poly.data new_tmpl)
        ~init:(Ok ())
        ~f:(fun acc (pvar, (s1, (u1, t1))) (s2, (u2, t2)) ->
          let* () = acc in
          let pred = Ident.name_of_tvar pvar in
          let why = ref None in
          let detail () =
            sprintf "%s: %s" pred (Option.value ~default:"-" !why)
          in
          if not (Stdlib.( = ) u1 u2) then
            Error ("template-update", pred ^ ": update labels differ")
          else if
            not
              (match_renaming ~why fwd bwd (Logic.ExtTerm.str_of_sort s1)
                 (Logic.ExtTerm.str_of_sort s2))
          then Error ("template-sort", detail ())
          else if
            not
              (match_renaming ~why fwd bwd (Logic.ExtTerm.str_of t1)
                 (Logic.ExtTerm.str_of t2))
          then Error ("template-term", detail ())
          else Ok ())
    in
    let* () =
      List.fold2_exn (Map.Poly.to_alist old_quals) (Map.Poly.data new_quals)
        ~init:(Ok ())
        ~f:(fun acc (pvar, q1) q2 ->
          let* () = acc in
          let pred = Ident.name_of_tvar pvar in
          let why = ref None in
          if List.length q1 <> List.length q2 then
            Error
              ( "qualifier-count",
                sprintf "%s: old %d new %d holes" pred (List.length q1)
                  (List.length q2) )
          else if
            not (match_renaming ~why fwd bwd (str_of_quals q1) (str_of_quals q2))
          then
            Error
              ("qualifier", sprintf "%s: %s" pred (Option.value ~default:"-" !why))
          else Ok ())
    in
    (* a renamed name must be private to its side: an old name that also
       occurs in the new templates, or a new one that also occurs in the old,
       would make the pairing a permutation of shared names (two names
       swapped consistently passes [match_renaming]), not a renaming of
       private ones *)
    let* () =
      match
        Hashtbl.fold fwd ~init:None ~f:(fun ~key ~data acc ->
            match acc with
            | Some _ -> acc
            | None ->
                if String.equal key data then None
                else if Hashtbl.mem bwd key || Hashtbl.mem fwd data then
                  Some (sprintf "old=%S new=%S" key data)
                else None)
      with
      | None -> Ok ()
      | Some d -> Error ("shared-name-renamed", d)
    in
    let cnstr_strs ren m =
      List.concat_map (Map.Poly.to_alist m) ~f:(fun (tvar, set) ->
          List.map (Set.to_list set) ~f:(fun (hard, upd, term) ->
              ( ren
                  (sprintf "%s %b %s" (Ident.name_of_tvar tvar) hard
                     (Logic.ExtTerm.str_of term)),
                upd )))
    in
    let sorted_pairs l =
      List.sort l ~compare:(fun (a, _) (b, _) -> String.compare a b)
    in
    let olds = sorted_pairs (cnstr_strs (apply_renaming_str fwd) old_cnstrs) in
    let news = sorted_pairs (cnstr_strs Fn.id new_cnstrs) in
    let* () =
      if
        List.length olds = List.length news
        && List.for_all2_exn olds news ~f:(fun (a, u1) (b, u2) ->
               String.equal a b && Stdlib.( = ) u1 u2)
      then Ok ()
      else
        Error
          ( "parameter-constraints",
            first_sorted_diff (List.map olds ~f:fst) (List.map news ~f:fst) )
    in
    let senv_strs ren m =
      List.sort ~compare:String.compare
      @@ List.map (Map.Poly.to_alist m) ~f:(fun (x, s) ->
          ren (Ident.name_of_tvar x) ^ ":" ^ Logic.ExtTerm.str_of_sort s)
    in
    let old_senv_s = senv_strs (apply_renaming_str fwd) old_senv in
    let new_senv_s = senv_strs Fn.id new_senv in
    if List.equal String.equal old_senv_s new_senv_s then
      Ok
        (Hashtbl.fold fwd ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
             if String.equal key data then acc
             else Map.Poly.set acc ~key:(Ident.Tvar key) ~data:(Ident.Tvar data)))
    else Error ("parameter-sorts", first_sorted_diff old_senv_s new_senv_s)

  (* [stored_arg] (a [cgen] output) with every name [ren] renames replaced in
     its constraints, and its template components taken from [templates],
     as [cgen_body] derives them.  [None] when a renamed name is still free
     in a constraint afterwards (a name the printed forms showed but the
     terms hold differently), which gives the reuse up. *)
  let renamed_cgen_output ren (templates : shaped_templates) stored_arg =
    let temporary_constrs, key_constr_map, key_tvar_update_list_map,
        key_clause_map, _, _, _, _ =
      stored_arg
    in
    let temp_param_senv, template_map, _, qualifiers_map = templates in
    let rename = Formula.rename ren in
    let temporary_constrs = Set.Poly.map temporary_constrs ~f:rename in
    let key_constr_map = Map.Poly.map key_constr_map ~f:rename in
    let stale =
      List.exists
        (Set.to_list temporary_constrs @ Map.Poly.data key_constr_map)
        ~f:(fun phi ->
          Set.exists (Formula.tvs_of phi) ~f:(Map.Poly.mem ren))
    in
    if stale then None
    else
      Some
        ( temporary_constrs,
          key_constr_map,
          key_tvar_update_list_map,
          key_clause_map,
          Map.Poly.map template_map ~f:(fun (sort, (_, term)) -> (sort, term)),
          Map.Poly.map template_map ~f:(snd >> fst),
          temp_param_senv,
          qualifiers_map )

  (* The output of a generation over the stored sample followed by one over
     the examples after it, as one output ([timeout_reuse_store]): the
     constraints and the two key maps are unions, their keys being distinct
     because each generation draws its keys afresh; the template components
     are the later output's, which equal the earlier's since both were made
     under the same templates. *)
  let union_cgen_outputs stored_arg arg =
    let tc1, kcm1, ktu1, kc1, _, _, _, _ = stored_arg in
    let tc2, kcm2, ktu2, kc2, tmpls, tum, tpsenv, qmap = arg in
    let union a b = Map.Poly.merge_skewed a b ~combine:(fun ~key:_ _ y -> y) in
    ( Set.union tc1 tc2,
      union kcm1 kcm2,
      union ktu1 ktu2,
      union kc1 kc2,
      tmpls,
      tum,
      tpsenv,
      qmap )

  (* For COAR_TIMEOUT_REUSE_CHECK: the constraints of a [cgen] output as a
     sorted list of strings, one per tracked constraint (the constraint, the
     example it came from, the predicates and update labels it blames), with
     the template parameters numbered in their order in [templates] and every
     other fresh-shaped name numbered in its order within its own string, so
     that two outputs agree exactly when they agree up to fresh names.  The
     template components are one more string. *)
  let canonical_cgen_output (templates : shaped_templates) arg =
    let _, key_constr_map, key_tvar_update_list_map, key_clause_map, tmpls,
        tvar_update_map, temp_param_senv, _ =
      arg
    in
    let _, template_map, _, _ = templates in
    let global = Hashtbl.create (module String) in
    List.iter (Map.Poly.data template_map) ~f:(fun (_, (_, term)) ->
        List.iter (ident_runs (Logic.ExtTerm.str_of term)) ~f:(fun (id, tok) ->
            if
              id
              && Map.Poly.mem temp_param_senv (Ident.Tvar tok)
              && not (Hashtbl.mem global tok)
            then Hashtbl.set global ~key:tok ~data:(Hashtbl.length global)));
    let canon s =
      let local = Hashtbl.create (module String) in
      String.concat
      @@ List.map (ident_runs s) ~f:(fun (id, tok) ->
          if not id then tok
          else
            match Hashtbl.find global tok with
            | Some g -> sprintf "#G%d" g
            | None -> (
                match fresh_shaped tok with
                | None -> tok
                | Some _ ->
                    let l =
                      match Hashtbl.find local tok with
                      | Some l -> l
                      | None ->
                          let l = Hashtbl.length local in
                          Hashtbl.set local ~key:tok ~data:l;
                          l
                    in
                    sprintf "#L%d" l))
    in
    let upd_name u =
      Stdlib.Obj.Extension_constructor.(name (of_val u))
    in
    let constrs =
      List.sort ~compare:String.compare
      @@ List.map (Map.Poly.to_alist key_constr_map) ~f:(fun (key, phi) ->
          canon
            (sprintf "%s || %s || %s" (Formula.str_of phi)
               (match Map.Poly.find key_clause_map key with
               | Some cl -> ExClause.str_of cl
               | None -> "-")
               (match Map.Poly.find key_tvar_update_list_map key with
               | Some l ->
                   String.concat ~sep:","
                     (List.map l ~f:(fun (tvar, u) ->
                          Ident.name_of_tvar tvar ^ "/" ^ upd_name u))
               | None -> "-")))
    in
    let tmpl_str =
      canon
        (String.concat ~sep:"\n"
           (List.map (Map.Poly.to_alist tmpls) ~f:(fun (tvar, (sort, term)) ->
                sprintf "%s : %s := %s / %s" (Ident.name_of_tvar tvar)
                  (Logic.ExtTerm.str_of_sort sort) (Logic.ExtTerm.str_of term)
                  (match Map.Poly.find tvar_update_map tvar with
                  | Some u -> upd_name u
                  | None -> "-"))))
    in
    tmpl_str :: constrs

  (* Contract: [model] is a model of the query [inst]'s solver holds
     together with [temporary_constrs]; the result is a model of the same
     constraints (the first one if no bounded call succeeds) whose count of
     nonzero qualifier keys is no larger.  Every bounded call is pushed and
     popped around its bound, so the solver is left as it was found.  At most
     [config.shrink_candidate_literals] calls are made. *)
  let shrink_qualifier_literals (inst : smt_solver_instance) ~temporary_constrs
      (qualifiers_map : qualifiers_map) model =
    let keys =
      List.dedup_and_sort ~compare:Ident.tvar_compare
      @@ List.concat_map (Map.Poly.data qualifiers_map)
           ~f:(List.concat_map ~f:(snd >> List.map ~f:fst))
    in
    (* every key is an integer coefficient: read at that sort *)
    let key_value model k = LogicOld.model_value model (k, T_int.SInt) in
    (* an absent key is one the solver did not care about, which the
       candidate reads as zero *)
    let nonzero model =
      List.count keys ~f:(fun k ->
          match key_value model k with
          | None -> false
          | Some t when T_int.is_int t -> not (Z.equal (T_int.let_int t) Z.zero)
          | Some _ -> true)
    in
    let count =
      T_int.mk_sum (T_int.zero ())
      @@ List.map keys ~f:(fun k ->
          T_bool.ifte
            (Formula.neq (Term.mk_var k T_int.SInt) (T_int.zero ()))
            (T_int.one ()) (T_int.zero ()))
    in
    let ask mid =
      if List.is_empty keys then None
      else
        match
          Z3Smt.Z3interface.incr_check_sat_unsat_core
            ~tracking_state:inst.core_tracking ~id ~enable:false
            ~timeout:(Some config.shrink_candidate_timeout)
            ~non_tracked:
              (Set.add temporary_constrs
                 (Formula.leq count (T_int.mk_int (Z.of_int mid))))
            inst.solver inst.ctx inst.z3fenv inst.z3dtenv Map.Poly.empty
        with
        | `Sat model' -> Some model'
        | _ -> None
    in
    let n0 = nonzero model in
    let model, n =
      ShrinkSearch.run ~max_calls:config.shrink_candidate_literals
        ~count:nonzero ~ask model
    in
    Debug.print
    @@ lazy (sprintf "shrink_candidate_literals: %d -> %d nonzero keys" n0 n);
    model

  (* Contract: [model] is a model of the query [inst]'s solver holds together
     with [temporary_constrs]; the result is either [model] or a model of the
     same constraints in which every real-valued entry of [model] whose
     denominator exceeds [max_den] equals [SimpleRationals.nearest_bounded] of
     its value (each other entry as the solver chose it).  One solver call at
     most, pushed and popped, so the solver is left as it was found; a call
     that does not answer [Sat] within [config.shrink_candidate_timeout] keeps
     [model].  Only which candidate is proposed changes, never what is
     accepted: validation checks every candidate. *)
  let prefer_simple_parameters (inst : smt_solver_instance) ~temporary_constrs
      ~max_den model =
    let pins =
      List.filter_map model ~f:(fun (((x, _), _) as e) ->
          match SimpleRationals.real_value e with
          | Some q when Z.gt (Q.den q) (Z.of_int (Int.max 1 max_den)) ->
              Some
                (Formula.eq
                   (Term.mk_var x T_real.SReal)
                   (T_real.mk_real (SimpleRationals.nearest_bounded ~max_den q)))
          | _ -> None)
    in
    if List.is_empty pins then model
    else
      Common.PhaseTime.with_phase "simple-parameters" @@ fun () ->
      match
        Z3Smt.Z3interface.incr_check_sat_unsat_core
          ~tracking_state:inst.core_tracking ~id ~enable:false
          ~timeout:(Some config.shrink_candidate_timeout)
          ~non_tracked:(Set.union temporary_constrs (Set.Poly.of_list pins))
          inst.solver inst.ctx inst.z3fenv inst.z3dtenv Map.Poly.empty
      with
      | `Sat model' ->
          Common.PhaseTime.event_here "pinned";
          model'
      | _ ->
          Common.PhaseTime.event_here "kept";
          model
      | exception exn when not (Common.Timer.is_async exn) ->
          Common.PhaseTime.event_here "kept";
          model

  (* The reading of the synthesis solver's assertions that
     [drop_qualifier_literals] reuses across rounds: an assertion is the same
     Z3 term from one round to the next, so its tree over interned constants
     is built once per solver.  Reset when the instance's solver is renewed. *)
  let drop_reading :
      (Z3.Solver.solver
      * (int, (KeyEval.t option * int list)) Hashtbl.t
      * (string, int) Hashtbl.t)
      option
      ref =
    ref None

  (* Contract: [model] is a model of the query [inst]'s solver holds together
     with [temporary_constrs]; the result is [model] with some nonzero
     integer qualifier keys set to zero, such that every one of those
     constraints that evaluated to [true] under [model] still does.  A
     constraint an earlier round tracked comes back from the solver as
     [label => e] with [label] free, and the check enforces it, so it is read
     as [e].  No solver is asked and the solver is left as it was found: each
     constraint is read once into an OCaml tree over its constants and
     evaluated under the model's values; one that cannot be read or does not
     evaluate to [true] -- a constant the model does not assign, a
     quantifier, an array, an uninterpreted function -- blocks every key it
     mentions.  A key the model does not assign is read as zero, as the
     candidate reads it.  Every candidate kept is a model of the same
     constraints, so soundness is unaffected: validation checks every
     candidate. *)
  let drop_qualifier_literals (inst : smt_solver_instance) ~temporary_constrs
      (qualifiers_map : qualifiers_map) model =
    let started = Common.Clock.now_float () in
    let ctx = inst.ctx in
    let reading, names =
      match !drop_reading with
      | Some (solver, reading, names) when phys_equal solver inst.solver ->
          (reading, names)
      | _ ->
          let r = (* global-ok: local to one call *) Hashtbl.create (module Int) and n = Hashtbl.create (module String) in
          drop_reading := Some (inst.solver, r, n);
          (r, n)
    in
    let intern name =
      match Hashtbl.find names name with
      | Some i -> i
      | None ->
          let i = Hashtbl.length names in
          Hashtbl.set names ~key:name ~data:i;
          i
    in
    let is_uninterp_const e =
      Z3.Expr.is_const e
      && Stdlib.(
           Z3.FuncDecl.get_decl_kind (Z3.Expr.get_func_decl e)
           = Z3enums.OP_UNINTERPRETED)
    in
    let name_of e =
      Z3.Symbol.to_string (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl e))
    in
    (* a variable's Z3 name, as the converter spells it *)
    let z3_name x s =
      try
        let e =
          Z3Smt.Z3interface.of_term ~id ctx [] [] inst.z3fenv inst.z3dtenv
            (Term.mk_var x s)
        in
        if is_uninterp_const e then Some (name_of e) else None
      with exn_ when not (Common.Timer.is_async exn_) -> None
    in
    let quals =
      List.dedup_and_sort
        ~compare:(fun (k1, _) (k2, _) -> Ident.tvar_compare k1 k2)
      @@ List.concat_map (Map.Poly.data qualifiers_map)
           ~f:
             (List.concat_map
                ~f:(snd >> List.map ~f:(fun (k, (_, _, phi)) -> (k, phi))))
    in
    (* every key is an integer coefficient: read at that sort *)
    let key_value k = LogicOld.model_value model (k, T_int.SInt) in
    let nonzero =
      List.filter quals ~f:(fun (k, _) ->
          match key_value k with
          | Some t when T_int.is_int t -> not (Z.equal (T_int.let_int t) Z.zero)
          | _ -> false)
    in
    (* each key's interned index *)
    let key_of_index = Hashtbl.create (module Int) in
    let index_of_key = Hashtbl.Poly.create () in
    List.iter quals ~f:(fun (k, _) ->
        Option.iter (z3_name k T_int.SInt) ~f:(fun n ->
            let i = intern n in
            Hashtbl.set key_of_index ~key:i ~data:k;
            Hashtbl.set index_of_key ~key:k ~data:i));
    let strip e =
      if Z3.Boolean.is_implies e then
        match Z3.Expr.get_args e with
        | [ label; body ] when is_uninterp_const label && Z3.Boolean.is_bool label
          ->
            body
        | _ -> e
      else e
    in
    let conv =
      Z3Smt.Z3interface.of_formula_with_z3fenv ~id ctx [] [] inst.z3fenv
        inst.z3dtenv
    in
    let read e =
      let i = Z3.AST.get_id (Z3.Expr.ast_of_expr e) in
      match Hashtbl.find reading i with
      | Some r -> r
      | None ->
          let consts = ref Int.Set.empty in
          let tree =
            KeyEval.of_expr (strip e) ~key:(fun c ->
                let j = intern (name_of c) in
                consts := Set.add !consts j;
                Some j)
          in
          let r = (tree, Set.to_list !consts) in
          Hashtbl.set reading ~key:i ~data:r;
          r
    in
    let assertions =
      Array.of_list
      @@ List.map ~f:read (Z3.Solver.get_assertions inst.solver)
      @ List.map (Set.to_list temporary_constrs) ~f:(fun phi ->
          try
            let e = conv phi in
            (* this round's own: not worth keeping *)
            let consts = ref Int.Set.empty in
            let tree =
              KeyEval.of_expr e ~key:(fun c ->
                  let j = intern (name_of c) in
                  consts := Set.add !consts j;
                  Some j)
            in
            (tree, Set.to_list !consts)
          with exn_ when not (Common.Timer.is_async exn_) -> (None, []))
    in
    (* the model's values by interned index; a key it does not assign is
       zero, any other constant it does not assign has no value *)
    let base_values = Array.create ~len:(Hashtbl.length names) None in
    List.iter model ~f:(fun ((x, s), t_opt) ->
        Option.iter t_opt ~f:(fun t ->
            let v =
              if T_int.is_int t then Some (KeyEval.VN (Q.of_bigint (T_int.let_int t)))
              else if T_real.is_real t then Some (KeyEval.VN (T_real.let_real t))
              else if T_bool.is_true t then Some (KeyEval.VB true)
              else if T_bool.is_false t then Some (KeyEval.VB false)
              else None
            in
            Option.iter v ~f:(fun v ->
                Option.iter (z3_name x s) ~f:(fun n ->
                    match Hashtbl.find names n with
                    | Some i when i < Array.length base_values ->
                        base_values.(i) <- Some v
                    | _ -> ()))));
    Hashtbl.iteri key_of_index ~f:(fun ~key:i ~data:_ ->
        if i < Array.length base_values && Option.is_none base_values.(i) then
          base_values.(i) <- Some (KeyEval.VN Q.zero));
    let nonzero_set = Set.Poly.of_list (List.map nonzero ~f:fst) in
    let index = Hashtbl.Poly.create () in
    let mentioning = ref 0 and native = ref 0 in
    Array.iteri assertions ~f:(fun i (tree, consts) ->
        let ks =
          List.filter_map consts ~f:(fun j ->
              Option.bind (Hashtbl.find key_of_index j) ~f:(fun k ->
                  if Set.mem nonzero_set k then Some k else None))
        in
        if not (List.is_empty ks) then (
          incr mentioning;
          if Option.is_some tree then incr native;
          List.iter ks ~f:(fun k -> Hashtbl.add_multi index ~key:k ~data:i)));
    let prepared = Common.Clock.now_float () in
    (* each assertion that mentions a nonzero key, compiled under the model;
       one with no tree or not true under the model is blocked *)
    let compiled = Hashtbl.create (module Int) in
    let forest = KeyEval.forest () in
    let blocked = ref Int.Set.empty in
    let live =
      let nonzero_indices =
        Int.Set.of_list
        @@ List.filter_map nonzero ~f:(fun (k, _) -> Hashtbl.find index_of_key k)
      in
      Set.mem nonzero_indices
    in
    Hashtbl.iter index ~f:(fun is ->
        List.iter is ~f:(fun i ->
            if not (Hashtbl.mem compiled i || Set.mem !blocked i) then
              match fst assertions.(i) with
              | Some tree ->
                  let c = KeyEval.compile ~forest ~live base_values tree in
                  if Stdlib.(c.cur = Some (KeyEval.VB true)) then
                    Hashtbl.set compiled ~key:i ~data:c
                  else blocked := Set.add !blocked i
              | None -> blocked := Set.add !blocked i));
    let blocked = !blocked in
    let compiled_at = Common.Clock.now_float () in
    let tree_nodes =
      let rec size (c : KeyEval.inc) =
        Array.fold c.args ~init:1 ~f:(fun n a -> n + size a)
      in
      Hashtbl.fold compiled ~init:0 ~f:(fun ~key:_ ~data:c n -> n + size c)
    in
    (* the values of the zeros accepted so far; [holds] is asked about the
       accepted set plus the keys it is given, so only those keys change *)
    let cur_values = Array.copy base_values in
    let foreign =
      let consts =
        lazy
          (Set.Poly.of_list
          @@ List.filter_map (Lazy.force problem_int_consts) ~f:(fun t ->
                 if T_int.is_int t then Some (T_int.let_int t) else None))
      in
      fun phi ->
        Set.exists (Formula.funsyms_of phi) ~f:(function
          | T_int.Int n ->
              let a = Z.abs n in
              Z.gt a Z.one && not (Set.mem (Lazy.force consts) a)
          | _ -> false)
    in
    (* foreign constants first, then the higher ranks, then by name *)
    let order =
      List.map ~f:fst
      @@ List.stable_sort
           ~compare:(fun (k1, phi1) (k2, phi2) ->
             let f1 = foreign phi1 and f2 = foreign phi2 in
             if Bool.(f1 <> f2) then if f1 then -1 else 1
             else
               let c = Rank.compare (Rank.rank_of phi2) (Rank.rank_of phi1) in
               if c <> 0 then c else Ident.tvar_compare k1 k2)
           nonzero
    in
    (* a key no readable assertion true under the model can be checked on,
       or that some blocked assertion mentions, is kept without a question;
       an assertion that is not compiled into [forest] is one of those, so
       every root [update] reaches is a compiled assertion, true before the
       change *)
    let certainly_kept k =
      match Hashtbl.find index_of_key k with
      | None -> true
      | Some _ ->
          List.exists (Hashtbl.find_multi index k) ~f:(fun i ->
              Set.mem blocked i || not (Hashtbl.mem compiled i))
    in
    let asked, stuck = List.partition_tf order ~f:(Fn.non certainly_kept) in
    let holds _zeroed ks =
      let roots =
        KeyEval.update forest cur_values
          (List.map ks ~f:(fun k ->
               (Core.Hashtbl.find_exn index_of_key k, Some (KeyEval.VN Q.zero))))
      in
      let ok =
        List.for_all roots ~f:(fun r ->
            Option.equal Bool.equal (KeyEval.holds_root r) (Some true))
      in
      if ok then KeyEval.commit forest else KeyEval.rollback forest cur_values;
      ok
    in
    (* blocks pay when most keys go: a rejected block costs the union of its
       keys' paths and is asked again as halves.  Measured on two inputs: at
       about 500 keys with about 8 kept, blocks took a round's drop from about
       3 s to 0.8 s; at about 33 keys with about 8 kept over a 468,000-node
       query, blocks cost about 72,000 node updates a question and 4.6 s a
       round *)
    let blocks = List.length asked >= 64 in
    let zeroed, kept, irredundant, calls, passes =
      DropSearch.run ~blocks ~holds asked
    in
    let kept =
      let k = Set.Poly.of_list (kept @ stuck) in
      List.filter order ~f:(Set.mem k)
    in
    Debug.print
    @@ lazy
         (sprintf
            "drop_candidate_literals: %d -> %d nonzero keys (%d oracle calls, \
             %d passes, blocks %b, irredundant %b, %d kept unasked, %d node updates; \
             %d of %d assertions mention a nonzero \
             key, %d of them readable, %d not true under the model; %.3f s, \
             %.3f s of it reading the query, %.3f s compiling to %d nodes)\n\
             kept: %s"
            (List.length nonzero) (List.length kept) calls passes blocks irredundant
            (List.length stuck) forest.updated
            !mentioning (Array.length assertions) !native (Set.length blocked)
            (Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) started))
            (Time_float.Span.to_sec (Time_float.diff prepared started))
            (Time_float.Span.to_sec (Time_float.diff compiled_at prepared))
            tree_nodes
            (String.concat_map_list ~sep:"; " kept ~f:(fun k ->
                 let phi = List.Assoc.find_exn quals ~equal:Stdlib.( = ) k in
                 let sign =
                   match key_value k with
                   | Some t when T_int.is_int t && Z.lt (T_int.let_int t) Z.zero
                     ->
                       "not "
                   | _ -> ""
                 in
                 sprintf "%s: %s%s" (Ident.name_of_tvar k) sign
                   (Formula.str_of phi))));
    if Set.is_empty zeroed then model
    else
      List.map model ~f:(fun (((x, _) as b), t_opt) ->
          if Set.mem zeroed x then (b, Some (T_int.zero ())) else (b, t_opt))

  (* Whether a qualifier is specific to the examples, in the sense of
     [literal_preference]: at most one coordinate and a constant.  A
     coordinate is a maximal subterm not built by integer or real arithmetic,
     compared by its printed form; a literal factor of a product is a
     coefficient, not a constant; a ground subterm that is not arithmetic is
     a value, and a constant when it is a constructor applied to arguments
     (a nullary one such as [seq.empty] or [None] is a test, not a point). *)
  let specific_qualifier phi =
    let coords = Hash_set.Poly.create () in
    let constant = ref false in
    let literal_above_one n = Z.gt (Z.abs n) Z.one in
    let rec walk t =
      match t with
      | Term.FunApp (T_int.Int n, [], _) ->
          if literal_above_one n then constant := true
      | Term.FunApp (T_real.Real r, [], _) ->
          if Q.gt (Q.abs r) Q.one then constant := true
      | Term.FunApp ((T_int.Mul | T_real.RMul), args, _) ->
          List.iter args ~f:(function
            | Term.FunApp ((T_int.Int _ | T_real.Real _), [], _) -> ()
            | a -> walk a)
      | Term.FunApp
          ( ( T_int.Neg | T_int.Nop | T_int.Abs | T_int.Add | T_int.Sub
            | T_real.RNeg | T_real.RAbs | T_real.RAdd | T_real.RSub ),
            args,
            _ ) ->
          List.iter args ~f:walk
      | Term.FunApp (_, args, _) when Set.is_empty (Term.tvs_of t) ->
          if not (List.is_empty args) then constant := true
      | _ -> Hash_set.add coords (Term.str_of t)
    in
    let pos, neg = Formula.atoms_of phi in
    Set.iter (Set.union pos neg) ~f:(function
      | Atom.App (_, ts, _) -> List.iter ts ~f:walk
      | Atom.True _ | Atom.False _ -> ());
    !constant && Hash_set.length coords <= 1

  (* Contract: [model] is a model of the query [inst]'s solver holds together
     with [temporary_constrs].  The result is a model of the same constraints:
     the first model the ladder of [General_first] finds, or [model] itself
     when the ladder finds none or [model] already satisfies the rung it
     would ask.  Each extra question is a check of the same solver with its
     rung's equalities passed as untracked constraints, pushed and popped
     around the check, so the solver is left as it was found.  Its outcome is
     counted under the phase [general-first/<rung>/<outcome>]. *)
  let prefer_general_literals (inst : smt_solver_instance) ~temporary_constrs
      (qualifiers_map : qualifiers_map) model =
    let quals =
      List.dedup_and_sort
        ~compare:(fun (k1, _) (k2, _) -> Ident.tvar_compare k1 k2)
      @@ List.concat_map (Map.Poly.data qualifiers_map)
           ~f:
             (List.concat_map
                ~f:(snd >> List.map ~f:(fun (k, (_, _, phi)) -> (k, phi))))
    in
    let foreign =
      let consts =
        lazy
          (Set.Poly.of_list
          @@ List.filter_map (Lazy.force problem_int_consts) ~f:(fun t ->
                 if T_int.is_int t then Some (T_int.let_int t) else None))
      in
      fun phi ->
        Set.exists (Formula.funsyms_of phi) ~f:(function
          | T_int.Int n ->
              Z.gt (Z.abs n) Z.one && not (Set.mem (Lazy.force consts) (Z.abs n))
          | _ -> false)
    in
    let specific =
      List.filter_map quals ~f:(fun (k, phi) ->
          if specific_qualifier phi then Some (k, foreign phi) else None)
    in
    let nonzero model k =
      match LogicOld.model_value model (k, T_int.SInt) with
      | None -> false
      | Some t when T_int.is_int t -> not (Z.equal (T_int.let_int t) Z.zero)
      | Some _ -> true
    in
    let count phase = Common.PhaseTime.with_phase phase (fun () -> ()) in
    let ask name ks =
      Common.PhaseTime.with_phase ("general-first/" ^ name) @@ fun () ->
      let timeout =
        match PCSatCommon.SolveDeadline.remaining_ms_strict () with
        | None -> config.general_first_timeout
        | Some left -> Int.min left config.general_first_timeout
      in
      if timeout <= 0 then None
      else
        let zeros =
          Set.Poly.of_list
          @@ List.map ks ~f:(fun k ->
                 Formula.eq (Term.mk_var k T_int.SInt) (T_int.zero ()))
        in
        match
          Z3Smt.Z3interface.incr_check_sat_unsat_core
            ~tracking_state:inst.core_tracking ~id ~enable:false
            ~timeout:(Some timeout)
            ~non_tracked:(Set.union temporary_constrs zeros)
            inst.solver inst.ctx inst.z3fenv inst.z3dtenv Map.Poly.empty
        with
        | `Sat model' ->
            count "sat";
            Some model'
        | `Unsat _ ->
            count "unsat";
            None
        | `Timeout | `Unknown _ ->
            count "undecided";
            None
    in
    let rungs =
      [
        ("all-specific", List.map specific ~f:fst);
        ( "foreign-specific",
          List.filter_map specific ~f:(fun (k, f) -> if f then Some k else None)
        );
      ]
    in
    let used = List.count specific ~f:(fun (k, _) -> nonzero model k) in
    let rec climb = function
      | [] ->
          count "general-first/first-model";
          (model, "the first model")
      | (name, ks) :: rest ->
          if not (List.exists ks ~f:(nonzero model)) then (
            count ("general-first/" ^ name ^ "/already");
            (model, name ^ ", already"))
          else (
            match ask name ks with
            | Some m -> (m, name)
            | None -> climb rest)
    in
    let model', rung = climb rungs in
    Debug.print
    @@ lazy
         (sprintf
            "candidate_literal_preference: %d of %d qualifier keys specific, \
             %d of them nonzero in the first model, %d in the one kept (%s)"
            (List.length specific) (List.length quals) used
            (List.count specific ~f:(fun (k, _) -> nonzero model' k))
            rung);
    model'

  let synth_query_dump_count = ref 0

  (* A diagnostic of what makes a synthesis query undecided in process when
     the same question, read back from the solver's text into a new context,
     is decided: with [COAR_SYNTH_RECONVERT=V1,V2,...:BUDGET_MS:MAX] in the
     environment, each of the first MAX queries asked right after a timed-out
     query, on a solver that holds nothing yet (so the question is exactly
     this call's constraints), is first converted again from its formulas
     into a new context once per variant and checked there under BUDGET_MS,
     and one line per variant is printed on stderr
     ([reconvert-attempt: pid variant outcome secs]).  A variant is letters:
     [F] makes the context as the synthesizer makes its own (every datatype of
     the problem and the defined functions declared up front, by
     [create_smt_instance]), otherwise a bare context declares only the
     datatypes and functions the question reaches; [L] creates the terms'
     operands first to last ([Z3interface.set_left_to_right_creation] for the
     conversion, then restored), otherwise last to first, the conversion's
     own order.
     Tracking labels, parameters and the scope of the temporary constraints
     are the asking path's ([Z3interface.incr_check_sat_unsat_core]).  The
     answers are only printed; the query itself is asked as before.  Without
     the variable nothing is converted or asked. *)
  let reconvert_spec =
    lazy
      (match Sys.getenv "COAR_SYNTH_RECONVERT" with
      | None | Some "" -> None
      | Some spec -> (
          match String.split spec ~on:':' with
          | [ variants; budget; max_count ] ->
              Some
                ( String.split variants ~on:',',
                  Int.of_string budget,
                  ref (Int.of_string max_count) )
          | _ -> None))

  let reconvert_probe ~enable smt_solver_instance key_constr_map
      temporary_constrs =
    match Lazy.force reconvert_spec with
    | Some (variants, budget, left)
      when !left > 0
           && List.is_empty (Z3.Solver.get_assertions smt_solver_instance.solver)
      ->
        decr left;
        let phis = Map.Poly.data key_constr_map @ Set.to_list temporary_constrs in
        let size = List.sum (module Int) phis ~f:Formula.ast_size in
        List.iter variants ~f:(fun variant ->
            let full = String.mem variant 'F' and ltr = String.mem variant 'L' in
            let started = Common.Clock.now_s () in
            let outcome =
              try
                let ctx2, fenv2, dtenv2 =
                  if full then (
                    let inst = create_smt_instance ~ucore:enable () in
                    declare_reached_in inst phis;
                    if config.per_example_sorts || carriers_separated_any () then
                      inst.z3dtenv <-
                        Z3Smt.Z3interface.z3_dtenv_of_formula ~init:inst.z3dtenv
                          inst.ctx (Formula.and_of phis);
                    (inst.ctx, inst.z3fenv, inst.z3dtenv))
                  else
                    let ctx2 =
                      Z3.mk_context
                        (("model", "true")
                        :: (if enable then [ ("unsat_core", "true") ] else []))
                    in
                    let dtenv2 =
                      Z3Smt.Z3interface.z3_dtenv_of_formula ctx2
                        (Formula.and_of phis)
                    in
                    let fenv = LogicOld.get_fenv () in
                    let reached =
                      Z3Smt.Z3interface.fenv_reached_by fenv (Formula.and_of phis)
                    in
                    ( ctx2,
                      Z3Smt.Z3interface.z3_fenv_of ~id ctx2 [] [] reached dtenv2,
                      dtenv2 )
                in
                let s2 =
                  Z3Smt.Z3interface.with_left_to_right_creation ltr
                    (fun () ->
                      let s2 = Z3.Solver.mk_solver ctx2 None in
                      let params = Z3.Params.mk_params ctx2 in
                      Z3.Params.add_bool params
                        (Z3.Symbol.mk_string ctx2 "model") true;
                      if enable then
                        Z3.Params.add_bool params
                          (Z3.Symbol.mk_string ctx2 "unsat_core") true;
                      Z3.Params.add_symbol params
                        (Z3.Symbol.mk_string ctx2 "smt.string_solver")
                        (Z3.Symbol.mk_string ctx2 "seq");
                      Z3Smt.Z3interface.add_arith_solver_param ctx2 params
                        config.synthesis_arith_solver;
                      Z3Smt.Z3interface.add_relevancy_param ctx2 params
                        (synthesis_relevancy_now ());
                      Z3.Params.add_int params
                        (Z3.Symbol.mk_string ctx2 "timeout") budget;
                      Z3.Solver.set_parameters s2 params;
                      let conv =
                        Z3Smt.Z3interface.of_formula_with_z3fenv ~id ctx2 [] []
                          fenv2 dtenv2
                      in
                      let tracking =
                        Z3Smt.Z3interface.create_core_tracking_state ()
                      in
                      Map.Poly.iteri key_constr_map ~f:(fun ~key ~data:phi ->
                          if not (Formula.is_true phi) then
                            let e = conv phi in
                            if enable then
                              Z3Smt.Z3interface.z3_solver_assert_and_track s2 e
                                (Z3Smt.Z3interface.new_core_tracking_literal
                                   tracking ctx2 key)
                            else Z3.Solver.add s2 [ e ]);
                      if not (Set.is_empty temporary_constrs) then (
                        Z3.Solver.push s2;
                        Z3.Solver.add s2 @@ Set.to_list
                        @@ Set.Poly.map temporary_constrs ~f:conv);
                      s2)
                in
                match Z3.Solver.check s2 [] with
                | Z3.Solver.SATISFIABLE -> "sat"
                | UNSATISFIABLE -> "unsat"
                | UNKNOWN -> "unknown(" ^ Z3.Solver.get_reason_unknown s2 ^ ")"
              with
              | Z3.Error msg -> "error(" ^ msg ^ ")"
              | exn_ when not (Common.Timer.is_async exn_) ->
                  "error(" ^ Exn.to_string exn_ ^ ")"
            in
            eprintf "reconvert-attempt: pid=%d variant=%s outcome=%s secs=%.3f size=%d\n%!"
              (Pid.to_int (Core_unix.getpid ()))
              variant outcome
              (Common.Clock.now_s () -. started)
              size)
    | _ -> ()

  (* The sort variables a cardinality split of a synthesis query
     ([cardinality_split_sorts]) reads: those of which some atom of [phis]
     equates or distinguishes two different variables, in the order of their
     names, at most [max] of them.  Any choice is exact, since the split
     covers every model whichever sorts it names; this one names the sorts
     whose size the query can observe, an equation between two variables of
     an uninterpreted sort being how a formula tells one element from two. *)
  let cardinality_split_svars ~max phis =
    if max <= 0 then []
    else
      let found = ref [] in
      List.iter phis ~f:(fun phi ->
          Formula.iter_atom phi ~f:(function
            | Atom.App
                ( Predicate.Psym (T_bool.Eq | T_bool.Neq),
                  [ Term.Var (x, Sort.SVar sv, _); Term.Var (y, Sort.SVar sv', _) ],
                  _ )
              when Ident.svar_equal sv sv'
                   && (not (Ident.tvar_equal x y))
                   && not (List.mem !found sv ~equal:Ident.svar_equal) ->
                found := sv :: !found
            | _ -> ()));
      List.take (List.sort !found ~compare:Ident.svar_compare) max

  (* The cases of a cardinality split over [svs]: each sort variable of size
     1 ([forall y. y = c]) or of size at least 2 ([c0 <> c1]), each case the
     list of its formulas, over constants of its own ([#card_<sort>_<i>], a
     name no query draws: [#] starts no name of the input, and the fresh-name
     counters draw [#tvar], [#paramvar] and the like), paired with the sorts
     it makes of size 1 and their constants.  Contract: in every model of the
     theories exactly one case holds of the sorts' sizes, so a question is
     satisfiable iff it is satisfiable with some case's formulas added (the
     constants existential, as a query's free variables are), and
     unsatisfiable iff it is with each case's.  The cases with more sorts of
     size at least 2 come first, the all-singleton case last. *)
  let cardinality_cases svs =
    let const sv i =
      Term.mk_var
        (Ident.Tvar (sprintf "#card_%s_%d" (Ident.name_of_svar sv) i))
        (Sort.SVar sv)
    in
    let one sv =
      let y = Ident.Tvar (sprintf "#card_%s_y" (Ident.name_of_svar sv)) in
      ( [ (sv, const sv 0) ],
        Formula.mk_forall
          [ (y, Sort.SVar sv) ]
          (Formula.eq (Term.mk_var y (Sort.SVar sv)) (const sv 0)) )
    in
    let two sv = ([], Formula.neq (const sv 0) (const sv 1)) in
    List.fold_right svs ~init:[ ([], []) ] ~f:(fun sv cases ->
        List.concat_map [ two sv; one sv ] ~f:(fun (ones, phi) ->
            List.map cases ~f:(fun (ones', phis) -> (ones @ ones', phi :: phis))))

  (* [instantiate_singleton_binders consts phi]: [phi] with every variable a
     quantifier of [phi]'s own structure binds at a sort variable [sv] of
     [consts] replaced by [sv]'s constant there (a quantifier left with no
     variable dropped).  Contract: where each such sort has exactly one
     element and its constant is that element, the result is equivalent to
     [phi] (a quantifier over a one-element domain is its body at the
     element), and the constants are no variables [phi] binds.  Binders inside
     terms (a formula read as a Boolean term) are left as they are, which
     keeps the equivalence. *)
  let instantiate_singleton_binders consts =
    if List.is_empty consts then Fn.id
    else
      let const_of = function
        | Sort.SVar sv -> List.Assoc.find consts sv ~equal:Ident.svar_equal
        | _ -> None
      in
      let rec inst phi =
        match phi with
        | Formula.Bind (binder, senv, body, info) ->
            let body = inst body in
            let gone, kept =
              List.partition_map senv ~f:(fun (x, s) ->
                  match const_of s with
                  | Some c -> First (x, c)
                  | None -> Second (x, s))
            in
            if List.is_empty gone then Formula.mk_bind binder senv body ~info
            else
              let body =
                Formula.subst
                  (Map.Poly.of_alist_reduce gone ~f:(fun c _ -> c))
                  body
              in
              Formula.mk_bind_if_bounded binder kept body ~info
        | Formula.UnaryOp (op, p, info) -> Formula.mk_unop op (inst p) ~info
        | Formula.BinaryOp (op, p, q, info) ->
            Formula.mk_binop op (inst p) (inst q) ~info
        | Formula.Atom _ | Formula.LetRec _ | Formula.LetFormula _ -> phi
      in
      inst

  (* With COAR_DUMP_SYNTH_CHECK=<dir> set, every Z3 check a synthesis query
     makes is written as <dir>/check_<pid>_<n>_<k>.smt2 just before it is
     asked -- the solver's own assertions, tracked ones as the implications Z3
     keeps -- and its answer and the check's own wall time are appended, so the
     time excludes building and converting the constraints.  Nothing is written
     without the variable. *)
  let synth_check_dump_count = ref 0

  let with_synth_check_dump f =
    match Sys.getenv "COAR_DUMP_SYNTH_CHECK" with
    | None | Some "" -> f ()
    | Some dir ->
        let n = Stdlib.( ! ) synth_check_dump_count + 1 in
        Stdlib.( := ) synth_check_dump_count n;
        Z3Smt.Z3interface.with_query_dump
          (sprintf "%s/check_%d_%d" dir (Pid.to_int (Core_unix.getpid ())) n)
          f

  (* With COAR_SYNTH_SIZE_PROBE set, each synthesis query reports on stderr,
     before it is asked, how many holes and qualifiers each unknown's template
     has, and, for its three largest tracked constraints, the size, the number
     of free variables and how many of those are the selector parameters of
     each hole, with the unknowns of the example clause behind it (each with
     its number of parameters).  A constraint's free variables are almost all
     selector parameters, one per qualifier of every hole its atoms apply,
     each read as one sign literal: so a constraint of an atom of a template
     with many holes over many qualifiers is that product in size, and this
     says which unknown and which holes it is, at the cost of one traversal
     of the three constraints, where the full query dump
     (COAR_DUMP_SYNTH_QUERY) prints every query.  It sees the constraints
     of this query only: in the default round the query is incremental,
     built over the examples not asserted before into a map that starts
     empty, so its counts are the round's new examples and never the size
     of the example store. *)
  let size_probe_on =
    Lazy.from_val
      (match Sys.getenv "COAR_SYNTH_SIZE_PROBE" with
      | None | Some "" -> false
      | Some _ -> true)

  let report_query_sizes (qualifiers_map : qualifiers_map) key_constr_map
      key_clause_map =
    let owner = Hashtbl.Poly.create () in
    Map.Poly.iteri qualifiers_map ~f:(fun ~key:tvar ~data:holes ->
        let nq = ref 0 in
        List.iter holes ~f:(fun (hole, kqs) ->
            List.iter kqs ~f:(fun (k, _) ->
                incr nq;
                Hashtbl.set owner ~key:k
                  ~data:
                    (Ident.name_of_tvar tvar ^ "/" ^ Ident.name_of_tvar hole)));
        if !nq > 0 then
          Stdlib.prerr_endline
          @@ sprintf "[size-probe] template %s: %d holes, %d qualifiers"
               (Ident.name_of_tvar tvar) (List.length holes) !nq);
    let sized =
      List.map (Map.Poly.to_alist key_constr_map) ~f:(fun (k, phi) ->
          (Formula.ast_size phi, k, phi))
      |> List.sort ~compare:(fun (a, _, _) (b, _, _) -> Int.compare b a)
    in
    List.iter (List.take sized 3) ~f:(fun (size, k, phi) ->
        let fvs = Formula.term_sort_env_of phi in
        let by = Hashtbl.Poly.create () in
        Set.iter fvs ~f:(fun (x, _) ->
            Hashtbl.incr by
              (Option.value (Hashtbl.find owner x) ~default:"(other)"));
        Stdlib.prerr_endline
        @@ sprintf "[size-probe] tracked %s: size %d, %d free variables (%s); %s"
             k size (Set.length fvs)
             (String.concat ~sep:", "
             @@ List.map
                  (List.sort ~compare:(fun (_, a) (_, b) -> Int.compare b a)
                  @@ Hashtbl.to_alist by)
                  ~f:(fun (o, n) -> sprintf "%s %d" o n))
             (match Map.Poly.find key_clause_map k with
             | None -> "not an example"
             | Some cl ->
                 "atoms "
                 ^ String.concat ~sep:" "
                     (List.map
                        (Set.to_list
                           (Set.union cl.ExClause.positive cl.ExClause.negative))
                        ~f:(fun a ->
                          match ExAtom.pvar_of a with
                          | Some p ->
                              sprintf "%s/%d" (Ident.name_of_pvar p)
                                (Map.Poly.length (ExAtom.params_of a))
                          | None -> "formula"))));
    Stdlib.prerr_endline
    @@ sprintf "[size-probe] query: %d tracked, total size %d"
         (List.length sized)
         (List.sum (module Int) sized ~f:(fun (s, _, _) -> s))

  (* The instantiation loop over open terms ([Config.open_term_instances]).

     An example constraint whose ground open terms [SharedParams.close_open_terms]
     bound universally is [forall o. body(c, o)], with [c] the template
     parameters.  The loop asks the synthesis query with [body(c, o_1) /\ ...
     /\ body(c, o_k)] in its place, for finitely many values [o_j], and checks a
     model [c*] against the universal by asking whether [not body(c*, o)] is
     satisfiable -- a question in [o] alone.  A value it returns is one more
     instance, asked under a key of its own that stands for the same example
     clause; when none is returned for any such constraint, [c*] satisfies every
     universal and is the candidate.

     Contract: a candidate this returns satisfies every constraint of the
     solver read as its universal, exactly as without the loop.  An unsat core
     over instances is a core of the universals too, since each instance is
     implied by its universal; an instance key maps to the clause and the
     template labels of the key it refines, so the core names the same clauses.
     A check that does not decide, and a constraint refined [open_term_rounds]
     times, are asserted as the universal itself from then on (the question
     asked without the loop), so the loop ends.

     Why: the universal makes the template parameters multiply the bound terms,
     a nonlinear quantified question; on one Thrust input every synthesis
     question after the first held such universals and Z3 5.1.0 answered them
     in seconds or not within 20 s depending on the random seed, while the same
     questions asked through instances converged in one or two rounds of
     quantifier-free questions at every seed tried. *)
  let open_term_rounds = 8

  (* The variables [SharedParams] binds universally for a term the theory
     leaves open: [#open_term_] where a clause constraint's open terms are
     closed, and [#oob_read_] where an example's out-of-range read of a
     literal sequence is bound inside the constraint built for it.  Both are
     values the solver must not choose (the constraint has to hold at every
     value a model may give the term), and the instance loop below relies on
     nothing else about them: its contract holds for any universally bound
     variable of a sort with a literal of every value. *)
  let is_open_term_var x =
    let n = Ident.name_of_tvar x in
    String.is_prefix n ~prefix:"#open_term_"
    || String.is_prefix n ~prefix:"#oob_read_"

  (* [Some (vars, body)] when [phi] is [forall vars'. body'] with some of
     [vars'] open terms of a sort with a literal of every value (integer, real,
     Boolean): [vars] are those, and [body] binds the rest of [vars'].
     Directly nested universals at the top ([forall a. forall b. body], which
     is how a constraint whose reads were bound inside comes back once its
     open terms are closed around it) are read as one prefix: the binders are
     distinct fresh names, so [forall a. forall b. body] and
     [forall a b. body] are the same formula, and the open terms of the inner
     binder are found as well as those of the outer one. *)
  let open_universal_of phi =
    let rec prefix acc = function
      | Formula.Bind (Formula.Forall, senv, body, _) -> prefix (acc @ senv) body
      | body -> (acc, body)
    in
    match prefix [] phi with
    | [], _ -> None
    | senv, _
      when List.contains_dup senv ~compare:(fun (x, _) (y, _) ->
               Ident.tvar_compare x y) ->
        (* a name bound twice: merging would change which binder an
           occurrence refers to, so the constraint is asked as it is *)
        None
    | senv, body -> (
        let ots, rest =
          List.partition_tf senv ~f:(fun (x, _) -> is_open_term_var x)
        in
        match ots with
        | [] -> None
        | _
          when List.for_all ots ~f:(fun (_, s) ->
                   match s with
                   | T_int.SInt | T_real.SReal | T_bool.SBool -> true
                   | _ -> false) ->
            Some (ots, if List.is_empty rest then body else Formula.forall rest body)
        | _ -> None)

  let open_instance (ou : open_universal) values =
    Formula.subst
      (Map.Poly.of_alist_exn (List.zip_exn (List.map ou.ou_vars ~f:fst) values))
      ou.ou_body

  (* [key_constr_map] with each open-term universal replaced by its instance at
     the default value of each open term, and registered in [inst] *)
  (* [pin_substitute inst temp_param_senv key_constr_map temporary_constrs]:
     the query to ask of [inst]'s solver with pinned template parameters
     replaced by their values ([Config.synthesis_pin_substitution]), as
     [(key_constr_map', temporary_constrs', lift, commit)].

     A pin is a tracked constraint that is a conjunction of equations
     [p = n], each between a template parameter [p] (in [temp_param_senv])
     and a numeral [n] (either side).  The pins are those already in
     [inst.pin_values] (asserted by an earlier check of this solver) and those
     of [key_constr_map].  Each pin constraint is left as it is; every other
     constraint of [key_constr_map] and every one of [temporary_constrs] has
     each pinned parameter replaced by its numeral.

     Assumes: every tracked constraint of the solver stays asserted while the
     solver lives (they are asserted at its base level and never popped) and
     is assumed at every check (Z3 assumes the label of each tracked
     assertion), and the tables are emptied whenever the solver is replaced.
     Guarantees, under that: the rewritten query has exactly the models of the
     original one (each rewritten constraint is equivalent to its original
     where the pins hold, and the pins are in the query, so each pinned
     parameter keeps its value in every model); [lift core] is a core of the
     original constraints whenever [core] is one of the rewritten query: it
     adds to [core] the key of every pin a member of [core] was rewritten
     with, and every pin a temporary constraint was rewritten with.  [commit
     ()] records this call's new pins and rewritten keys in [inst]; it is to
     be called once the check has returned, so that a pin is used by a later
     check only after its constraint is in the solver.  With the option off,
     the query is returned unchanged with [lift] the identity. *)
  let pin_substitute (inst : smt_solver_instance) temp_param_senv
      key_constr_map temporary_constrs =
    if not config.synthesis_pin_substitution then
      (key_constr_map, temporary_constrs, Fn.id, fun () -> ())
    else
      let numeral t = T_int.is_int t || T_real.is_real t in
      let pin_of phi =
        let eqs = Formula.conjuncts_list_of phi in
        if List.is_empty eqs then None
        else
          Option.all
          @@ List.map eqs ~f:(fun atom ->
                 if not (Formula.is_eq atom) then None
                 else
                   let side v n =
                     match v with
                     | Term.Var (x, _, _)
                       when numeral n && Map.Poly.mem temp_param_senv x ->
                         Some (x, n)
                     | _ -> None
                   in
                   let t1, t2, _ = Formula.let_eq atom in
                   match side t1 t2 with
                   | Some _ as pin -> pin
                   | None -> side t2 t1)
      in
      let new_pins = Hashtbl.Poly.create () in
      let pin_keys = Hash_set.create (module String) in
      Map.Poly.iteri key_constr_map ~f:(fun ~key ~data:phi ->
          match pin_of phi with
          | None -> ()
          | Some eqs ->
              Hash_set.add pin_keys key;
              List.iter eqs ~f:(fun (x, n) ->
                  if not (Hashtbl.mem inst.pin_values x || Hashtbl.mem new_pins x)
                  then Hashtbl.set new_pins ~key:x ~data:(n, key)));
      let value_of x =
        match Hashtbl.find inst.pin_values x with
        | Some v -> Some v
        | None -> Hashtbl.find new_pins x
      in
      if Hashtbl.is_empty inst.pin_values && Hashtbl.is_empty new_pins then
        (key_constr_map, temporary_constrs, Fn.id, fun () -> ())
      else
        (* the pinned parameters [phi] mentions, as a substitution, and the
           keys of the pins they come from *)
        let used phi =
          Set.fold (Formula.tvs_of phi) ~init:(Map.Poly.empty, [])
            ~f:(fun (sub, keys) x ->
              match value_of x with
              | Some (n, k) -> (Map.Poly.set sub ~key:x ~data:n, k :: keys)
              | None -> (sub, keys))
        in
        let users = ref [] in
        let key_constr_map' =
          Map.Poly.mapi key_constr_map ~f:(fun ~key ~data:phi ->
              if Hash_set.mem pin_keys key then phi
              else
                let sub, keys = used phi in
                if Map.Poly.is_empty sub then phi
                else (
                  users :=
                    (key, List.dedup_and_sort ~compare:String.compare keys)
                    :: !users;
                  Formula.subst sub phi))
        in
        let temp_keys = ref [] in
        let temporary_constrs' =
          Set.Poly.map temporary_constrs ~f:(fun phi ->
              let sub, keys = used phi in
              if Map.Poly.is_empty sub then phi
              else (
                temp_keys := keys @ !temp_keys;
                Formula.subst sub phi))
        in
        if not (List.is_empty !users && List.is_empty !temp_keys) then
          Common.PhaseTime.event "synthesis/pin-substitution";
        let lift core =
          (* an empty core is the check's "no core" (cores not computed),
             and stays one *)
          if List.is_empty core then core
          else
          List.dedup_and_sort ~compare:String.compare
          @@ core @ !temp_keys
          @ List.concat_map core ~f:(fun k ->
                match List.Assoc.find !users ~equal:String.equal k with
                | Some ks -> ks
                | None -> (
                    match Hashtbl.find inst.pin_users k with
                    | Some ks -> ks
                    | None -> []))
        in
        let commit () =
          Hashtbl.iteri new_pins ~f:(fun ~key ~data ->
              if not (Hashtbl.mem inst.pin_values key) then
                Hashtbl.set inst.pin_values ~key ~data);
          List.iter !users ~f:(fun (k, ks) ->
              Hashtbl.set inst.pin_users ~key:k ~data:ks)
        in
        (key_constr_map', temporary_constrs', lift, commit)

  let instantiate_open_universals (inst : smt_solver_instance) key_constr_map =
    if not config.open_term_instances then key_constr_map
    else
      Map.Poly.mapi key_constr_map ~f:(fun ~key ~data:phi ->
          match open_universal_of phi with
          | None -> phi
          | Some (vars, body) ->
              let ou =
                match Hashtbl.find inst.open_universals key with
                | Some ou -> ou
                | None ->
                    let ou = { ou_vars = vars; ou_body = body; ou_added = 0 } in
                    Hashtbl.set inst.open_universals ~key ~data:ou;
                    Common.PhaseTime.event "open-term-instances";
                    ou
              in
              open_instance ou (List.map vars ~f:(snd >> Term.mk_dummy)))

  (* The constraints that refine [inst]'s open-term universals against
     [model], each under a fresh key and with the key it refines: an instance
     at the values that refute the model, or the universal itself where the
     check does not decide or the constraint has been refined
     [open_term_rounds] times (its entry is then dropped).  Empty when the
     model satisfies every universal. *)
  let refine_open_universals (inst : smt_solver_instance) (model : model) =
    if Hashtbl.is_empty inst.open_universals then []
    else
      let value = Hashtbl.Poly.create () in
      List.iter model ~f:(fun ((x, _), t) ->
          Option.iter t ~f:(fun t -> Hashtbl.Poly.set value ~key:x ~data:t));
      List.filter_map
        (List.sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
        @@ Hashtbl.to_alist inst.open_universals)
        ~f:(fun (key, ou) ->
          let bound = Set.Poly.of_list (List.map ou.ou_vars ~f:fst) in
          let sub =
            Map.Poly.of_alist_exn @@ Set.to_list
            @@ Set.Poly.filter_map (Formula.term_sort_env_of ou.ou_body)
                 ~f:(fun (x, s) ->
                   if Set.mem bound x then None
                   else
                     Some
                       ( x,
                         match Hashtbl.Poly.find value x with
                         | Some t -> t
                         | None -> Term.mk_dummy s ))
          in
          let universal () =
            Hashtbl.remove inst.open_universals key;
            Common.PhaseTime.event "open-term-universal";
            Some (key, key ^ "#ou", Formula.forall ou.ou_vars ou.ou_body)
          in
          match
            Common.PhaseTime.with_phase "open-term-check" (fun () ->
                Z3Smt.Z3interface.check_sat ~id ~timeout:inst.smt_timeout
                  (LogicOld.get_fenv ())
                  [ Formula.mk_neg (Formula.subst sub ou.ou_body) ])
          with
          | `Unsat -> None
          | `Sat m when ou.ou_added < open_term_rounds ->
              let values =
                List.map ou.ou_vars ~f:(fun (x, s) ->
                    match
                      List.find_map m ~f:(fun ((y, _), t) ->
                          if Ident.tvar_equal x y then t else None)
                    with
                    | Some t -> t
                    | None -> Term.mk_dummy s)
              in
              ou.ou_added <- ou.ou_added + 1;
              Common.PhaseTime.event "open-term-refine";
              Some
                ( key,
                  sprintf "%s#oi%d" key ou.ou_added,
                  open_instance ou values )
          | _ -> universal ()
          | exception exn_ when not (Common.Timer.is_async exn_) -> universal ())

  (* The zero-coefficient hints ([Config.zero_coefficient_hints]).

     [coefficient_params_of] lists, per unknown of [templates], the integer and
     real template parameters its template mentions that are not qualifier
     selectors, ordered by name with shorter names first, which is the order
     [Ident.mk_fresh_parameter] made them in (a fixed prefix and a counter).
     Template parameters are renamed whenever templates are regenerated, so a
     parameter of the previous candidate is paired with the current one at the
     same position of the same unknown's list; an unknown whose list changed
     length or sorts gets no hints.  The pairing is a heuristic and needs no
     justification: a hint only narrows the first attempt.

     [zero_hint_memo] holds, per unknown, that list's sorts and whether the
     last model read into a candidate set each one to 0; it is written by
     [record_zero_hints] and read by [zero_hints_of], which returns [p = 0] for
     each current parameter paired with a zero.  Both do nothing unless the
     field is on. *)
  let zero_hint_memo : (Ident.tvar, (Sort.t * bool) list) Hashtbl.t =
    Hashtbl.Poly.create ()

  let coefficient_params_of (temp_param_senv : Logic.sort_env_map)
      (templates : Logic.cand_map) (qualifiers_map : qualifiers_map) =
    Map.Poly.mapi templates ~f:(fun ~key:tvar ~data:(_, term) ->
        let selectors =
          match Map.Poly.find qualifiers_map tvar with
          | None -> Set.Poly.empty
          | Some holes ->
              Set.Poly.of_list
              @@ List.concat_map holes ~f:(fun (_, kqs) -> List.map kqs ~f:fst)
        in
        Set.to_list (Logic.Term.fvs_of term)
        |> List.filter_map ~f:(fun x ->
               if Set.mem selectors x then None
               else
                 match Map.Poly.find temp_param_senv x with
                 | None -> None
                 | Some s ->
                     let s = Logic.ExtTerm.to_old_sort s in
                     if Term.is_int_sort s || Term.is_real_sort s then
                       Some (x, s)
                     else None)
        |> List.sort ~compare:(fun (x, _) (y, _) ->
               let a = Ident.name_of_tvar x and b = Ident.name_of_tvar y in
               match Int.compare (String.length a) (String.length b) with
               | 0 -> String.compare a b
               | c -> c))

  let record_zero_hints temp_param_senv templates qualifiers_map
      (model : ((Ident.tvar * Sort.t) * Term.t option) list) =
    if config.zero_coefficient_hints then (
      let value = Hashtbl.Poly.create () in
      List.iter model ~f:(fun ((x, _), t) ->
          Option.iter t ~f:(fun t -> Hashtbl.Poly.set value ~key:x ~data:t));
      let is_zero x =
        match Hashtbl.Poly.find value x with
        | Some t when T_int.is_int t -> Z.equal (T_int.let_int t) Z.zero
        | Some t when T_real.is_real t -> Q.equal (T_real.let_real t) Q.zero
        | _ -> false
      in
      Map.Poly.iteri (coefficient_params_of temp_param_senv templates qualifiers_map)
        ~f:(fun ~key ~data ->
          Hashtbl.set zero_hint_memo ~key
            ~data:(List.map data ~f:(fun (x, s) -> (s, is_zero x)))))

  let zero_hints_of temp_param_senv templates qualifiers_map =
    if not config.zero_coefficient_hints then []
    else
      Map.Poly.fold
        (coefficient_params_of temp_param_senv templates qualifiers_map)
        ~init:[]
        ~f:(fun ~key ~data acc ->
          match Hashtbl.find zero_hint_memo key with
          | Some prev
            when List.length prev = List.length data
                 && List.for_all2_exn prev data ~f:(fun (s, _) (_, s') ->
                        Stdlib.( = ) s s') ->
              List.fold2_exn prev data ~init:acc
                ~f:(fun acc (_, zero) (x, s) ->
                  if not zero then acc
                  else
                    Formula.eq (Term.mk_var x s)
                      (if Term.is_int_sort s then T_int.zero ()
                       else T_real.rzero ())
                    :: acc)
          | _ -> acc)

  (* The selector-sign hints ([Config.selector_sign_hints]).

     [selector_params_of] lists, per unknown with qualifier holes, its
     selectors in the order [coefficient_params_of] uses (shorter names
     first, then by name), so that a selector of the last candidate is
     paired with the current one at the same position, as the coefficients
     are.  [selector_hint_memo] holds, per unknown, the value the last model
     read into a candidate gave each selector, [None] when the model left it
     unassigned. *)
  let selector_hint_memo : (Ident.tvar, Z.t option list) Hashtbl.t =
    Hashtbl.Poly.create ()

  let selector_params_of (qualifiers_map : qualifiers_map) =
    Map.Poly.map qualifiers_map ~f:(fun holes ->
        List.concat_map holes ~f:(fun (_, kqs) -> List.map kqs ~f:fst)
        |> List.dedup_and_sort ~compare:(fun x y ->
               let a = Ident.name_of_tvar x and b = Ident.name_of_tvar y in
               match Int.compare (String.length a) (String.length b) with
               | 0 -> String.compare a b
               | c -> c))

  let record_selector_hints qualifiers_map
      (model : ((Ident.tvar * Sort.t) * Term.t option) list) =
    if config.zero_coefficient_hints && config.selector_sign_hints then (
      let value = Hashtbl.Poly.create () in
      List.iter model ~f:(fun ((x, _), t) ->
          Option.iter t ~f:(fun t ->
              if T_int.is_int t then
                Hashtbl.Poly.set value ~key:x ~data:(T_int.let_int t)));
      Map.Poly.iteri (selector_params_of qualifiers_map) ~f:(fun ~key ~data ->
          Hashtbl.set selector_hint_memo ~key
            ~data:(List.map data ~f:(Hashtbl.Poly.find value))))

  let selector_hints_of qualifiers_map =
    if not (config.zero_coefficient_hints && config.selector_sign_hints) then
      []
    else
      Map.Poly.fold (selector_params_of qualifiers_map) ~init:[]
        ~f:(fun ~key ~data acc ->
          match Hashtbl.find selector_hint_memo key with
          | Some prev when List.length prev = List.length data ->
              List.fold2_exn prev data ~init:acc ~f:(fun acc v k ->
                  match v with
                  | None -> acc
                  | Some v ->
                      let x = Term.mk_var k T_int.SInt in
                      let c = Z.compare v Z.zero in
                      (if c > 0 then Formula.gt x (T_int.zero ())
                       else if c < 0 then Formula.lt x (T_int.zero ())
                       else Formula.eq x (T_int.zero ()))
                      :: acc)
          | _ -> acc)

  (* [refresh_query_solver inst]: [inst]'s solver replaced by a fresh one of
     the same context holding the same assertions, and the old one reset,
     with the freed C heap pages returned to the system.  Each tracked
     constraint is kept as tracked: Z3 keeps one asserted as the implication
     [label => e] and assumes [label] at every check, so an implication whose
     premise is a tracking literal ([Z3interface.new_core_tracking_literal]:
     a Boolean constant with an integer symbol) is tracked again under that
     label, and every other assertion is added as it is.  Contract: every
     later question asked of [inst] has the models and the unsat cores it had
     before (the same assertions, the same labels assumed); only the solver's
     search state is dropped.  Done only when it can be checked: no scope is
     open (a copy would move a scope's assertions to the base level) and
     exactly as many tracked implications are found as [inst]'s tracking
     state has made labels; otherwise nothing changes. *)
  let refresh_query_solver (inst : smt_solver_instance) =
    let old = inst.solver in
    if Z3.Solver.get_num_scopes old = 0 then
      Common.PhaseTime.with_phase "fresh-solver" @@ fun () ->
      let tracking_literal e =
        Z3.Expr.is_const e
        && Z3.Boolean.is_bool e
        && Z3.Symbol.is_int_symbol (Z3.FuncDecl.get_name (Z3.Expr.get_func_decl e))
      in
      let parts =
        List.map (Z3.Solver.get_assertions old) ~f:(fun a ->
            match Z3.Expr.get_args a with
            | [ l; e ] when Z3.Boolean.is_implies a && tracking_literal l ->
                `Tracked (e, l)
            | _ -> `Plain a)
      in
      let tracked =
        List.count parts ~f:(function `Tracked _ -> true | `Plain _ -> false)
      in
      if tracked = inst.core_tracking.Z3Smt.Z3interface.next_tracking_id then (
        let fresh = Z3.Solver.mk_solver inst.ctx None in
        List.iter parts ~f:(function
          | `Tracked (e, l) -> Z3.Solver.assert_and_track fresh e l
          | `Plain a -> Z3.Solver.add fresh [ a ]);
        inst.solver <- fresh;
        Z3.Solver.reset old;
        ignore (Common.MallocTrim.trim () : bool);
        Common.PhaseTime.event "synthesis/fresh-solver/replaced")
      else Common.PhaseTime.event "synthesis/fresh-solver/kept"

  (* the candidate search's questions answered unsat in this run, by
     [question_digest] ([synthesis_unsat_memo]); per functor instance, which
     is made per problem solved *)
  let unsat_memo = Hashtbl.create (module String) (* global-ok: per functor instance *)

  (* [question_digest inst arg]: a digest of the question [csolve] would ask
     of [inst] with [arg] -- every example clause with its constraint, the
     constraints not tracked, and what [inst] already holds -- in which every
     template parameter ([Ident.parameter_prefix] followed by digits) is
     renamed by its first appearance.  Template parameters are the question's
     unknowns, and nothing outside the question names them, so two questions
     with one digest are the same question up to the names of its unknowns,
     and have the same answer.  Assumes the printers are deterministic; two
     equal questions may get different digests (an order that the names
     decide), never the converse.  The held assertions are read from the
     instance's current solver; [refresh_query_solver] replaces that solver
     by one holding the same assertions, so the digest does not change with
     it.  The memo keeps answers (example clauses and labels), never a Z3
     object, so no solver or context outlives its renewal through it. *)
  let rec question_digest (smt_solver_instance : smt_solver_instance)
      (temporary_constrs, key_constr_map, _, key_clause_map, _, _, _, _) =
    let examples =
      List.sort ~compare:String.compare
      @@ Map.Poly.fold key_constr_map ~init:[] ~f:(fun ~key ~data acc ->
             ((match Map.Poly.find key_clause_map key with
              | Some cl -> ExClause.str_of cl
              | None -> "-")
             ^ " :: " ^ Formula.str_of data)
             :: acc)
    in
    let temporary =
      List.sort ~compare:String.compare
      @@ List.map ~f:Formula.str_of (Set.to_list temporary_constrs)
    in
    let held =
      List.map ~f:Z3.Expr.to_string
        (Z3.Solver.get_assertions smt_solver_instance.solver)
    in
    let text = String.concat ~sep:"\n" (examples @ ("--" :: temporary) @ ("--" :: held)) in
    let prefix = Ident.parameter_prefix in
    let plen = String.length prefix and n = String.length text in
    let names = Hashtbl.create (module String) in
    let b = Buffer.create n in
    let i = ref 0 in
    while !i < n do
      if
        !i + plen <= n
        && String.equal (String.sub text ~pos:!i ~len:plen) prefix
        && !i + plen < n
        && Char.is_digit text.[!i + plen]
      then (
        let j = ref (!i + plen) in
        while !j < n && Char.is_digit text.[!j] do incr j done;
        let name = String.sub text ~pos:!i ~len:(!j - !i) in
        let k =
          match Hashtbl.find names name with
          | Some k -> k
          | None ->
              let k = Hashtbl.length names in
              Hashtbl.set names ~key:name ~data:k;
              k
        in
        Buffer.add_string b (sprintf "%%P%d" k);
        i := !j)
      else (
        Buffer.add_char b text.[!i];
        incr i)
    done;
    Md5.to_hex (Md5.digest_string (Buffer.contents b))

  (* [memo]: the caller is the candidate search right after a template
     rebuild ([synthesis_unsat_memo]).  A remembered answer is an unsat one
     that was decided (not a timeout), with the core it came with; under
     [Memo_on] it is returned in place of the check.  The check's effects
     beyond its answer are none that outlive the round: every unsat answer of
     the candidate search is followed by [init_incr] and a rebuild that
     renews the solver instances. *)
  and csolve ?(ucore = true) ?(again = false) ?(memo = false)
      (smt_solver_instance : smt_solver_instance) arg =
    match config.synthesis_unsat_memo with
    | Memo_off -> csolve_plain ~ucore ~again smt_solver_instance arg
    | _ when (not memo) || again || not ucore ->
        csolve_plain ~ucore ~again smt_solver_instance arg
    | mode -> (
        let key =
          Common.PhaseTime.with_phase "memo-digest" @@ fun () ->
          question_digest smt_solver_instance arg
        in
        match (Hashtbl.find unsat_memo key, mode) with
        | Some res, Memo_on ->
            Common.PhaseTime.event "synthesis/memo-hit";
            res
        | cached, _ -> (
            let res = csolve_plain ~ucore ~again smt_solver_instance arg in
            (match (cached, res) with
            | Some (UnsatCore (u0, l0)), UnsatCore (u, l)
              when not (timeout_only_labels u l) ->
                Common.PhaseTime.event
                  (if
                     Set.equal u u0
                     && Map.Poly.equal Set.equal l l0
                   then "synthesis/memo-verify/same-core"
                   else "synthesis/memo-verify/other-core")
            | Some _, UnsatCore _ ->
                Common.PhaseTime.event "synthesis/memo-verify/timeout"
            | Some _, Candidate _ ->
                (* a question answered unsat answered sat: the digest would
                   be unsound *)
                Common.PhaseTime.event "synthesis/memo-verify/SAT"
            | None, _ -> ());
            match res with
            | UnsatCore (u, l) when not (timeout_only_labels u l) ->
                if Option.is_none cached then
                  Hashtbl.set unsat_memo ~key ~data:res;
                res
            | _ -> res))

  and csolve_plain ?(ucore = true) ?(again = false)
      (smt_solver_instance : smt_solver_instance) arg =
    if not (Lazy.force CgenProfile.on) then
      csolve_body ~ucore ~again smt_solver_instance arg
    else
      let t0 = Common.Clock.now_float () in
      let (_, kcm, _, _, _, _, _, _) = arg in
      let res = csolve_body ~ucore ~again smt_solver_instance arg in
      Stdlib.prerr_endline @@ sprintf "[csolve-profile] constraints %d size %d %s %.3f"
        (Map.Poly.length kcm)
        (Map.Poly.fold kcm ~init:0 ~f:(fun ~key:_ ~data acc ->
             acc + Formula.ast_size data))
        ((match res with Candidate _ -> "candidate" | UnsatCore _ -> "unsatcore")
        ^ if again then " (re-ask)" else "")
        (Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) t0));
      res

  (* [again]: [arg] was handed to this instance by the previous call, which
     asserted its tracked constraints and left them there; nothing is
     asserted again, so the question asked is that call's question.  Only
     meaningful right after that call, with nothing asked in between. *)
  and csolve_body ?(ucore = true) ?(again = false)
      (smt_solver_instance : smt_solver_instance)
      ( temporary_constrs,
        key_constr_map,
        key_tvar_update_list_map,
        key_clause_map,
        templates,
        tvar_update_map,
        temp_param_senv,
        qualifiers_map ) =
    (* With COAR_DUMP_SYNTH_QUERY=<dir> set, each synthesis query is written to
       <dir>/synth_<pid>_<n>.smt2 before it is asked (the process id keeps a
     forked copy's queries apart from its parent's) -- the solver's accumulated
       assertions with their tracking labels asserted, the tracked constraints
       and the temporary ones, all as plain assertions -- and its answer and wall time are appended after it.  The
       check itself tracks and pushes inside the Z3 interface, so this is the
       one place that holds every part of the query as it is asked; without the
       variable nothing is built. *)
    let key_constr_map =
      instantiate_open_universals smt_solver_instance key_constr_map
    in
    (* whether the query asked before this one ended in its own timeout: it
       selects [synthesis_oneshot_after_timeout_ms] below *)
    let after_timeout = !last_query_timed_out in
    last_query_timed_out := false;
    last_query_unsat := false;
    if Lazy.force size_probe_on then
      report_query_sizes qualifiers_map key_constr_map key_clause_map;
    declare_reached_in smt_solver_instance
      (Map.Poly.data key_constr_map @ Set.to_list temporary_constrs);
    (* the per-example copies of the datatypes ([per_example_sorts]) are
       declared to no environment when the instance is made: add them, so
       that every datatype the constraints below mention is declared to the
       solver before they are converted *)
    if config.per_example_sorts || carriers_separated_any () then
      smt_solver_instance.z3dtenv <-
        Z3Smt.Z3interface.z3_dtenv_of_formula
          ~init:smt_solver_instance.z3dtenv smt_solver_instance.ctx
          (Formula.and_of
             (Map.Poly.data key_constr_map @ Set.to_list temporary_constrs));
    if after_timeout then
      reconvert_probe ~enable:(ucore && config.compute_ucores)
        smt_solver_instance key_constr_map temporary_constrs;
    let dump_started = Common.Clock.now_float () in
    (* per template, the template parameters it mentions, one comment line
       each, so that the parameters of a dumped query can be told apart by
       the unknown whose template they belong to *)
    let template_params_lines () =
      String.concat
        (List.map (Map.Poly.to_alist templates) ~f:(fun (tvar, (_, term)) ->
             sprintf "; template %s params %s\n" (Ident.name_of_tvar tvar)
               (String.concat ~sep:" "
                  (List.filter_map
                     (Set.to_list (Logic.Term.fvs_of term))
                     ~f:(fun x ->
                       if Map.Poly.mem temp_param_senv x then
                         Some (Ident.name_of_tvar x)
                       else None)))))
    in
    (* [write_dump dir]: the query written to a new file of [dir], as
       described above; returns the file *)
    let write_dump dir =
          let n = Stdlib.( ! ) synth_query_dump_count + 1 in
          Stdlib.( := ) synth_query_dump_count n;
          let file =
            sprintf "%s/synth_%d_%d.smt2" dir
              (Pid.to_int (Core_unix.getpid ()))
              n
          in
          let ctx = smt_solver_instance.ctx in
          let s = Z3.Solver.mk_solver ctx None in
          let earlier = Z3.Solver.get_assertions smt_solver_instance.solver in
          Z3.Solver.add s earlier;
          (* a constraint an earlier round tracked comes back as [label => e]
             with [label] free, and the check enforces it; so do the dump *)
          List.iter earlier ~f:(fun e ->
              if Z3.Boolean.is_implies e then
                match Z3.Expr.get_args e with
                | label :: _
                  when Z3.Expr.is_const label && Z3.Boolean.is_bool label ->
                    Z3.Solver.add s [ label ]
                | _ -> ());
          let conv =
            Z3Smt.Z3interface.of_formula_with_z3fenv ~id ctx [] []
              smt_solver_instance.z3fenv smt_solver_instance.z3dtenv
          in
          Map.Poly.iter key_constr_map ~f:(fun phi ->
              if not (Formula.is_true phi) then Z3.Solver.add s [ conv phi ]);
          Set.iter temporary_constrs ~f:(fun phi ->
              Z3.Solver.add s [ conv phi ]);
          (* the example clause behind each tracked constraint, one comment
             line each, so that a free constant of the query can be traced to
             the example it came from *)
          let examples =
            Map.Poly.to_alist key_clause_map
            |> List.map ~f:(fun (key, cl) ->
                sprintf "; example %s: %s\n" key
                  (String.substr_replace_all ~pattern:"\n" ~with_:" "
                     (ExClause.str_of cl)))
            |> String.concat
          in
          (* and, per tracked constraint, whether it comes from an example
             clause or is one the round adds itself (bounds, the functional
             goal constraint), with its size and its free variables *)
          let examples =
            examples
            ^ String.concat
                (List.map (Map.Poly.to_alist key_constr_map)
                   ~f:(fun (key, phi) ->
                     sprintf "; tracked %s: %s, size %d, %d free variables\n"
                       key
                       (if Map.Poly.mem key_clause_map key then "example"
                        else "other")
                       (Formula.ast_size phi)
                       (Set.length (Formula.term_sort_env_of phi))))
          in
          Out_channel.write_all file
            ~data:
              (sprintf "; synthesis query %d: %d tracked, %d temporary, timeout %s\n%s%s\n(check-sat)\n"
                 n (Map.Poly.length key_constr_map)
                 (Set.length temporary_constrs)
                 (Option.value_map smt_solver_instance.smt_timeout ~default:"none"
                    ~f:string_of_int)
                 (examples ^ template_params_lines ())
                 (Z3Smt.Z3interface.dump_text s));
          file
    in
    (* With COAR_DUMP_SYNTH_SLOW_SECS=<s> as well, a query is written only
       after it is asked and only when asking it took at least [s] seconds:
       the solver then holds the same assertions (this round's tracked
       constraints among them as [label => e], which the dump enforces), and
       the cost of rendering every query is paid for the slow ones alone. *)
    let dump_slow_secs =
      match Sys.getenv "COAR_DUMP_SYNTH_QUERY" with
      | None | Some "" -> None
      | Some dir ->
          Option.map
            (Option.bind (Sys.getenv "COAR_DUMP_SYNTH_SLOW_SECS")
               ~f:Float.of_string_opt)
            ~f:(fun secs -> (dir, secs))
    in
    let dump_file =
      match (Sys.getenv "COAR_DUMP_SYNTH_QUERY", dump_slow_secs) with
      | (None | Some ""), _ | _, Some _ -> None
      | Some dir, None -> Some (write_dump dir)
    in
    let dump_result r =
      let elapsed () =
        Time_float.Span.to_sec
          (Time_float.diff (Common.Clock.now_float ()) dump_started)
      in
      let file =
        match (dump_file, dump_slow_secs) with
        | Some f, _ -> Some f
        | None, Some (dir, secs) ->
            let e = elapsed () in
            if Float.(e >= secs) then (
              let f = write_dump dir in
              Out_channel.with_file f ~append:true ~f:(fun oc ->
                  Out_channel.output_string oc
                    (sprintf "; asked in %.3f s (written after the ask)\n" e));
              Some f)
            else None
        | None, None -> None
      in
      Option.iter file ~f:(fun file ->
          Out_channel.with_file file ~append:true ~f:(fun oc ->
              Out_channel.output_string oc
                (sprintf "; answer: %s in %.3f s\n" r (elapsed ()))))
    in
    match
      (fun r ->
        dump_result
          (match r with
          | `Sat _ -> "sat"
          | `Unsat _ -> "unsat"
          | `Timeout -> "timeout"
          | `Unknown reason -> "unknown (" ^ reason ^ ")");
        r)
      @@ with_synth_check_dump
      @@ fun () ->
      Common.PhaseTime.with_phase "check" @@ fun () ->
      (* the query as asked, with pinned template parameters replaced
         ([Config.synthesis_pin_substitution]; unchanged when it is off) *)
      let pin_kcm, pin_tmp, pin_lift, pin_commit =
        pin_substitute smt_solver_instance temp_param_senv key_constr_map
          temporary_constrs
      in
      let ask ~hints ~asserted ~timeout =
        let r =
          Z3Smt.Z3interface.incr_check_sat_unsat_core
            ~tracking_state:smt_solver_instance.core_tracking ~id
            ~enable:(ucore && config.compute_ucores)
            ~timeout ~hint_assumptions:hints
            ~non_tracked:pin_tmp ~asserted
            ?fresh_labels:
              (match config.synthesis_solver with
              | Incremental -> None
              | Fresh_per_check | Fresh_after_undecided ->
                  Some smt_solver_instance.tracked_labels)
            ~fresh_after_undecided:
              (match config.synthesis_solver with
              | Fresh_after_undecided -> true
              | Incremental | Fresh_per_check -> false)
            ~split_components:
              (match config.synthesis_split_components with
              | Split_off -> `Off
              | Split_after_undecided -> `After_undecided
              | Split_first -> `First)
            ~relaxed_core:
              (let rc = config.synthesis_relaxed_core in
               if rc.total_ms <= 0 then None
               else
                 (* the droppable constraints are the examples' (the keys
                    of [key_clause_map]); the template's bound constraints
                    are kept in every relaxation *)
                 let first =
                   (* the keys, in this query, of the examples last found
                      contradictory; none unless every one of them is here *)
                   let keys =
                     List.map !ref_relaxed_core_examples ~f:(fun ex ->
                         Map.Poly.to_alist key_clause_map
                         |> List.find_map ~f:(fun (key, ex') ->
                                if ExClause.equal ex ex' then Some key
                                else None))
                   in
                   if List.for_all keys ~f:Option.is_some then
                     List.filter_opt keys
                   else []
                 in
                 Some
                   ( rc.total_ms,
                     rc.each_ms,
                     rc.max_examples,
                     (fun key -> Map.Poly.mem key_clause_map key),
                     first,
                     fun keys ->
                       ref_relaxed_core_examples :=
                         List.filter_map keys ~f:(Map.Poly.find key_clause_map)
                   ))
            ~core_minimize:config.synthesis_core_minimize
            ~oneshot_first_ms:
              (if after_timeout && config.synthesis_oneshot_after_timeout_ms > 0
               then (
                 Common.PhaseTime.event "synthesis/oneshot-after-timeout";
                 Int.max config.synthesis_oneshot_first_ms
                   config.synthesis_oneshot_after_timeout_ms)
               else config.synthesis_oneshot_first_ms)
            ~zero_pins_ms:
              (if after_timeout then config.synthesis_zero_pins_after_timeout_ms
               else 0)
            ~zero_pins:
              (if after_timeout && config.synthesis_zero_pins_after_timeout_ms > 0
               then
                 Map.Poly.fold temp_param_senv ~init:[]
                   ~f:(fun ~key:x ~data:s acc ->
                     if Term.is_int_sort (Logic.ExtTerm.to_old_sort s) then
                       Formula.eq (Term.mk_var x T_int.SInt) (T_int.zero ())
                       :: acc
                     else acc)
               else [])
            ~reparsed_ms:
              (if after_timeout then config.synthesis_reparsed_after_timeout_ms
               else 0)
            ~reparsed_first_ms:config.synthesis_reparsed_first_ms
            ~reparsed_first_min_bytes:config.synthesis_reparsed_first_min_bytes
            ~reparsed_pin_vars:
              (if (after_timeout && config.synthesis_reparsed_after_timeout_ms > 0)
                  || config.synthesis_reparsed_first_ms > 0
               then
                 Map.Poly.fold temp_param_senv ~init:[]
                   ~f:(fun ~key:x ~data:s acc ->
                     if Term.is_int_sort (Logic.ExtTerm.to_old_sort s) then
                       x :: acc
                     else acc)
               else [])
            ~arith_solver:smt_solver_instance.arith_solver
            ~relevancy:smt_solver_instance.relevancy
            ~qvars:
              (if not config.parametric.quantifier_prefix then Map.Poly.empty
               else
                 (* how many indices each template binds; the query defines the
                    prefix over that many *)
                 Map.Poly.filter ~f:(fun n -> n > 0)
                 @@ Map.Poly.map templates ~f:(fun (_, term) ->
                        let _, binds, _ = prefix_binds_of term in
                        List.length binds))
            smt_solver_instance.solver smt_solver_instance.ctx
            smt_solver_instance.z3fenv smt_solver_instance.z3dtenv pin_kcm
        in
        pin_commit ();
        match r with `Unsat core -> `Unsat (pin_lift core) | r -> r
      in
      (* the query's own budget: the instance's, capped by what is left of
         the run's deadline (capped, not stored: the doubling on a timeout
         builds on the instance's own value) *)
      let plain_timeout () =
        match PCSatCommon.SolveDeadline.remaining_ms_strict () with
        | None -> smt_solver_instance.smt_timeout
        | Some left ->
            Some
              (Option.value_map smt_solver_instance.smt_timeout ~default:left
                 ~f:(Int.min left))
      in
      (* The hinted attempt ([Config.zero_coefficient_hints]) gets half of
         the query's budget, and the query asked without hints afterwards
         gets its whole budget as before, from what the deadline leaves.  Why
         half: the plain query keeps everything it had, so a question it
         decides within its budget is still decided (unless the run's
         deadline is what binds), and the hints cost at most half a budget
         per query; below the cap, since the budget doubles on each timeout,
         half of it is the whole budget the previous ask timed out at.  On the
         question the hints were measured on, asked at the 64 s cap, 7 of 10
         seeds answered under hints within 32 s (all 10 within 43 s).  With
         no budget at all (no [smt_timeout] and no deadline) there is
         nothing to share, and no hinted attempt is made: an attempt that
         never returns could not fall back. *)
      let attempted = ref false in
      let hinted =
        let hints =
          if config.parametric.quantifier_prefix then []
          else
            zero_hints_of temp_param_senv templates qualifiers_map
            @ selector_hints_of qualifiers_map
        in
        match (hints, plain_timeout ()) with
        | [], _ | _, None -> None
        | _, Some t when t / 2 <= 0 -> None
        | _, Some t -> (
            Common.PhaseTime.with_phase "zero-hints" @@ fun () ->
            attempted := true;
            match ask ~hints ~asserted:again ~timeout:(Some (t / 2)) with
            | `Sat _ as r ->
                Common.PhaseTime.event "zero-hints/sat";
                Some r
            | _ ->
                Common.PhaseTime.event "zero-hints/fallback";
                None)
      in
      match hinted with
      | Some r -> r
      | None ->
          (* after a hinted attempt, the tracked constraints are in the solver:
             that attempt asserted them, and its hints were in a scope it
             popped, so asking with [~asserted:true] is the plain query *)
          (* [synthesis_ematching_off_quantified]: the same question with
             E-matching off first, half of the budget (as the hinted attempt
             above, and for the same reason: the plain ask after it keeps its
             whole budget); a decided answer is the query's answer *)
          let ematching_off =
            match plain_timeout () with
            | Some t
              when config.synthesis_ematching_off_quantified && t / 2 > 0
                   && (not config.parametric.quantifier_prefix)
                   && (Map.Poly.exists key_constr_map ~f:(fun phi ->
                           Formula.number_of_quantifiers phi > 0)
                      || Set.exists temporary_constrs ~f:(fun phi ->
                             Formula.number_of_quantifiers phi > 0)) -> (
                Common.PhaseTime.with_phase "ematching-off" @@ fun () ->
                let asserted = again || !attempted in
                attempted := true;
                match
                  Z3Smt.Z3interface.with_ematching false (fun () ->
                      ask ~hints:[] ~asserted ~timeout:(Some (t / 2)))
                with
                | `Sat _ as r ->
                    Common.PhaseTime.event "synthesis/ematching-off/sat";
                    Some r
                | `Unsat _ as r ->
                    Common.PhaseTime.event "synthesis/ematching-off/unsat";
                    Some r
                | _ ->
                    Common.PhaseTime.event
                      "synthesis/ematching-off/undecided";
                    None)
            | _ -> None
          in
          let r =
            match ematching_off with
            | Some r -> r
            | None ->
                ask ~hints:[]
                  ~asserted:(again || !attempted)
                  ~timeout:(plain_timeout ())
          in
          (* [cardinality_split_sorts]: an undecided query asked once per case
             of the split ([cardinality_cases], whose contract makes each
             reading below exact), each case of a solver of its own in the
             same context: every tracked constraint under its own label, the
             untracked ones beside them, the case's constraints untracked, and
             in a case where a sort has one element every binder of that sort
             instantiated at the element ([instantiate_singleton_binders]: an
             equivalence where [forall y. y = c] holds, which the case asserts,
             so the case's question is the query's question in the case).  A
             [sat] in a case is a model of the query (the case's constants
             dropped from it); [unsat] in every case is the query's [unsat],
             and the union of the cases' cores is a core: the query restricted
             to it is unsatisfiable in every case.  The first case left
             undecided ends the split, the query undecided as before.  Not on
             the quantifier-prefix route, whose query is asked as text. *)
          match r with
          | (`Timeout | `Unknown _)
            when config.cardinality_split_sorts > 0
                 && not config.parametric.quantifier_prefix -> (
              match
                cardinality_split_svars ~max:config.cardinality_split_sorts
                  (Map.Poly.data key_constr_map
                  @ Set.to_list temporary_constrs)
              with
              | [] -> r
              | svs -> (
                  Common.PhaseTime.with_phase "cardinality-split" @@ fun () ->
                  Common.PhaseTime.event
                    (sprintf "synthesis/cardinality-split/sorts-%d"
                       (List.length svs));
                  let is_case_const ((x, _), _) =
                    String.is_prefix (Ident.name_of_tvar x) ~prefix:"#card_"
                  in
                  (* COAR_SYNTH_GC_LOG: the resident set and Z3's own count
                     of what it holds at the split's start and after each
                     case; an instrument *)
                  let mem_line what =
                    if Z3Smt.Z3interface.synth_gc_log then
                      eprintf "cardsplit-mem %s rss_mb=%d z3_mb=%d\n%!" what
                        (Z3Smt.Z3interface.rss_mb ())
                        (Z3Smt.Z3interface.z3_alloc_mb ())
                  in
                  (* The query's solver carries what the plain check that
                     ran out of its budget built (Z3 held 4.3 GB after a 64 s
                     one, and the cases below then grew the process past a
                     6 GB cap): it is replaced by a fresh solver holding the
                     same assertions, the old one reset and the freed heap
                     returned ([refresh_query_solver]); only the search state
                     of the earlier checks is gone, as after a renewal. *)
                  refresh_query_solver smt_solver_instance;
                  mem_line "start";
                  let rec cases cores = function
                    | [] -> `Unsat (List.dedup_and_sort ~compare:String.compare cores)
                    | (singletons, case) :: rest -> (
                        let inst = instantiate_singleton_binders singletons in
                        (* the case's solver holds a whole copy of the query;
                           it is emptied as soon as its answer (a model read
                           into terms, a core of names) is out, so that a run
                           that splits many queries does not keep their
                           copies alive until the collector finalises them *)
                        let solver =
                          Z3.Solver.mk_solver smt_solver_instance.ctx None
                        in
                        match
                          Common.Timer.protect
                            ~finally:(fun () ->
                              Z3.Solver.reset solver;
                              mem_line "case")
                          @@ fun () ->
                          Z3Smt.Z3interface.incr_check_sat_unsat_core
                            ~tracking_state:
                              (Z3Smt.Z3interface.create_core_tracking_state ())
                            ~id ~enable:(ucore && config.compute_ucores)
                            ~timeout:(plain_timeout ())
                            ~non_tracked:
                              (Set.union
                                 (Set.Poly.map temporary_constrs ~f:inst)
                                 (Set.Poly.of_list case))
                            ~arith_solver:smt_solver_instance.arith_solver
                            ~relevancy:smt_solver_instance.relevancy
                            solver smt_solver_instance.ctx
                            smt_solver_instance.z3fenv
                            smt_solver_instance.z3dtenv
                            (Map.Poly.map key_constr_map ~f:inst)
                        with
                        | `Sat model ->
                            Common.PhaseTime.event
                              "synthesis/cardinality-split/case-sat";
                            `Sat (List.filter model ~f:(Fn.non is_case_const))
                        | `Unsat core ->
                            Common.PhaseTime.event
                              "synthesis/cardinality-split/case-unsat";
                            cases (core @ cores) rest
                        | `Timeout | `Unknown _ ->
                            Common.PhaseTime.event
                              "synthesis/cardinality-split/case-undecided";
                            r)
                  in
                  match cases [] (cardinality_cases svs) with
                  | `Unsat _ as u ->
                      Common.PhaseTime.event "synthesis/cardinality-split/unsat";
                      u
                  | `Sat _ as sat ->
                      Common.PhaseTime.event "synthesis/cardinality-split/sat";
                      sat
                  | other ->
                      Common.PhaseTime.event
                        "synthesis/cardinality-split/undecided";
                      other))
          | _ -> r
    with
    | `Sat model ->
        Debug.print @@ lazy "sat";
        let model =
          match config.candidate_literal_preference with
          | Any_literal -> model
          | General_first ->
              prefer_general_literals smt_solver_instance ~temporary_constrs
                qualifiers_map model
        in
        let model =
          if config.shrink_candidate_literals <= 0 then model
          else
            shrink_qualifier_literals smt_solver_instance ~temporary_constrs
              qualifiers_map model
        in
        let model =
          if not config.drop_candidate_literals then model
          else
            drop_qualifier_literals smt_solver_instance ~temporary_constrs
              qualifiers_map model
        in
        let model =
          match config.simple_parameters with
          | None -> model
          | Some max_den ->
              prefer_simple_parameters smt_solver_instance ~temporary_constrs
                ~max_den model
        in
        (* a model of instances only: check it against their universals, and
           ask again with the instances that refute it *)
        let refinements = refine_open_universals smt_solver_instance model in
        if not (List.is_empty refinements) then (
          let extend m =
            List.fold refinements ~init:m ~f:(fun m (key, key', _) ->
                match Map.Poly.find m key with
                | Some d -> Map.Poly.set m ~key:key' ~data:d
                | None -> m)
          in
          csolve_body ~ucore ~again:false smt_solver_instance
            ( temporary_constrs,
              Map.Poly.of_alist_exn
                (List.map refinements ~f:(fun (_, key', phi) -> (key', phi))),
              extend key_tvar_update_list_map,
              extend key_clause_map,
              templates,
              tvar_update_map,
              temp_param_senv,
              qualifiers_map ))
        else begin
        last_sat_model := model;
        record_zero_hints temp_param_senv templates qualifiers_map model;
        record_selector_hints qualifiers_map model;
        (* with COAR_DUMP_SYNTH_QUERY, the model the candidate is read from
           is appended to the query's dump: every assigned template parameter,
           and for each qualifier key its hole and qualifier, so a nonzero
           key can be traced to the literal it puts in the candidate *)
        Option.iter dump_file ~f:(fun file ->
            let key_qual = Hashtbl.Poly.create () in
            Map.Poly.iter qualifiers_map ~f:(fun holes ->
                List.iter holes ~f:(fun (hole, kqs) ->
                    List.iter kqs ~f:(fun (k, (_, _, phi)) ->
                        Hashtbl.Poly.set key_qual ~key:k ~data:(hole, phi))));
            Out_channel.with_file file ~append:true ~f:(fun oc ->
                List.iter model ~f:(fun ((x, _), t_opt) ->
                    match t_opt with
                    | None -> ()
                    | Some t ->
                        let q =
                          match Hashtbl.Poly.find key_qual x with
                          | Some (hole, phi) ->
                              sprintf " hole %s qual %s" (Ident.name_of_tvar hole)
                                (Formula.str_of phi)
                          | None -> ""
                        in
                        Out_channel.output_string oc
                          (sprintf "; model %s = %s%s\n" (Ident.name_of_tvar x)
                             (Term.str_of t) q))));
        let model =
          List.map model ~f:(fun ((x, s), t_opt) ->
              ( (x, Logic.ExtTerm.of_old_sort s),
                Option.(t_opt >>= (Logic.ExtTerm.of_old_term >> return)) ))
        in
        let cand, certs =
          Common.PhaseTime.with_phase "candidate" (fun () ->
              candidate_of_model temp_param_senv templates qualifiers_map model)
        in
        (* the cells were columns of the hypothesis space, not arguments of
           the predicate: the candidate says what the array holds at an index,
           so it is read back as a read of that array *)
        (* REACHABLE ON THE DEFAULT PATH, identity there: both rewrites below
           are the ported mechanisms' last step and are skipped when their
           field is off, leaving the candidate exactly as [candidate_of_model]
           produced it. *)
        let cand =
          if config.celled_examples <= 0 then cand else cell_to_array cand
        in
        (* the prefix was the solver's to choose, so the candidate is not the
           template's prefix but the one the model names *)
        let cand =
          if config.parametric.quantifier_prefix then
            with_chosen_prefix model cand
          else cand
        in
        Candidate (cand, certs)
        end
    | `Unsat unsat_keys ->
        last_query_unsat := true;
        Debug.print
        @@ lazy ("unsat, reason:" ^ String.concat ~sep:"," unsat_keys);
        let unsat_keys =
          if ucore && config.compute_ucores then
            (* a core through an example whose atoms need their coefficient
               bound names that bound too; still a core of this question
               ([Function.with_atom_bounds] says why).  Atoms are instantiated
               only in the examples' constraints ([key_clause_map], refined
               instances included) and in the unkeyed temporary ones; every
               other key bounds template parameters, or (the functional-goal
               constraint) instantiates functional templates, which have no
               chain atoms *)
            let keys = Map.Poly.to_alist key_tvar_update_list_map in
            let core =
              with_atom_bounds ~keys ~atoms_in:(Map.Poly.mem key_clause_map)
                ~atoms_everywhere:(not (Set.is_empty temporary_constrs))
                unsat_keys
            in
            if List.length core > List.length unsat_keys then
              Common.PhaseTime.event "synthesis/core-atom-bounds"
            else if
              (* the extension a core naming only an unknown's bounds would
                 have had, counted to tell the two rules apart *)
              List.length
                (with_atom_bounds ~keys ~atoms_in:(fun _ -> true)
                   ~atoms_everywhere:false unsat_keys)
              > List.length unsat_keys
            then Common.PhaseTime.event "synthesis/core-atom-bounds-not-needed";
            core
          else Map.Poly.keys key_clause_map (* ToDo *)
        in
        let ucores =
          Set.Poly.of_list
          @@ List.filter_map unsat_keys ~f:(fun key ->
              Map.Poly.find key_clause_map key)
        in
        if ucore && config.compute_ucores then
          Debug.print
          @@ lazy (sprintf "*** unsat cores:\n%s" (ExClauseSet.str_of ucores));
        if RLCfg.config.enable && RLCfg.config.show_unsat_core then (
          RLConfig.with_lock (fun () ->
          Debug.print_stdout
          @@ lazy
               (sprintf "unsat cores: %s" @@ Yojson.Safe.to_string
               @@ ucores_to_yojson unsat_keys);
          ()));
        let pvar_labels_map =
          List.fold unsat_keys ~init:Map.Poly.empty ~f:(fun map key ->
              match Map.Poly.find key_tvar_update_list_map key with
              | Some pvar_update_list ->
                  List.fold pvar_update_list ~init:map
                    ~f:(fun map (pvar, label) ->
                      let label = strip_atom_bound label in
                      Map.Poly.update map pvar ~f:(function
                        | Some labels -> Set.add labels label
                        | None -> Set.Poly.singleton label))
              | None -> map)
        in
        (* The starvation relaxation ([learning.blame.force_after] positive;
           it is 0 in every shipped configuration, and then nothing below is
           evaluated and the core's labels go on as they are).  It asks each
           unknown's own template which labels grow its coefficient and
           constant bounds: the label type is extensible with constructors per
           template module, and naming one module's [Coeff] here once handed
           it to functional, well-founded and other templates, which fail on a
           label that is not theirs. *)
        let pvar_labels_map =
          if config.learning.blame.force_after <= 0 then pvar_labels_map
          else
            (* Which bounds the template in use states: the (unknown, label)
               pairs the candidate search's own query carried a constraint
               for.  That query is the one asked of [default_smt_instance];
               the qualifier-learning attempts ask other instances about
               other templates (an array unknown's last attempt, for one,
               states coefficient bounds the template in use has no atom
               for), so they are judged by the latest candidate search's
               pairs, not their own.  Computed only when the relaxation can
               fire. *)
            let () =
              if phys_equal smt_solver_instance default_smt_instance then
                main_query_offered :=
                  lazy
                    (Map.Poly.fold key_tvar_update_list_map
                       ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
                         List.fold data ~init:acc ~f:(fun acc (pvar, label) ->
                             Set.add acc (pvar, strip_atom_bound label))))
            in
            Template.Function.relax_starved
              ~template_of:(Map.Poly.find template_modules)
              ~offered:(fun pvar label ->
                Set.mem (Lazy.force !main_query_offered) (pvar, label))
              ~force_after:config.learning.blame.force_after
              ~starved_coeff:unsats_without_updating_coefficients
              ~starved_const:unsats_without_updating_consts pvar_labels_map
        in
        let pvar_labels_map =
          pvar_labels_map |> Map.Poly.to_alist
          |> List.classify (fun (pvar1, _) (pvar2, _) ->
              if
                PCSP.Problem.is_parity_pred APCSP.problem pvar1
                && PCSP.Problem.is_parity_pred APCSP.problem pvar2
              then
                match
                  ( PCSP.Problem.kind_of APCSP.problem pvar1,
                    PCSP.Problem.kind_of APCSP.problem pvar2 )
                with
                | Kind.Parity (nwf1, _), Kind.Parity (nwf2, _) ->
                    Ident.tvar_equal nwf1.Kind.name nwf2.Kind.name
                | _, _ -> assert false
              else if
                PCSP.Problem.is_nwf_pred APCSP.problem pvar1
                && PCSP.Problem.is_nwf_pred APCSP.problem pvar2
              then
                match
                  ( PCSP.Problem.kind_of APCSP.problem pvar1,
                    PCSP.Problem.kind_of APCSP.problem pvar2 )
                with
                | Kind.NWF (nwf1, _), Kind.NWF (nwf2, _) ->
                    Ident.tvar_equal nwf1.Kind.name nwf2.Kind.name
                | _, _ -> assert false
              else Ident.tvar_equal pvar1 pvar2)
          |> List.fold ~init:Map.Poly.empty ~f:(fun map pvar_labels_list ->
              let pvar, _ = List.hd_exn pvar_labels_list in
              let labels =
                Set.Poly.union_list @@ List.map pvar_labels_list ~f:snd
              in
              Map.Poly.update map pvar ~f:(function
                | Some labels' -> Set.union labels' labels
                | None -> labels))
        in
        UnsatCore (ucores, pvar_labels_map)
    (*| `Unknown _reason -> (*failwith reason*)(*UnsatCore Map.Poly.empty*) (*ToDo*)*)
    | `Unknown reason ->
        Debug.print @@ lazy ("unknown:" ^ reason);
        UnsatCore
          ( Set.Poly.empty,
            Map.Poly.map tvar_update_map ~f:(fun _ ->
                Set.Poly.singleton TimeOut) )
    | exception Timer.Timeout ->
        (* The process timer's [Timer.Timeout] is the one-shot SIGALRM a caller
           arms around a whole constraint-solving call (e.g. the budget given
           to [PCSPSolver.solve ~timeout]).  Nothing inside the synthesis arms
           that timer -- a nested [Timer.enable_timeout] is masked by the
           outermost one, and the query's own budget is Z3's [timeout]
           parameter, answered as [`Timeout] below -- so the exception can only
           be the caller's, and it is re-raised so that the caller's budget
           ends the call.  Read as the query's own timeout instead, it would
           spend the one-shot alarm and leave nothing bounding the rest of the
           call: a refinement handed to PCSat at an 8 s budget was seen still
           synthesising, query after query, 50 s later.

           The callers' contract: every place that arms the timer around a
           PCSat call maps the propagated [Timer.Timeout] to a timeout answer.
           [PCSPSolver.Solver.solve] and [solve_with_kind_certificates] (the
           calls MuStrat and RCaml make with a budget) answer
           [PCSP.Problem.Timeout], and MuVal's interactive refinement does the
           same with its own handler.  A run that arms no timer (a plain PCSat
           or MuVal run) never sees the exception.  A new caller that arms the
           timer around PCSat must keep this contract. *)
        raise Timer.Timeout
    | `Timeout ->
        Debug.print
        @@ lazy
             ("timeout: "
             ^ Option.value_map ~default:"none" ~f:string_of_int
                 smt_solver_instance.smt_timeout);
        (* give this solver instance twice the budget next time, and only this
           one: the call sites hand [csolve] different instances -- the default
           one, one per partial-solution target, and throwaways -- and a budget
           shared between them means a hard query against one target relaxes
           the deadline for every other.

           What happens next: this answer labels every predicate [TimeOut],
           which every template module ignores, so the shape is unchanged; the
           caller then regenerates the templates and renews every instance,
           and that timeout-only rebuild keeps the doubled budget (were it
           reset, the same query -- fresh parameter names, same shape, same
           examples -- would be asked again at the budget that just ran out).
           The doubling is capped by [max_synthesis_timeout] (default four
           times the configured budget). *)
        smt_solver_instance.smt_timeout <-
          SynthesisBudget.after_timeout ~keep:true ~cap:synthesis_timeout_cap
            smt_solver_instance.smt_timeout;
        smt_solver_instance.timed_out_since_renew <- true;
        last_query_timed_out := true;
        UnsatCore
          ( Set.Poly.empty,
            Map.Poly.map tvar_update_map ~f:(fun _ ->
                Set.Poly.singleton TimeOut) )

  (* [oracle_pin]: the loaded solution of [tvar] as a closed lambda over the
     unknown's parameters, when [tvar] is named in [oracle_pin] and the
     solution's parameter sorts are the unknown's [sort]'s arguments; [None]
     otherwise (reported once per unknown when it is named) *)
  let oracle_pin_reported : string Hash_set.t = Hash_set.create (module String) (* global-ok: one functor application per solve *)

  let oracle_pin_lambda (vs : VersionSpace.t) tvar (sort : Logic.Sort.t) =
    let name = Ident.name_of_tvar tvar in
    if
      not
        (List.mem config.oracle_pin name ~equal:String.equal
        || PCSatCommon.FnAssume.mem name)
    then None
    else
      let report why =
        if Hash_set.strict_add oracle_pin_reported name |> Result.is_ok then
          Stdlib.prerr_endline
          @@ sprintf "[oracle-pin] %s left to its template: %s" name why;
        None
      in
      match vs.VersionSpace.oracle with
      | None -> report "no oracle solution is loaded (set load_oracle_sol)"
      | Some (_, sol) -> (
          match
            Set.find sol ~f:(fun (pvar, _) ->
                String.equal (Ident.name_of_pvar pvar) name)
          with
          | None -> report "the loaded solution does not define it"
          | Some (_, (params, phi)) ->
              let psorts = List.map params ~f:(snd >> Logic.ExtTerm.of_old_sort) in
              let asorts = Logic.Sort.args_of sort in
              if
                List.length psorts <> List.length asorts
                || not (List.for_all2_exn psorts asorts ~f:Stdlib.( = ))
              then report "its parameter sorts are not the unknown's"
              else if
                not
                  (Set.is_subset (Formula.tvs_of phi)
                     ~of_:(Set.Poly.of_list (List.map params ~f:fst)))
              then report "the solution has free variables"
              else (
                if Hash_set.strict_add oracle_pin_reported name |> Result.is_ok
                then
                  Stdlib.prerr_endline
                  @@ sprintf "[oracle-pin] %s pinned to the loaded solution" name;
                Some
                  (Logic.Term.mk_lambda
                     (Logic.of_old_sort_env_list params)
                     (Logic.ExtTerm.of_old_formula phi))))

  (* [coupled_sign_rank] (see the field): the labels of the coupled
     templates.  [CoupledBound] labels the bounds of the shared form's
     coefficients and of the class values, [CoupledShape] is the coupled
     templates' own label (the one the examples that mention them carry).
     Neither reaches a template module: [coupled_update] removes them. *)
  type parameter_update_type += CoupledBound | CoupledShape

  type coupled_pair = {
    cu : Ident.tvar;  (** the functional unknown *)
    cw : Ident.tvar;  (** the well-foundedness unknown it steers *)
    fn : PCSatCommon.FnAssume.unknown;
    wparams : sort_env_list;  (** [w]'s parameters: [y] then [y'] *)
    class_values : int list;  (** the values [vp], [vn], [vz] range over *)
  }

  (* the pairs of the problem, each functional unknown and each
     well-foundedness unknown in at most one; [[]] when the option is off.
     Pre: [PCSatCommon.FnAssume.paired_wfs] gives [w]'s parameters as [u]'s
     inputs at the current state followed by those at the next, all integer,
     so [L] reads [y] and [y'] position for position. *)
  let coupled_pairs : coupled_pair list Lazy.t =
    lazy
      (if not config.coupled_sign_rank then []
       else
         let module FA = PCSatCommon.FnAssume in
         let pcsp = APCSP.problem in
         match (FA.functional_unknowns pcsp, FA.old_clauses pcsp) with
         | Some us, Some clauses ->
             let pairs, _ =
               List.fold us ~init:([], Set.Poly.empty) ~f:(fun (acc, used) u ->
                   match
                     List.find (FA.paired_wfs pcsp clauses u) ~f:(fun (w, _) ->
                         not (Set.mem used w))
                   with
                   | None -> (acc, used)
                   | Some (w, wparams) ->
                       let vs = FA.result_values clauses u in
                       let class_values =
                         List.dedup_and_sort ~compare:Int.compare
                           ([ -1; 0; 1 ] @ vs @ List.map vs ~f:(fun v -> v + 1))
                       in
                       Common.PhaseTime.event "coupled-sign-rank/pair";
                       Stdlib.prerr_endline
                       @@ sprintf "[coupled-sign-rank] %s ranked by %s"
                            (Ident.name_of_pvar u.FA.pvar)
                            (Ident.name_of_pvar w);
                       ( {
                           cu = Ident.pvar_to_tvar u.FA.pvar;
                           cw = Ident.pvar_to_tvar w;
                           fn = u;
                           wparams;
                           class_values;
                         }
                         :: acc,
                         Set.add used w ))
             in
             List.rev pairs
         | _ -> [])

  (* the functional unknowns whose coupling has been dropped in this solve *)
  let coupled_dropped : string Hash_set.t = Hash_set.create (module String) (* global-ok: one functor application per solve *)

  let coupled_live () =
    List.filter (Lazy.force coupled_pairs) ~f:(fun p ->
        not (Hash_set.mem coupled_dropped (Ident.name_of_tvar p.cu)))

  let drop_coupling why p =
    if Hash_set.strict_add coupled_dropped (Ident.name_of_tvar p.cu) |> Result.is_ok
    then (
      Common.PhaseTime.event ("coupled-sign-rank/dropped-" ^ why);
      Stdlib.prerr_endline
      @@ sprintf "[coupled-sign-rank] %s/%s back to their templates at cpu %.1f s: %s"
           (Ident.name_of_tvar p.cu) (Ident.name_of_tvar p.cw)
           (Stdlib.Sys.time ()) why)

  (* [coupled_instances ()]: for each live pair, the coupled templates of
     [u] and [w] over fresh parameters, as (lambda, labelled parameter
     constraints, parameter sorts); the constraints are given once, with [u].
     Post: [u]'s lambda is single-valued and total in its last parameter for
     every parameter value, and [w]'s is a well-founded relation for every
     parameter value (see the field). *)
  let coupled_instances () =
    List.fold (coupled_live ()) ~init:Map.Poly.empty ~f:(fun acc p ->
        let inputs, r = PCSatCommon.FnAssume.inputs_and_result p.fn in
        let n = List.length inputs in
        let a = List.init n ~f:(fun _ -> Ident.mk_fresh_parameter ()) in
        let vp = Ident.mk_fresh_parameter () in
        let vn = Ident.mk_fresh_parameter () in
        let vz = Ident.mk_fresh_parameter () in
        let pv x = Term.mk_var x T_int.SInt in
        let lin xs =
          List.fold2_exn a xs ~init:(T_int.zero ()) ~f:(fun acc ai (x, s) ->
              T_int.mk_add acc (T_int.mk_mul (pv ai) (Term.mk_var x s)))
        in
        let zero = T_int.zero () in
        let l = lin inputs in
        let rv = Term.mk_var (fst r) (snd r) in
        let ubody =
          Formula.or_of
            [
              Formula.and_of [ Formula.gt l zero; Formula.eq rv (pv vp) ];
              Formula.and_of [ Formula.lt l zero; Formula.eq rv (pv vn) ];
              Formula.and_of [ Formula.eq l zero; Formula.eq rv (pv vz) ];
            ]
        in
        let ys, ys' = List.split_n p.wparams n in
        let ly = lin ys and ly' = lin ys' in
        let wbody =
          Formula.or_of
            [
              Formula.and_of
                [
                  Formula.gt ly zero;
                  Formula.lt (T_int.mk_neg ly) ly';
                  Formula.lt ly' ly;
                ];
              Formula.and_of
                [
                  Formula.lt ly zero;
                  Formula.lt ly ly';
                  Formula.lt ly' (T_int.mk_neg ly);
                ];
            ]
        in
        let bounds =
          Formula.and_of
          @@ List.concat_map a ~f:(fun ai ->
              [
                Formula.leq (T_int.from_int (-1)) (pv ai);
                Formula.leq (pv ai) (T_int.from_int 1);
              ])
          @ [ Formula.or_of (List.map a ~f:(fun ai -> Formula.neq (pv ai) zero)) ]
          @ List.map [ vp; vn; vz ] ~f:(fun v ->
              Formula.or_of
                (List.map p.class_values ~f:(fun c ->
                     Formula.eq (pv v) (T_int.from_int c))))
        in
        let lam params body =
          Logic.Term.mk_lambda
            (Logic.of_old_sort_env_list params)
            (Logic.ExtTerm.of_old_formula body)
        in
        let senv =
          Map.Poly.of_alist_exn
          @@ List.map (a @ [ vp; vn; vz ]) ~f:(fun x -> (x, Logic.IntTerm.SInt))
        in
        acc
        |> Map.Poly.set ~key:p.cu
             ~data:
               ( lam p.fn.PCSatCommon.FnAssume.params ubody,
                 [ (true, CoupledBound, Logic.ExtTerm.of_old_formula bounds) ],
                 senv )
        |> Map.Poly.set ~key:p.cw ~data:(lam p.wparams wbody, [], senv))

  (* [TemplateUpdateStrategy.update] with the coupled labels taken out of the
     core's labels first, dropping each pair the core blames: a core that
     names the coupled unknowns and no other unknown (so no other template
     can grow to fit the examples).  A restart ([None]) keeps every
     coupling: it says the search went [restart_threshold] rounds without a
     template update, which is no evidence against the coupled family.  Post: no label passed on is
     [CoupledBound] or [CoupledShape]. *)
  let coupled_update template_modules num_iters state labels =
    let labels =
      match (Lazy.force coupled_pairs, labels) with
      | [], _ -> labels
      | _, None -> None
      | pairs, Some m ->
          let has tvar l =
            match Map.Poly.find m tvar with
            | Some ls -> Set.mem ls l
            | None -> false
          in
          List.iter pairs ~f:(fun p ->
              if has p.cu CoupledBound || has p.cw CoupledBound then
                (* not evidence against the family: on the TS-GNI
                   encodings the cores named the coupled bounds every few
                   rounds before the coupled family answered, and so did
                   minimised cores ([synthesis_core_minimize]), within the
                   first 4-70 s of every run *)
                Common.PhaseTime.event "coupled-sign-rank/bounds-blamed"
              else if
                (has p.cu CoupledShape || has p.cw CoupledShape)
                && Map.Poly.for_alli m ~f:(fun ~key ~data ->
                       Set.is_empty data || Ident.tvar_equal key p.cu
                       || Ident.tvar_equal key p.cw)
              then drop_coupling "shape" p);
          Some
            (Map.Poly.filter_map m ~f:(fun ls ->
                 let ls =
                   Set.filter ls ~f:(fun l ->
                       not
                         (Stdlib.( == ) l CoupledBound
                         || Stdlib.( == ) l CoupledShape))
                 in
                 if Set.is_empty ls then None else Some ls))
    in
    TemplateUpdateStrategy.update template_modules num_iters state labels

  let initialize_templates ~ucore vs =
    current_vs := Some vs;
    if Option.is_none ucore then
      Map.Poly.iteri !tuple_tables
        ~f:(fun ~key:tvar ~data:(positions, _, row_count) ->
          Hashtbl.Poly.set tuple_counts_at_rebuild ~key:tvar
            ~data:(!row_count (tuples_of_examples vs tvar positions)));
    let init =
      (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
    in
    let coupled_now = coupled_instances () in
    Map.Poly.fold (PCSP.Problem.senv_of APCSP.problem) ~init
      ~f:(fun
          ~key:tvar
          ~data:sort
          (temp_param_senv, template_map, temp_param_cnstrs, quals_map)
        ->
        let (module FT) = Map.Poly.find_exn template_modules tvar in
        let pvar = Ident.tvar_to_pvar tvar in
        let template, temp_param_cnstrs', temp_param_senv', hole_qualifiers_map
            =
          FT.gen_template ~ucore @@ VersionSpace.hspace_of_pvar pvar vs
        in
        let celled =
          CellArray.has_cell_columns ~arity:(Logic.Sort.arity_of sort) (snd template)
        in
        let pinned =
          if
            celled
            || (List.is_empty config.oracle_pin
               && not (PCSatCommon.FnAssume.active ()))
          then None
          else oracle_pin_lambda vs tvar sort
        in
        let coupled =
          if Option.is_some pinned then None
          else Map.Poly.find coupled_now tvar
        in
        let template, temp_param_cnstrs', temp_param_senv', hole_qualifiers_map
            =
          match (pinned, coupled) with
          | Some lam, _ -> ((fst template, lam), [], Map.Poly.empty, [])
          | None, Some (lam, cnstrs, senv) ->
              ((CoupledShape, lam), cnstrs, senv, [])
          | None, None ->
              (template, temp_param_cnstrs', temp_param_senv', hole_qualifiers_map)
        in
        let tt = table_of ~celled vs pvar in
        (* The rows of the extended table carry the template's cell columns, so
           the parameters its qualifiers are read against are the template's
           own -- the predicate's parameters followed by the cells -- and not
           the predicate's alone.  Taken from a hole's qualifier rather than
           rebuilt, so that the two cannot disagree.

           Restricted to the template's LEADING lambda binders, because those
           are what a celled atom's arguments are substituted for.  A template
           that quantifies inside its body (quantifiers per array) builds its
           holes over the index variables as well, placed between the
           predicate's parameters and the cells; kept in the list they made it
           one longer than every celled atom, and the substitution refused.
           Left out, a qualifier reading an index variable has that variable
           free at every row and is recorded undecided -- which is what the
           uncelled table does with the same qualifiers, its list being the
           predicate's parameters alone.  Where the template binds nothing
           under its lambdas the filter is the identity. *)
        (if config.celled_examples > 0 && celled then
           match hole_qualifiers_map with
           | (_, (_, (env, _)) :: _) :: _ ->
               let lambda_params =
                 List.map ~f:fst @@ fst @@ Logic.Term.let_lam (snd template)
               in
               TruthTable.set_params tt
                 (List.filter env ~f:(fun (x, _) ->
                      List.mem lambda_params x ~equal:Ident.tvar_equal))
           | _ -> ());
        (match
           if Option.is_some pinned || Option.is_some coupled then None
           else FT.kind_cert_template ()
         with
        | Some c ->
            ref_cert_templates :=
              Map.Poly.update !ref_cert_templates tvar ~f:(function
                | None -> [ c ]
                | Some l -> c :: l)
        | None -> ());
        let hole_qualifiers_map =
          List.map hole_qualifiers_map ~f:(fun (tvar, quals) ->
              ( tvar,
                List.map quals ~f:(fun (tvar, (env, phi)) ->
                    ( tvar,
                      ( TruthTable.index_of_qual
                          ~print:
                            (if print_log then Debug.print ~id else fun _ -> ())
                          ~id tt vs.fenv
                          (VersionSpace.qdeps_of pvar vs)
                          phi,
                        env,
                        phi ) )) ))
        in
        ( Map.force_merge temp_param_senv temp_param_senv',
          Map.Poly.add_exn template_map ~key:tvar
            (* REACHABLE ON THE DEFAULT PATH: the guard's [else] is the sort
               the predicate was declared with, which is what was recorded
               here before. *)
            ~data:
              ( (if config.celled_examples <= 0 then sort
                 else with_cells_in_sort ~pred:tvar sort (snd template)),
                template ),
          List.fold temp_param_cnstrs' ~init:temp_param_cnstrs
            ~f:(fun acc elem ->
              match Map.Poly.find acc tvar with
              | None ->
                  Map.Poly.add_exn acc ~key:tvar ~data:(Set.Poly.singleton elem)
              | Some data ->
                  Map.Poly.set acc ~key:tvar ~data:(Set.add data elem)),
          Map.Poly.add_exn quals_map ~key:tvar ~data:hole_qualifiers_map ))

  let reduce_quals_terms vs =
    if config.learning.reduce_quals_terms then (
      let reduced_quals pvar =
        let tt = TruthTable.get_table vs.VersionSpace.truth_table pvar in
        let qlist = List.init (TruthTable.length_of_quals tt) ~f:Fn.id in
        let alist =
          Map.Poly.of_alist_exn
          @@ List.init (TruthTable.length_of_atoms tt) ~f:(fun i ->
              (i, 0 (* dummy *)))
        in
        Set.Poly.of_list
        @@ List.map ~f:(IncrArray.get tt.qarr)
        @@ TruthTable.reduced_qlist_of ~require_evidence:true tt (qlist, alist)
      in
      let reduced_terms_map = VersionSpace.terms_map_of (*ToDo*) vs in
      let changed = ref false in
      Map.Poly.iteri template_modules ~f:(fun ~key ~data:(module FT) ->
          let pvar = Ident.tvar_to_pvar key in
          let reduced_quals = reduced_quals pvar in
          let reduced_terms = Hashtbl.Poly.find_exn reduced_terms_map pvar in
          let hspace = VersionSpace.hspace_of_pvar pvar vs in
          let quals_changed = not (Set.eqlen reduced_quals hspace.quals) in
          let terms_changed = not (Set.eqlen reduced_terms hspace.terms) in
          changed :=
            !changed
            || reduced_vocabulary_is_progress (module FT) ~quals_changed
                 ~terms_changed;
          let hspace =
            { hspace with quals = reduced_quals; terms = reduced_terms }
          in
          VersionSpace.set_hspace key hspace vs);
      !changed)
    else false

  (* The unknowns whose generated qualifiers are not built yet, each with
     the suspended build: the qualifiers, terms and constants
     [quals_terms_map] would have started it with. *)
  let pending_quals =
    (* global-ok: a field of this functor's instance, which is made per problem solved *)
    Hashtbl.Poly.create ()

  (* Per unknown, its hypothesis space's qualifiers, terms and constants, as
     the next [update_hspaces] starts from: the generated ones adjusted by
     the template, and those learned since.
     Under [defer_unread], an unknown whose template does not read its
     generated qualifiers at the start ([Function.Type.reads_generated_qualifiers])
     starts with all three empty and its build in [pending_quals]; it is
     counted as the phase-report event [quals-deferred].  For such an unknown
     the template's terms do not depend on the build (its adjustment derives
     no term, and [learning.extract.terms] is off), so what the template
     reads is unchanged.  [force_pending_quals] adds the build in. *)
  let quals_terms_map =
    Map.Poly.mapi template_modules ~f:(fun ~key ~data:(module FT) ->
        let pvar = Ident.tvar_to_pvar key in
        let build () =
          let quals =
            match Map.Poly.find extracted_qualifiers pvar with
            | Some (_, quals) -> quals ()
            | None -> Set.Poly.empty
          in
          let terms =
            match Map.Poly.find extracted_terms pvar with
            | Some (_, terms) -> terms
            | None -> Set.Poly.empty
          in
          let consts =
            match Map.Poly.find extracted_consts pvar with
            | Some consts -> consts ()
            | None -> Set.Poly.empty
          in
          let quals, terms =
            (
              Debug.print
              @@ lazy
                   (sprintf "adjusting qualifiers for %s:\n%s\n"
                      (Ident.name_of_tvar key)
                      (String.concat_map_set ~sep:"\n" ~f:Formula.str_of quals));
              Debug.print
              @@ lazy
                   (sprintf "adjusting terms for %s:\n%s\n"
                      (Ident.name_of_tvar key)
                      (String.concat_map_set ~sep:"\n" ~f:Term.str_of terms)));
            (* adjust the extracted qualifiers and terms to establish the initial qualifiers and terms *)
            Common.PhaseTime.with_phase "adjust-quals-terms" (fun () ->
                FT.adjust_quals_terms (quals, terms))
          in
          (
            Debug.print
            @@ lazy
                 (sprintf "adding qualifiers for %s @ init:\n%s\n"
                    (Ident.name_of_tvar key)
                    (String.concat_map_set ~sep:"\n" ~f:Formula.str_of quals));
            Debug.print
            @@ lazy
                 (sprintf "adding terms for %s @ init:\n%s\n"
                    (Ident.name_of_tvar key)
                    (String.concat_map_set ~sep:"\n" ~f:Term.str_of terms));
            Debug.print
            @@ lazy
                 (sprintf "adding constants for %s @ init:\n%s\n"
                    (Ident.name_of_tvar key)
                    (String.concat_map_set ~sep:"\n" ~f:Term.str_of consts)));
          (quals, terms, consts)
        in
        if defer_unread && not (FT.reads_generated_qualifiers ()) then (
          Common.PhaseTime.event "quals-deferred";
          Debug.print
          @@ lazy
               (sprintf "qualifiers of %s deferred: its template reads none"
                  (Ident.name_of_tvar key));
          Hashtbl.Poly.set pending_quals ~key ~data:build;
          (ref Set.Poly.empty, ref Set.Poly.empty, ref Set.Poly.empty))
        else
          let quals, terms, consts = build () in
          (ref quals, ref terms, ref consts))

  (* Adds the deferred build of [key]'s qualifiers, terms and constants to
     what [quals_terms_map] holds for it, once; nothing for an unknown with
     none pending.  Afterwards the three are what they would have been had
     the build been made at the start, since everything else adds to them
     by union.  The build leaves the table only once it has returned, so one
     cut short by a timeout is made again at the next call.  Counted as the
     phase-report event [quals-deferred-built]. *)
  let force_pending_quals key =
    match Hashtbl.Poly.find pending_quals key with
    | None -> ()
    | Some build ->
        let quals, terms, consts =
          Common.PhaseTime.with_phase "deferred-quals" build
        in
        Hashtbl.Poly.remove pending_quals key;
        Common.PhaseTime.event "quals-deferred-built";
        Debug.print
        @@ lazy
             (sprintf "deferred qualifiers of %s built: %d"
                (Ident.name_of_tvar key) (Set.length quals));
        let ref_quals, ref_terms, ref_consts =
          Map.Poly.find_exn quals_terms_map key
        in
        ref_quals := Set.union quals !ref_quals;
        ref_terms := Set.union terms !ref_terms;
        ref_consts := Set.union consts !ref_consts

  (* Under [staged_step_preimages], the unknowns whose staged qualifiers have
     been released (see [release_step_preimages]) *)
  let released_step_preimages = Hash_set.Poly.create () (* global-ok: one functor application per solve *)

  (* Under [staged_step_preimages], once a template update has been made
     ([template_updates] > 0): adds to [key]'s qualifiers, once, the full
     generator's set for it, adjusted by its template as at the start, and
     the constants that set offers when constants are read off qualifiers.
     Contract: afterwards [key]'s qualifiers contain what the start would
     have given it with the family on, together with everything it held, so
     only the moment the family's atoms enter moves; nothing is removed.
     Counted as the phase-report event [step-preimages-released]; the
     eliminations the full generator makes are counted, as with the family
     on from the start, as the phase [step-preimage]. *)
  let release_step_preimages key (module FT : Template.Function.Type) =
    if
      staged_step_preimages
      && !template_updates > 0
      && not (Hash_set.mem released_step_preimages key)
    then
      let pvar = Ident.tvar_to_pvar key in
      match Map.Poly.find extracted_qualifiers pvar with
      | None -> Hash_set.add released_step_preimages key
      | Some (args, _) ->
          let (module G) = Lazy.force full_qualifier_generator in
          let full =
            Common.PhaseTime.with_phase "step-preimages-release" @@ fun () ->
            Set.Poly.map ~f:snd
            @@ G.generate pvar args Set.Poly.empty
                 (Map.Poly.empty, ClauseGraph.create ())
                 0
          in
          let full, _ = FT.adjust_quals_terms (full, Set.Poly.empty) in
          let ref_quals, _, ref_consts = Map.Poly.find_exn quals_terms_map key in
          let added = Set.diff full !ref_quals in
          Common.PhaseTime.event "step-preimages-released";
          Debug.print
          @@ lazy
               (sprintf "staged qualifiers of %s released: %d added\n%s\n"
                  (Ident.name_of_tvar key) (Set.length added)
                  (String.concat_map_set ~sep:"\n" ~f:Formula.str_of added));
          ref_quals := Set.union added !ref_quals;
          (* marked only now: a release cut short by a timeout is made again *)
          Hash_set.add released_step_preimages key;
          if
            config.learning.extract.constants
            &&
            match config.learning.extract.constants_from with
            | Its_qualifiers -> true
            | Clauses_mentioning_it | All_clauses -> false
          then ref_consts := Set.union (consts_in_formulas added) !ref_consts

  (* Per ordinary predicate, the argument components every clause requiring
     it quantifies away (see [QuantifiedAwayPaths]); empty under
     [quantified_away_components = Keep].  Read off the problem being
     solved, once. *)
  let quantified_away_paths =
    lazy
      (match config.quantified_away_components with
       | Keep -> Map.Poly.empty
       | Avoid_unguarded | Avoid_self_guarded ->
         let m =
           Common.PhaseTime.with_phase "quantified-away-paths" @@ fun () ->
           QuantifiedAwayPaths.of_problem
             ~self_guarded:
               (match config.quantified_away_components with
               | Avoid_self_guarded -> true
               | Keep | Avoid_unguarded -> false)
             APCSP.problem
         in
         Map.Poly.iteri m ~f:(fun ~key ~data ->
             Debug.print
             @@ lazy
                  (sprintf "quantified-away components of %s: %s"
                     (Ident.name_of_tvar key)
                     (String.concat_map_list ~sep:", " data ~f:(fun (i, p) ->
                          sprintf "%d.%s" i (String.concat ~sep:"." p)))));
         m)

  (* per unknown, the hypothesis-space updates made so far in this solve;
     counted only while the hypothesis-space dump is on *)
  let hspace_rounds = (* global-ok: one per [Make] instance *) Hashtbl.Poly.create ()

  let update_hspaces vs =
    Map.Poly.iteri template_modules ~f:(fun ~key ~data:(module FT) ->
        let name = Ident.name_of_tvar key in
        Debug.print @@ lazy ("** updating the hypothesis space of " ^ name);
        (* every update of the templates is followed by this one before
           they are built again, so a template grown to read its generated
           qualifiers finds them here *)
        if FT.reads_generated_qualifiers () then (
          force_pending_quals key;
          release_step_preimages key (module FT));
        let ref_quals, ref_terms, ref_consts =
          Map.Poly.find_exn quals_terms_map key
        in
        let hspace =
          Common.PhaseTime.with_phase "update-hspace" @@ fun () ->
          FT.update_hspace
            {
              (VersionSpace.hspace_of_pvar (Ident.Pvar name) vs) with
              params = FT.params_of ();
              quals = !ref_quals;
              terms = !ref_terms;
              consts = !ref_consts;
            }
        in
        let hspace =
          match Map.Poly.find (Lazy.force quantified_away_paths) key with
          | None -> hspace
          | Some paths ->
              Common.PhaseTime.with_phase "quantified-away-filter" @@ fun () ->
              let touches = QuantifiedAwayPaths.term_touches hspace.params paths in
              let quals =
                Set.filter hspace.quals
                  ~f:
                    (Fn.non
                    @@ QuantifiedAwayPaths.formula_touches hspace.params paths)
              in
              let terms = Set.filter hspace.terms ~f:(Fn.non touches) in
              Debug.print
              @@ lazy
                   (sprintf
                      "[%s] quantified-away components %s: %d of %d \
                       qualifiers and %d of %d terms kept"
                      name
                      (String.concat_map_list ~sep:", " paths
                         ~f:(fun (i, p) ->
                           sprintf "%d.%s" i (String.concat ~sep:"." p)))
                      (Set.length quals) (Set.length hspace.quals)
                      (Set.length terms) (Set.length hspace.terms));
              {
                hspace with
                quals;
                terms;
                qdeps = Map.Poly.filter_keys hspace.qdeps ~f:(Set.mem quals);
              }
        in
        Debug.print
        @@ lazy
             (sprintf "[%s](%s):\n#quals: %d\n#terms: %d\n#consts: %d\n%s" name
                (str_of_sort_env_list Term.str_of_sort hspace.params)
                (Set.length hspace.quals) (Set.length hspace.terms)
                (Set.length hspace.consts) (FT.str_of ()));
        if false then
          Debug.print @@ lazy (VersionSpace.str_of_hspace name hspace);
        if Template.Vocabulary.enabled () then (
          let round =
            1 + Option.value ~default:0 (Hashtbl.Poly.find hspace_rounds key)
          in
          Hashtbl.Poly.set hspace_rounds ~key ~data:round;
          Template.Vocabulary.dump_hspace ~name ~round hspace);
        VersionSpace.set_hspace key hspace vs);
    (* a census line, read by nothing *)
    if Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS") then
      eprintf "[hspace-census] normal forms reused=%d computed=%d quals=%d\n%!"
        (Atomic.get HypSpace.normalize_memo_hits)
        (Atomic.get HypSpace.normalize_memo_misses)
        (Map.Poly.fold template_modules ~init:0 ~f:(fun ~key ~data:_ n ->
             n
             + Set.length
                 (VersionSpace.hspace_of_pvar
                    (Ident.Pvar (Ident.name_of_tvar key))
                    vs)
                   .quals));
    Common.PhaseTime.with_phase "truth-table" @@ fun () ->
    VersionSpace.update_truth_table
      ~print:(if print_log then Debug.print ~id else fun _ -> ())
      ~id vs

  (* [adm_bottom_refutation vs ucores]: a negative example of [ucores] that no
     admissible interpretation of the unknowns satisfies, with the witness of
     that refutation recorded in [vs]; [None] if [ucores] holds none.

     The rule ([AdmBottom]): every solution makes an admissible unknown true
     at the least element of its domain, whatever its other arguments are,
     provided each of them is a parameter or a constant inside every domain a
     [Prop] argument can have.  An example clause whose only positive
     literals are [false] and whose negative atoms are all such facts says
     [forall params. not (P1(..) /\ ...)], and the instance at in-domain
     values of the parameters is false in every solution.  Examples are
     consequences of the problem (instances of its clauses, or derived from
     them by resolution against examples), hence the problem has no solution.
     Like every other refutation of the solver, this one is of the problem
     with [Prop] read as [Real]; it stands for the problem over the true
     domains under the same conditions as they do, since the restriction of a
     solution to the reals keeps the facts named.  Assumes every parameter
     sort denotes a non-empty set, as every sort of an SMT-LIB theory does.

     Declined (the example is left alone): a guarded parametric atom (its
     guard may be unsatisfiable, and then the atom claims nothing), an answer
     value that does not simplify to the literal least element, a
     tuple-valued or [Adm_conditional] unknown (whose least element is a
     pair), an argument outside the facts' reach, and an atom of any other
     kind.

     Witness: a labeling refutation whose undecided clause is the example and
     whose lemmas are its atoms as unit facts; the replay instantiates both
     alike. *)
  let adm_bottom_refutation vs ucores =
    let kind_map = PCSP.Problem.kind_map_of APCSP.problem in
    let refuted (cl : ExClause.t) =
      Set.for_all cl.positive ~f:(function
        | ExAtom.FCon (_, phi) -> Formula.is_false (Evaluator.simplify phi)
        | _ -> false)
      && (not (Set.is_empty cl.negative))
      && Set.for_all cl.negative ~f:(AdmBottom.is_fact kind_map)
    in
    if not config.refute_at_adm_bottom then None
    else
      Set.find ucores ~f:refuted
      |> Option.map ~f:(fun cl ->
             let lemmas =
               List.map
                 (Set.to_list cl.ExClause.negative)
                 ~f:ExClause.mk_unit_pos
             in
             Common.PhaseTime.event "synthesis/adm-bottom-refuted";
             Debug.print
             @@ lazy
                  (sprintf
                     "*** refuted at the least element of admissible \
                      unknowns: %s"
                     (ExClause.str_of cl));
             VersionSpace.set_unsat_witness vs
             @@ UnsatWitness.make
                  (PCSP.Problem.senv_of APCSP.problem)
                  (UnsatWitness.Labeling
                     {
                       positives = [];
                       negatives = [];
                       undecided =
                         VersionSpace.witness_examples vs
                           (Set.Poly.singleton cl);
                       lemmas;
                     });
             cl)

  let out_space_of () =
    Map.Poly.keys
    @@ Map.Poly.filter template_modules ~f:(fun (module FT) ->
        Fn.non FT.in_space ())

  let is_non_redundant_partial_sol vs key cand =
    Debug.print
    @@ lazy
         (sprintf "*** check if the cand partial sol of [%s] is non-redundant"
         @@ Ident.name_of_tvar key);
    let z3_expr_of smt_instance =
      Z3Smt.Z3interface.of_formula_with_z3fenv smt_instance.ctx [] []
        smt_instance.z3fenv smt_instance.z3dtenv
    in
    let sol =
      PCSP.Problem.sol_of_candidate APCSP.problem @@ CandSol.make cand
    in
    let smt_instance =
      Map.Poly.find_exn partial_sol_checking_smt_instance key
    in
    Set.exists
      (Map.Poly.find_exn
         (PCSP.Problem.partial_sol_targets_of APCSP.problem)
         key)
      ~f:(fun rand_info ->
        let term = Map.Poly.find_exn sol rand_info.PCSP.Params.name in
        let params =
          List.mapi ~f:(fun i (_, s) -> (Ident.Tvar (sprintf "x%d" i), s))
          @@ fst @@ Logic.ExtTerm.let_lam term
        in
        let uni_senv = Map.Poly.of_alist_exn params in
        let args = List.map params ~f:(fst >> Logic.ExtTerm.mk_var) in
        declare_reached_in smt_instance
          (Logic.ExtTerm.to_old_formula Map.Poly.empty uni_senv term args
          :: Option.value_map (VersionSpace.lower_bound_of vs key) ~default:[]
               ~f:(fun old_term ->
                 [
                   Logic.ExtTerm.to_old_formula Map.Poly.empty uni_senv
                     old_term args;
                 ]));
        (match VersionSpace.lower_bound_of vs key with
        | None -> ()
        | Some old_term ->
            Z3Smt.Z3interface.z3_solver_add smt_instance.solver
            @@ List.return
            @@ z3_expr_of ~id smt_instance
            @@ Formula.mk_neg
            @@ Logic.ExtTerm.to_old_formula Map.Poly.empty uni_senv old_term
                 args);
        Z3.Solver.push smt_instance.solver;
        Z3Smt.Z3interface.z3_solver_add smt_instance.solver
        @@ List.return
        @@ z3_expr_of ~id smt_instance
        @@ Logic.ExtTerm.to_old_formula Map.Poly.empty uni_senv term args;
        let ret =
          (* check whether [term] is subsumed by [old_term] *)
          match Z3Smt.Z3interface.z3_check smt_instance.solver [] with
          | Z3.Solver.SATISFIABLE -> true
          | _ -> false
        in
        Z3.Solver.pop smt_instance.solver 1;
        ret)

  let partial_candidates_of diff_sample vs =
    let open PCSP.Params in
    let target_pvars =
      Map.key_set @@ PCSP.Problem.partial_sol_targets_of APCSP.problem
    in
    if Set.is_empty target_pvars then []
    else (
      Debug.print @@ lazy "generating partial candidates";
      let diff_sample =
        (* filter out query clauses *)
        Set.Poly.map diff_sample ~f:(fun ex ->
            ( ex,
              Set.Poly.filter_map ~f:(function
                | ClauseGraph.Clause c -> Some c
                | _ -> None)
              @@ ClauseGraph.pred_clause_vertexs_of
                   vs.VersionSpace.examples.graph
              @@ ClauseGraph.Example ex ))
      in
      let rand_examples (* positive examples used instead of query claues *) =
        let get_random_parameter bound pvar sargs vs =
          let table =
            Option.value_exn
            @@ TruthTable.find_table vs.VersionSpace.truth_table pvar
          in
          List.mapi sargs ~f:(fun i s ->
              if Array.length table.aarr <= 0 then
                Logic.ExtTerm.random_term_of bound s
              else
                let ri = Random.int @@ Array.length table.aarr in
                match ExAtom.to_old_atom table.aarr.(ri) with
                | Some (_, Atom.App (_, ts, _))
                  when Set.is_empty @@ Term.tvs_of @@ List.nth_exn ts i ->
                    Logic.ExtTerm.of_old_term @@ List.nth_exn ts i
                | _ -> Logic.ExtTerm.random_term_of bound s)
        in
        Map.Poly.map
          (PCSP.Problem.partial_sol_targets_of APCSP.problem)
          ~f:
            (Set.concat_map ~f:(fun rand_info ->
                 let exi_senv = PCSP.Problem.senv_of APCSP.problem in
                 match Map.Poly.find exi_senv rand_info.name with
                 | None -> Set.Poly.empty
                 | Some sort ->
                     let sargs = Logic.Sort.args_of sort in
                     Set.Poly.of_list
                     @@ List.init rand_info.random_ex_size ~f:(fun _ ->
                         ExClause.mk_unit_pos
                         @@ ExAtom.of_old_atom exi_senv (Formula.mk_true ())
                         @@ Logic.ExtTerm.to_old_atm exi_senv Map.Poly.empty
                         @@ Logic.ExtTerm.mk_var_app rand_info.name
                         @@ get_random_parameter rand_info.random_ex_bound
                              (Ident.tvar_to_pvar rand_info.name)
                              sargs vs)))
      in
      let res =
        Map.Poly.data
        @@ Map.Poly.filter_mapi rand_examples ~f:(fun ~key ~data ->
            Debug.print
            @@ lazy
                 (sprintf "*** rand examples of [%s]\n%s"
                    (Ident.name_of_tvar key) (ExClauseSet.str_of data));
            let diff_ex =
              let f =
                Clause.must_be_satisfied ~print:Debug.print target_pvars
                @@ Map.Poly.find_exn
                     (PCSP.Problem.dep_graph_of APCSP.problem)
                     key
              in
              Set.Poly.filter_map diff_sample ~f:(fun (ex, cl) ->
                  if Set.for_all cl ~f then Some ex else None)
            in
            Debug.print
            @@ lazy (sprintf "used examples of [%s]" @@ Ident.name_of_tvar key);
            Debug.print @@ lazy (ExClauseSet.str_of diff_ex);
            let instance = Map.Poly.find_exn partial_sol_smt_instance key in
            let add_param_cnstrs = take_param_cnstrs instance in
            match
              csolve ~ucore:false instance
              @@ cgen ~incremental:true ~add_param_cnstrs ~temporary_sample:data
                   diff_ex vs !ref_templates
            with
            | Candidate (cand, certs) ->
                VersionSpace.set_kind_certs vs certs;
                if is_non_redundant_partial_sol vs key cand then (
                  Debug.print
                  @@ lazy
                       (sprintf
                          "*** generated a new candidate partial solution for \
                           [%s]"
                       @@ Ident.name_of_tvar key);
                  Some (cand, key))
                else None
            | UnsatCore _ -> None)
      in
      Debug.print @@ lazy "*** all candidate partial solutions generated";
      res)

  let print_truth_table = false

  (* a ranking-function template (WF, DWF, NWF, Parity — not their [*Flex]
     variants) does not take qualifiers from candidate solutions.  This used to
     compare [FT.kind_of ()] against [Kind.str_of] strings: the flexible
     variants were excluded only because their
     string started with "flexible ", and rewording either side changed
     behaviour silently. *)
  let check_kind (module FT : Template.Function.Type) =
    (not FT.flexible)
    &&
    match FT.kind with
    | Kind.WF | Kind.DWF | Kind.NWF _ | Kind.Parity _ -> true
    | _ -> false

  (* The second level of the failure policy, for one qualifier shape: solve
     the unsat core against a template of that shape and read its solution back
     as qualifiers.  What comes back from the solver is a solution of the
     *qualifier* template, so it is a qualifier and not a candidate solution of
     the problem, whatever the constructor it arrives in is called.

     The shapes are one list of strategies run by this one function, so a
     change that must reach every place that calls [cgen] reaches every
     shape; written out once per shape, nested inside each other's
     [UnsatCore] arm, the copies drift apart. *)
  (* With [learning.separate_examples]: the ground examples of the unsat
     core [ucores] -- as positives, the head of every clause with exactly one
     positive atom (a fact, or a head the core's other clauses make the
     candidate derive), as negatives, every unit negative clause -- paired
     positive against negative per predicate, and for each pair no qualifier
     of the predicate tells apart, the atoms that do
     ([SeparatingQuals.atoms]) added to the predicate's qualifiers.  An atom
     whose argument count is not the predicate's parameter count (a celled
     atom, which carries cell columns) is left out.  Returns
     whether an added qualifier is read by the current template shape.  An
     unread qualifier is retained for later shape growth but is not progress.
     At most [per_predicate] atoms a predicate a round, since every one becomes
     a hole in every disjunct.  Counted as [synthesis/separated] (rounds) and
     [synthesis/separated-atoms]. *)
  let separate_examples ucores =
    let per_predicate = 8 in
    let units sign =
      Set.to_list ucores
      |> List.filter_map ~f:(fun (cl : ExClause.t) ->
             let atoms =
               match sign with
               | `Pos when Set.length cl.positive = 1 -> Some cl.positive
               | `Neg when ExClause.is_unit_negative cl -> Some cl.negative
               | _ -> None
             in
             match Option.bind atoms ~f:Set.choose with
             | Some (ExAtom.PApp ((pvar, _), args))
               when ExClause.is_ground_args args ->
                 Some (Ident.pvar_to_tvar pvar, args)
             | _ -> None)
    in
    let pos = units `Pos and neg = units `Neg in
    let changed = ref false in
    let retained_unread = ref false in
    Map.Poly.iteri template_modules ~f:(fun ~key ~data:(module FT) ->
        let of_key = List.filter_map ~f:(fun (k, args) ->
            if Ident.tvar_equal k key then Some args else None)
        in
        let pos = of_key pos and neg = of_key neg in
        if
          (not (check_kind (module FT)))
          && (not (List.is_empty pos))
          && not (List.is_empty neg)
        then (
          force_pending_quals key;
          let ref_quals, _, _ = Map.Poly.find_exn quals_terms_map key in
          let params = FT.params_of () in
          let found =
            List.concat_map (List.cartesian_product pos neg) ~f:(fun (u, v) ->
                Option.value ~default:[]
                  (SeparatingQuals.atoms ~params ~quals:!ref_quals u v))
          in
          let added =
            List.fold found ~init:[] ~f:(fun acc phi ->
                if
                  List.length acc >= per_predicate
                  || Set.mem !ref_quals phi
                  || Set.mem (Set.Poly.of_list acc) phi
                then acc
                else phi :: acc)
          in
          if not (List.is_empty added) then (
            (match
               learned_qualifier_effect (module FT) ~has_new:true
             with
            | Progress -> changed := true
            | Retained_unread -> retained_unread := true
            | No_new -> assert false);
            ref_quals := Set.union !ref_quals (Set.Poly.of_list added);
            List.iter added ~f:(fun _ ->
                Common.PhaseTime.event "synthesis/separated-atoms");
            Debug.print
            @@ lazy
                 (sprintf "separating qualifiers for %s:\n%s\n"
                    (Ident.name_of_tvar key)
                    (String.concat_map_list ~sep:"\n" ~f:Formula.str_of
                       (List.rev added))))));
    if (not !changed) && !retained_unread then
      Common.PhaseTime.event "synthesis/learned-unread-only";
    if !changed then Common.PhaseTime.event "synthesis/separated";
    !changed

  (* [qual_novelty_key] of each qualifier met, remembered: the held
     qualifiers of a predicate are keyed again at every learning round *)
  let qual_novelty_keys = Common.Ext.Hashtbl.PolyDeep.create ()

  let qual_novelty_key_memo q =
    Hashtbl.find_or_add qual_novelty_keys q ~default:(fun () ->
        qual_novelty_key q)

  (* [novel_modulo_equiv ~known quals]: the qualifiers of [quals] that are
     new up to equivalence ([qual_novelty_key]) with respect to [known] and
     to each other, one per key, taken in [quals]'s order.  Postcondition: a
     subset of [quals] holding no constant or closed qualifier and none whose
     key is that of a qualifier of [known]; every qualifier of [quals] left
     out is equivalent to one of [known], to one kept, or to a constant.  The
     phase report counts each kind as synthesis/qual-novelty/{new,known,
     constant}, and counts as synthesis/qual-novelty/differs each qualifier
     left out that is not a member of [known] itself: the result differs
     from [Set.diff quals known] exactly when that count is not zero. *)
  let novel_modulo_equiv ~known quals =
    let seen = Common.Ext.Hashtbl.PolyDeep.create () in
    Set.iter known ~f:(fun q ->
        Option.iter (qual_novelty_key_memo q) ~f:(fun k ->
            Hashtbl.set seen ~key:k ~data:()));
    let dropped q =
      if not (Set.mem known q) then
        Common.PhaseTime.event "synthesis/qual-novelty/differs"
    in
    Set.fold quals ~init:Set.Poly.empty ~f:(fun acc q ->
        match qual_novelty_key_memo q with
        | None ->
            Common.PhaseTime.event "synthesis/qual-novelty/constant";
            dropped q;
            acc
        | Some k when Hashtbl.mem seen k ->
            Common.PhaseTime.event "synthesis/qual-novelty/known";
            dropped q;
            acc
        | Some k ->
            Hashtbl.set seen ~key:k ~data:();
            Common.PhaseTime.event "synthesis/qual-novelty/new";
            Set.add acc q)

  let learn_quals_from_ucore ~strategy ucores0 vs pvar_labels_map0 =
    let label = strategy.name in
    Debug.print @@ lazy (sprintf "\n*** finding a candidate using [%s]" label);
    match
      Common.PhaseTime.with_phase ("learn/" ^ label) @@ fun () ->
      let inst = fresh_ucore_instance ~ucore:strategy.ask_for_core () in
      let res =
        csolve ~ucore:strategy.ask_for_core inst
        @@ cgen ~incremental:false ~add_param_cnstrs:(take_param_cnstrs inst)
             ucores0 vs strategy.templates
      in
      match (res, strategy.summed_templates) with
      | UnsatCore (core_examples, _), Some summed
        when !last_query_unsat && not (Set.is_empty core_examples) -> (
          (* The chain form decides faster; the summed form is asked again
             for the core, on the core's examples only, so that what the core
             blames is what the summed question blames.  That question is
             unsat: its assumptions (the core's examples and every bound,
             each chain atom's coefficient bound among them) include the
             core extended by [Function.with_atom_bounds], which is a core of
             the summed question too.  Its own core is then a core of the
             summed question over all of [ucores0], since an example left
             out is an assumption not made.  When it does not decide (the
             solver's budget), the extended chain core stands. *)
          let inst = fresh_ucore_instance ~ucore:true () in
          match
            csolve ~ucore:true inst
            @@ cgen ~incremental:false
                 ~add_param_cnstrs:(take_param_cnstrs inst) core_examples vs
                 summed
          with
          | UnsatCore _ as summed_res when !last_query_unsat ->
              Common.PhaseTime.event "synthesis/ucore-summed-reask/unsat";
              summed_res
          | Candidate _ ->
              (* excluded by the argument above *)
              Common.PhaseTime.event "synthesis/ucore-summed-reask/sat";
              res
          | _ ->
              Common.PhaseTime.event "synthesis/ucore-summed-reask/undecided";
              res)
      | _ -> res
    with
    | Candidate (learned, certs) ->
        VersionSpace.set_kind_certs vs certs;
        Debug.print
        @@ lazy (sprintf "*** qualifiers learned from unsat core [%s]" label);
        let changed = ref false in
        let retained_unread = ref false in
        Map.Poly.iteri template_modules ~f:(fun ~key ~data:(module FT) ->
            if check_kind (module FT) then () (*ToDo*)
            else
              let ref_quals, _ref_terms, _ref_consts =
                Map.Poly.find_exn quals_terms_map key
              in
              match Map.Poly.find learned key with
              | None -> ()
              | Some (_s, t) ->
                  let new_quals =
                    try
                      let phi =
                        let params = FT.params_of () in
                        let uni_senv =
                          Logic.of_old_sort_env_map
                          @@ Map.Poly.of_alist_exn params
                        in
                        Normalizer.normalize @@ Evaluator.simplify
                        @@ Logic.ExtTerm.to_old_formula Map.Poly.empty uni_senv
                             t
                           (*ToDo: t may have non-boolean type*)
                        @@ List.map params ~f:(fst >> Logic.ExtTerm.mk_var)
                      in
                      let quals =
                        if strategy.learn_whole_formula then
                          (* the template's solution as one qualifier, rather
                             than its atoms *)
                          let phi =
                            if not config.learning.canonical_bool_quals then
                              phi
                            else
                              match BoolCanon.canonical_formula phi with
                              | Error reason ->
                                  Common.PhaseTime.event
                                    ("synthesis/canon-bool-declined/" ^ reason);
                                  phi
                              | Ok psi ->
                                  Common.PhaseTime.event
                                    "synthesis/canon-bool-applied";
                                  (* node counts, not seconds: what the
                                     replacement took from and gave to the
                                     vocabulary *)
                                  Common.PhaseTime.add
                                    "synthesis/canon-bool-nodes/before"
                                    (Float.of_int (Formula.ast_size phi));
                                  Common.PhaseTime.add
                                    "synthesis/canon-bool-nodes/after"
                                    (Float.of_int (Formula.ast_size psi));
                                  Debug.print
                                  @@ lazy
                                       (sprintf "[canon-bool] %s %d -> %d"
                                          (Ident.name_of_tvar key)
                                          (Formula.ast_size phi)
                                          (Formula.ast_size psi));
                                  psi
                          in
                          Set.Poly.singleton phi
                        else
                          let pos, neg = Formula.atoms_of phi in
                          let pos = Set.Poly.map ~f:Formula.mk_atom pos in
                          let neg = Set.Poly.map ~f:Formula.mk_atom neg in
                          Set.union pos neg
                      in
                      let quals =
                        if not config.learning.ucore_params_only then quals
                        else params_only_quals ~params:(FT.params_of ()) quals
                      in
                      Set.Poly.map ~f:snd @@ QualifierGenerator.elim_neg
                      @@ Set.Poly.map quals ~f:(fun q -> (FT.params_of (), q))
                    with exn_ when not (Common.Timer.is_async exn_) ->
                      Set.Poly.empty
                  in
                  Debug.print
                  @@ lazy
                       (sprintf "adding qualifiers for %s @ %s:\n%s\n"
                          (Ident.name_of_tvar key) label
                          (String.concat_map_set ~sep:"\n" ~f:Formula.str_of
                             new_quals));
                  (* what counts as new is decided against the whole set,
                     the deferred build included *)
                  if not (Set.is_empty new_quals) then force_pending_quals key;
                  let new_quals =
                    if not config.learning.qual_novelty_modulo_equiv then
                      Set.diff new_quals !ref_quals
                    else novel_modulo_equiv ~known:!ref_quals new_quals
                  in
                  if Set.is_empty new_quals then
                    Debug.print @@ lazy (sprintf "no new qualifier learned\n")
                  else (
                    (match
                       learned_qualifier_effect (module FT) ~has_new:true
                     with
                    | Progress -> changed := true
                    | Retained_unread -> retained_unread := true
                    | No_new -> assert false);
                    ref_quals := Set.union !ref_quals new_quals));
        if (not !changed) && !retained_unread then
          Common.PhaseTime.event "synthesis/learned-unread-only";
        if !changed then `Learned (true, Map.Poly.empty)
        else (* ToDo: reachable? *)
          `Learned (false, pvar_labels_map0 (*dummy*))
    | UnsatCore (_ucores, pvar_labels_map) -> `Unsat_core pvar_labels_map

  (* A synthesis round escalates through three levels, and [inner] below is
     that escalation.  Each level is reached only when the one before it
     failed, and each does something the one before it cannot.

     1. Search for a candidate solution over the vocabulary already in hand,
        composing existing qualifiers.  This is the [csolve] on
        [!ref_templates] below; it asks for no new qualifier and can propose
        nothing its qualifiers cannot say.

     2. On failure, learn new qualifiers, by solving the unsat core against a
        template whose target is a *qualifier*.  There are five shapes to try,
        in order, and the first that learns something ends the level:
        [qualifier_learning_strategies] and [learn_quals_from_ucore].  A
        success here enlarges the vocabulary and the round restarts at level 1.

     3. Only if all five fail, grow the structural parameters -- the number of
        disjuncts, of conjuncts, of ranking pieces -- through
        [TemplateUpdateStrategy.update], from the labels the last shape's
        unsat core blamed.  This changes what a candidate can be *shaped* like
        rather than what it can *say*, which is why it is last: no amount of
        shape supplies an atom the vocabulary cannot state.

     The two moves of levels 2 and 3 are monotone but not comparable, so the
     order between them is a search policy rather than a detail.  A round that
     fails at level 3 and is not allowed to yield comes back to level 1 with a
     wider shape, which is the loop this phase has no other exit from. *)
  (* Counts of the well-founded LP route ([wf_lp_candidate]), printed to
     stderr at exit when COAR_WF_LP_COUNT is set: rounds tried, candidates
     built, joint queries answered with a candidate.  They are what proves a
     run read the field. *)
  let wf_lp_counts = [| 0; 0; 0 |]

  let wf_lp_trace =
    match Sys.getenv "COAR_WF_LP_COUNT" with
    | None | Some "" -> false
    | Some _ -> true

  let () =
    match Sys.getenv "COAR_WF_LP_COUNT" with
    | None | Some "" -> ()
    | Some _ ->
        Stdlib.at_exit (fun () ->
            Stdlib.prerr_endline
            @@ sprintf "wf-lp: rounds %d, candidates %d, proposed %d"
                 wf_lp_counts.(0) wf_lp_counts.(1) wf_lp_counts.(2))

  (* [wf_lp_round vs]: under [wf_lp_candidate], a candidate map in which each
     well-founded unknown the linear-programming construction applies to has
     its closed LP candidate and every other unknown its template's answer to
     the query over all examples with those candidates fixed; [None] when the
     field is off, when the construction applies to no unknown, when that
     query has no model, or when building it raises (asynchronous exceptions
     excepted).
     Post: the query is asked on a solver instance made for it, with the
     template parameters' bounds, and constraint generation runs
     non-incrementally, so neither the incremental instance nor the
     incremental constraint maps are touched: a [None] leaves the round
     exactly as it would be without the field.  A [Some] candidate is
     consistent with every example as the template path states examples. *)
  (* per well-founded unknown: the coefficient vectors of the route's
     candidates so far and how many rounds proposed coefficients already
     proposed (with another constant, or alternating between two vectors);
     an unknown whose count reached the route's [max_slides] is left to
     its template *)
  let wf_lp_last : (Ident.tvar, Z.t list list list * int) Hashtbl.t =
    Hashtbl.Poly.create ()

  let wf_lp_stopped : Ident.tvar Hash_set.t = Hash_set.Poly.create ()

  (* [const_ladder] of [wf_lp_candidate]: the largest absolute integer
     literal of the problem being solved, at least 1 *)
  let wf_lp_literal =
    lazy
      (Set.fold (PCSP.Problem.formulas_of APCSP.problem) ~init:Z.one
         ~f:(fun acc (_, phi) ->
           Set.fold (Logic.IntTerm.int_consts_of phi) ~init:acc
             ~f:(fun acc z -> Z.max acc (Z.abs z))))

  let wf_lp_round vs =
    match config.wf_lp_candidate with
    | Off -> None
    | Lp lp -> (
      wf_lp_counts.(0) <- wf_lp_counts.(0) + 1;
      let kind_map = PCSP.Problem.kind_map_of APCSP.problem in
      let temp_param_senv, templates, temp_param_cnstrs, qualifiers_map =
        !ref_templates
      in
      let examples = VersionSpace.synthesis_examples_of vs in
      let fixed =
        Map.Poly.filter_mapi templates ~f:(fun ~key:tvar ~data:(sort, (upd, _)) ->
            match Map.Poly.find kind_map tvar with
            | Some k when Kind.is_wf k && not (Hash_set.mem wf_lp_stopped tvar)
              -> (
                let sorts =
                  List.map (Logic.Sort.args_of sort) ~f:Logic.ExtTerm.to_old_sort
                in
                match
                  WfLp.candidate WfRegionState.state ~id
                    ~timeout_ms:lp.timeout_ms
                    ~rational:lp.rational
                    ?const_ladder:
                      (if lp.const_ladder then
                         Some
                           (RankingCheck.const_ladder ~first:Z.one
                              ~literal:(Lazy.force wf_lp_literal) ())
                       else None)
                    ~mixed:lp.offers
                    ~depth:lp.depth
                    ~unit_first:lp.unit_first
                    ~direct_points:true ~sorts (Ident.tvar_to_pvar tvar)
                    examples
                with
                | WfLp.Candidate (_, _, fs)
                  when let coeffs = List.map fs ~f:fst in
                       let seen, slides =
                         Option.value (Hashtbl.find wf_lp_last tvar)
                           ~default:([], 0)
                       in
                       let slides =
                         if List.mem seen coeffs ~equal:Stdlib.( = ) then
                           slides + 1
                         else slides
                       in
                       Hashtbl.set wf_lp_last ~key:tvar
                         ~data:(coeffs :: seen, slides);
                       slides >= lp.max_slides ->
                    Hash_set.add wf_lp_stopped tvar;
                    if wf_lp_trace then
                      Stdlib.prerr_endline
                      @@ sprintf "wf-lp: %s left to its template (coefficients repeated)"
                           (Ident.name_of_tvar tvar);
                    None
                | WfLp.Candidate (lam, descr, _) ->
                    if wf_lp_trace then
                      Stdlib.prerr_endline
                      @@ sprintf "wf-lp: %s := %s over %d example(s)"
                           (Ident.name_of_tvar tvar) descr
                           (Set.length examples);
                    Debug.print
                    @@ lazy
                         (sprintf "*** WF LP candidate for %s: %s"
                            (Ident.name_of_tvar tvar) descr);
                    Some (sort, (upd, lam))
                | WfLp.Not_applicable reason ->
                    if wf_lp_trace then
                      Stdlib.prerr_endline
                      @@ sprintf "wf-lp: not applicable to %s: %s"
                           (Ident.name_of_tvar tvar) reason;
                    Debug.print
                    @@ lazy
                         (sprintf "*** WF LP route does not apply to %s: %s"
                            (Ident.name_of_tvar tvar) reason);
                    None
                | WfLp.No_ranking ->
                    Debug.print
                    @@ lazy
                         (sprintf "*** no WF LP candidate for %s"
                            (Ident.name_of_tvar tvar));
                    None)
            | _ -> None)
      in
      if Map.Poly.is_empty fixed then None
      else (
        wf_lp_counts.(1) <- wf_lp_counts.(1) + 1;
        try
          let templates' =
            Map.Poly.mapi templates ~f:(fun ~key ~data ->
                Option.value (Map.Poly.find fixed key) ~default:data)
          in
          let temp_param_cnstrs' =
            Map.Poly.filter_keys temp_param_cnstrs ~f:(fun key ->
                not (Map.Poly.mem fixed key))
          in
          let qualifiers_map' =
            Map.Poly.mapi qualifiers_map ~f:(fun ~key ~data ->
                if Map.Poly.mem fixed key then [] else data)
          in
          let inst = fresh_ucore_instance ~ucore:false () in
          let arg =
            cgen ~incremental:false ~add_param_cnstrs:(take_param_cnstrs inst)
              examples vs
              (temp_param_senv, templates', temp_param_cnstrs', qualifiers_map')
          in
          match csolve ~ucore:false inst arg with
          | Candidate (cand, certs) ->
              wf_lp_counts.(2) <- wf_lp_counts.(2) + 1;
              Debug.print
              @@ lazy "*** the WF LP candidates and the other templates fit";
              Some
                ( cand,
                  List.filter certs ~f:(fun (tvar, _) ->
                      not (Map.Poly.mem fixed tvar)) )
          | UnsatCore _ ->
              if wf_lp_trace then
                Stdlib.prerr_endline "wf-lp: the joint query has no model";
              Debug.print
              @@ lazy
                   "*** the other templates do not fit with the WF LP \
                    candidates; the ordinary round follows";
              None
        with exn when not (Common.Timer.is_async exn) ->
          Debug.print
          @@ lazy (sprintf "*** the WF LP round raised: %s" (Exn.to_string exn));
          None))

  (* [per_unknown_after]: where the rotation resumes, as an index into the
     sorted list of open unknowns *)
  let per_unknown_next = ref 0 (* global-ok: one functor application per solve *)

  (* [per_unknown_fix_one]: the template-update count at which the fixed
     unknown was last chosen; a new epoch moves the rotation on *)
  let per_unknown_epoch = ref (-1) (* global-ok: one functor application per solve *)

  (* The per-unknown step of [per_unknown_after] (see the field).  Assumes
     [!ref_templates] are the current templates and [!prev_cand] the last
     candidate proposed in this epoch (empty after a rebuild).  Returns the
     candidate and its kind certificates of the first unknown, in rotation,
     whose question with every other unknown fixed at its part of
     [!prev_cand] (with [per_unknown_fix_one]: with this unknown fixed and
     every other open) has a model, or [None] (the step does not apply, or no
     such question has a model).  It changes no state the joint question
     reads except [per_unknown_next]: each question goes to a fresh solver
     instance over every example, so the joint instance's incremental state
     ([prev_sample]) is untouched. *)
  let per_unknown_round vs =
    match config.per_unknown_after with
    | None -> None
    | Some n when !iters_after_updated < n || Map.Poly.is_empty !prev_cand ->
        None
    | Some _ -> (
        let temp_param_senv, templates, temp_param_cnstrs, qualifiers_map =
          !ref_templates
        in
        let params = Map.key_set temp_param_senv in
        (* an unknown is open when its template reads a parameter; a pinned
           unknown, or one whose template is closed, is never re-synthesised *)
        let open_unknowns =
          List.filter (Map.Poly.keys templates) ~f:(fun tvar ->
              match Map.Poly.find templates tvar with
              | Some (_, (_, term)) ->
                  not
                    (Set.is_empty
                       (Set.inter params (Logic.ExtTerm.fvs_of term)))
              | None -> false)
          |> List.sort ~compare:Ident.tvar_compare
        in
        let m = List.length open_unknowns in
        if config.per_unknown_fix_one && !per_unknown_epoch <> !template_updates
        then (
          if !per_unknown_epoch >= 0 then incr per_unknown_next;
          per_unknown_epoch := !template_updates);
        (* the other unknowns' parts of the last candidate, as closed
           templates; [None] when one of them has no part of the template's
           sort (a candidate of another shape, e.g. with cell columns) *)
        let fixed_except target =
          Map.Poly.fold templates ~init:(Some Map.Poly.empty)
            ~f:(fun ~key:tvar ~data:(sort, (upd, _)) acc ->
              Option.bind acc ~f:(fun acc ->
                  if
                    Bool.equal (Ident.tvar_equal tvar target)
                      (not config.per_unknown_fix_one)
                  then Some acc
                  else
                    match Map.Poly.find !prev_cand tvar with
                    | Some (sort', term) when Stdlib.(sort = sort') ->
                        Some (Map.Poly.set acc ~key:tvar ~data:(sort, (upd, term)))
                    | _ -> None))
        in
        let examples = VersionSpace.synthesis_examples_of vs in
        let ask target =
          match fixed_except target with
          | None -> None
          | Some fixed -> (
              try
                let templates' =
                  Map.Poly.mapi templates ~f:(fun ~key ~data ->
                      Option.value (Map.Poly.find fixed key) ~default:data)
                in
                let temp_param_cnstrs' =
                  Map.Poly.filter_keys temp_param_cnstrs ~f:(fun key ->
                      not (Map.Poly.mem fixed key))
                in
                let qualifiers_map' =
                  Map.Poly.mapi qualifiers_map ~f:(fun ~key ~data ->
                      if Map.Poly.mem fixed key then [] else data)
                in
                let inst = fresh_ucore_instance ~ucore:false () in
                let arg =
                  cgen ~incremental:false
                    ~add_param_cnstrs:(take_param_cnstrs inst) examples vs
                    ( temp_param_senv,
                      templates',
                      temp_param_cnstrs',
                      qualifiers_map' )
                in
                match csolve ~ucore:false inst arg with
                | Candidate (cand, certs) ->
                    Some
                      ( cand,
                        List.filter certs ~f:(fun (tvar, _) ->
                            not (Map.Poly.mem fixed tvar)) )
                | UnsatCore _ -> None
              with exn when not (Common.Timer.is_async exn) ->
                Debug.print
                @@ lazy
                     (sprintf "*** the per-unknown question raised: %s"
                        (Exn.to_string exn));
                None)
        in
        let rec go k =
          if k >= m || PCSatCommon.SolveDeadline.expired_strict () then (
            Common.PhaseTime.event "synthesis/per-unknown-none";
            None)
          else
            let i = (!per_unknown_next + k) mod m in
            let target = List.nth_exn open_unknowns i in
            match
              Common.PhaseTime.with_phase "per-unknown" (fun () -> ask target)
            with
            | Some r ->
                per_unknown_next :=
                  if config.per_unknown_fix_one then i else (i + 1) mod m;
                Common.PhaseTime.event "synthesis/per-unknown-candidate";
                Debug.print
                @@ lazy
                     (sprintf
                        "*** a candidate with %s %s"
                        (Ident.name_of_tvar target)
                        (if config.per_unknown_fix_one then
                           "fixed, the other unknowns re-synthesised"
                         else "re-synthesised alone, the other unknowns fixed"));
                Some r
            | None -> go (k + 1)
        in
        if m <= 1 then None else go 0)

  let rec synthesize num_iters state =
    PCSatCommon.TruthTable.with_valid_budget
      (match config.truth_table_valid_timeout_ms with
      | Some ms when ms > 0 -> Some ms
      | _ -> None)
    @@ fun () ->
    PCSatCommon.TruthTable.with_valid_rlimit
      (match config.truth_table_valid_rlimit with
      | Some r when r > 0 -> Some r
      | _ -> None)
    @@ fun () ->
    PCSatCommon.TruthTable.with_finite_sorts
      (match config.truth_table_finite_sorts with
      | Some n when n > 0 -> Some n
      | _ -> None)
    @@ fun () ->
    PCSatCommon.TruthTable.with_finite_sorts_svar_free_definitions
      config.truth_table_finite_sorts_svar_free_definitions
    @@ fun () -> synthesize_body num_iters state

  and synthesize_body num_iters state =
    (* the spin this counts happens inside one call, so the count is per call *)
    consecutive_failures := 0;
    current_round := num_iters;
    rebuild_after_timeout_only := false;
    let vs = State.version_space_of state in
    (* [rotate_undecided_tries]: the unknowns the last round's undecided
       clauses apply, when that round learnt nothing; the candidate proposed
       then is recorded as rejected for want of an answer *)
    let rotation_plan =
      PCSatCommon.UndecidedRotation.plan
        ~enabled:(config.rotate_undecided_tries > 0) ~history_limit:64
        ~undecided:!(vs.VersionSpace.undecided_unknowns)
        ~previous:
          (if Map.Poly.is_empty !last_proposed_cand then None
           else Some !last_proposed_cand)
        ~rejected:!undecided_rejected
    in
    undecided_rejected := rotation_plan.rejected;
    let rotate_for = rotation_plan.rotate_for in
    (* a candidate defining [rotate_for] as a rejected one did is replaced, if
       the synthesis question still has a model once that assignment is
       excluded, by the first such model's candidate that does not; otherwise
       it is kept *)
    let rotate arg (cand, certs) =
      let rejected c =
        List.exists !undecided_rejected
          ~f:(PCSatCommon.UndecidedRotation.agrees_on rotate_for c)
      in
      if Set.is_empty rotate_for || not (rejected cand) then (cand, certs)
      else
        let ( temporary_constrs,
              key_constr_map,
              key_tvar_update_list_map,
              key_clause_map,
              templates,
              tvar_update_map,
              temp_param_senv,
              qualifiers_map ) =
          arg
        in
        let params, keys =
          PCSatCommon.UndecidedRotation.params_of
            ~temp_params:(Map.key_set temp_param_senv)
            ~template_fvs:(fun p ->
              match Map.Poly.find templates p with
              | Some (_, t) -> Logic.ExtTerm.fvs_of t
              | None -> Set.Poly.empty)
            ~qualifier_keys:(fun p ->
              match Map.Poly.find qualifiers_map p with
              | Some holes ->
                  Set.Poly.of_list
                  @@ List.concat_map holes ~f:(fun (_, kqs) ->
                      List.map kqs ~f:fst)
              | None -> Set.Poly.empty)
            rotate_for
        in
        let saved_timeout = default_smt_instance.smt_timeout in
        let saved_timed_out = !last_query_timed_out in
        let rec go n blocks =
          if n <= 0 then (
            Common.PhaseTime.event "synthesis/rotate-exhausted";
            (cand, certs))
          else
            match
              PCSatCommon.UndecidedRotation.block ~params ~keys !last_sat_model
            with
            | None ->
                Common.PhaseTime.event "synthesis/rotate-nothing-to-exclude";
                (cand, certs)
            | Some b -> (
                let blocks = Set.add blocks b in
                match
                  Common.PhaseTime.with_phase "rotate" (fun () ->
                      csolve ~ucore:true ~again:true default_smt_instance
                        ( Set.union temporary_constrs blocks,
                          key_constr_map,
                          key_tvar_update_list_map,
                          key_clause_map,
                          templates,
                          tvar_update_map,
                          temp_param_senv,
                          qualifiers_map ))
                with
                | Candidate (c', certs') ->
                    if rejected c' then go (n - 1) blocks
                    else (
                      Common.PhaseTime.event "synthesis/rotated";
                      Debug.print
                      @@ lazy
                           (sprintf
                              "*** a candidate differing on %s from those \
                               rejected for undecided clauses"
                              (String.concat_map_set ~sep:"," rotate_for
                                 ~f:Ident.name_of_tvar));
                      (c', certs'))
                | UnsatCore _ ->
                    Common.PhaseTime.event "synthesis/rotate-no-model";
                    (cand, certs))
        in
        Common.Timer.protect
          ~finally:(fun () ->
            default_smt_instance.smt_timeout <- saved_timeout;
            last_query_timed_out := saved_timed_out)
          (fun () -> go config.rotate_undecided_tries Set.Poly.empty)
    in
    let rec inner () =
      (* a strict deadline of an enclosing run has passed: hand control back
         to the loop, whose next phase boundary answers [Timeout] *)
      if PCSatCommon.SolveDeadline.expired_strict () then Yield
      else inner_body ()
    and inner_body () =
      Common.Messenger.receive_request
        (PCSP.Problem.messenger_of APCSP.problem)
        id;
      (* a tuple the examples now hold and a table has no row for (the
         count of rows the examples' tuples need has changed): the
         templates are regenerated, as after a shape update, so that the
         constraint of the example at it is not asked of a candidate that is
         false there *)
      if
        !iters_after_updated <> 0
        && Map.Poly.existsi !tuple_tables
             ~f:(fun ~key:tvar ~data:(positions, _, row_count) ->
               !row_count (tuples_of_examples vs tvar positions)
               <> Option.value ~default:(-1)
                    (Hashtbl.Poly.find tuple_counts_at_rebuild tvar))
      then (
        Common.PhaseTime.event "synthesis/tuple-table-grew";
        init_incr ());
      if !iters_after_updated = 0 then (
        let stamp = Common.Clock.now_float in
        let secs t0 t1 = Time_float.Span.to_sec (Time_float.diff t1 t0) in
        let t0 = stamp () in
        Common.PhaseTime.with_phase "hspaces" (fun () -> update_hspaces vs);
        (* a strict deadline that passed while the hypothesis spaces and
           their truth tables were brought up to date (which stops entering
           cells at it) leaves the rest of the rebuild undone: the check
           below gives the round up, and the next round that is asked
           rebuilds from the start, since nothing here marks it done *)
        if not (PCSatCommon.SolveDeadline.expired_strict ()) then (
          let t1 = stamp () in
          if Lazy.force CgenProfile.on then
            Stdlib.prerr_endline
            @@ sprintf "[rebuild-profile] hspaces done %.3f" (secs t0 t1);
          ignore @@ reduce_quals_terms vs;
          VersionSpace.initialize_predicates id vs
            (PCSP.Problem.kind_map_of APCSP.problem)
          (*quals_terms_map*);
          let t2 = stamp () in
          Debug.print @@ lazy "**** for non-ucore";
          ref_templates :=
            Common.PhaseTime.with_phase "templates" (fun () ->
                initialize_templates ~ucore:None vs);
          template_bool_depth := templates_bool_depth !ref_templates;
          Common.PhaseTime.event
            (sprintf "synthesis/template-bool-depth-%d" !template_bool_depth);
          let t3 = stamp () in
          if config.learn_quals_from_ucores then
            Common.PhaseTime.with_phase "ucore-templates" (fun () ->
                List.iter qualifier_learning_strategies ~f:(fun strategy ->
                    Debug.print @@ lazy (sprintf "**** for %s" strategy.name);
                    strategy.templates <-
                      initialize_templates
                        ~ucore:
                          (Some
                             (strategy.shape, strategy.eq_atom, strategy.only_bools,
                             (* every strategy's question asserts the
                                coefficient bounds, and a core asked of it is
                                extended below ([Function.with_atom_bounds]) *)
                             true))
                        vs;
                    strategy.summed_templates <-
                      (if
                         strategy.ask_for_core
                         && has_chain_atoms strategy.templates
                       then
                         Some
                           (initialize_templates
                              ~ucore:
                                (Some
                                   ( strategy.shape,
                                     strategy.eq_atom,
                                     strategy.only_bools,
                                     false ))
                              vs)
                       else None)));
          if Lazy.force CgenProfile.on then
            Stdlib.prerr_endline
            @@ sprintf
                 "[rebuild-profile] hspaces %.3f predicates %.3f templates %.3f \
                  ucore_templates %.3f"
                 (secs t0 t1) (secs t1 t2) (secs t2 t3) (secs t3 (stamp ()));
          Debug.print @@ lazy "templates generated";
          let reason =
            if !rebuild_after_timeout_only then SynthesisBudget.Timeout_only
            else SynthesisBudget.Other
          in
          rebuild_after_timeout_only := false;
          (* the timeout-only reuse ([timeout_reuse_store]): a rebuild of any
             other kind, or one whose templates differ by more than fresh
             names, drops the stored generation *)
          timeout_reuse_pending := None;
          (match (reason, !timeout_reuse_store) with
          | SynthesisBudget.Timeout_only, Some (old_templates, sample, arg) -> (
              match templates_renaming old_templates !ref_templates with
              | Ok ren -> (
                  match renamed_cgen_output ren !ref_templates arg with
                  | Some arg' ->
                      Common.PhaseTime.event "synthesis/timeout-reuse/same-templates";
                      timeout_reuse_pending := Some (sample, arg')
                  | None ->
                      Common.PhaseTime.event "synthesis/timeout-reuse/rename-incomplete";
                      timeout_reuse_store := None)
              | Error (part, detail) ->
                  Common.PhaseTime.event
                    ("synthesis/timeout-reuse/other-templates/" ^ part);
                  if Lazy.force timeout_reuse_check_on then
                    Stdlib.prerr_endline
                    @@ sprintf "[timeout-reuse-check] refused part=%s %s" part
                         (String.prefix detail 3000);
                  timeout_reuse_store := None)
          | _ -> timeout_reuse_store := None);
          Common.PhaseTime.with_phase "renew-smt" (fun () ->
              renew_all_smt_instances ~reason ());
          Debug.print @@ lazy "solver initialized"));
      (* The deadline is read again here, after the rebuild and before any
         constraint is generated.  The check on entering the round is not
         enough: a rebuild can run past the deadline, and the constraint
         generation and the solver call after it are then answered for a
         loop that discards the answer at its next phase boundary.  They are
         not merely wasted: asserting a constraint into the solver is not
         covered by the solver's timeout, and a constraint of about 400,000
         nodes from one parametric example, asserted past the deadline, kept
         a run inside the assertion for minutes and past 3.5 GB. *)
      if PCSatCommon.SolveDeadline.expired_strict () then Yield
      else
      let quals_terms_changed =
        !iters_after_updated <> 0
        && reduce_quals_terms vs (*ToDo: always false?*)
      in
      if print_truth_table then
        Hashtbl.Poly.iteri vs.truth_table ~f:(fun ~key ~data ->
            let alist =
              Map.Poly.of_alist_exn
              @@ List.init (TruthTable.length_of_atoms data) ~f:(fun i ->
                  (i, 0))
            in
            let qlist = List.init (TruthTable.length_of_quals data) ~f:Fn.id in
            Debug.print
            @@ lazy
                 ("\n"
                 ^ TruthTable.str_of (key.CellArray.source, data) (qlist, alist)));
      if quals_terms_changed then (
        Debug.print @@ lazy "#quals has changed by the qualifier reduction";
        init_incr ();
        inner ())
      else
        match config.restart_threshold with
        | Some threshold when !iters_after_updated >= threshold -> (
            init_incr ();
            Common.PhaseTime.event "synthesis/restart";
            incr template_updates;
            coupled_update template_modules num_iters state None;
            match out_space_of () with [] -> inner () | outs -> OutSpace outs)
        | _ -> (
            if RLCfg.config.enable && RLCfg.config.ask_smt_timeout then (
              RLConfig.with_lock (fun () ->
              Debug.print_stdout
              @@ lazy
                   (sprintf "current timeout: %s"
                   @@
                   match default_smt_instance.smt_timeout with
                   | None -> "null"
                   | Some n -> string_of_int n);
              Out_channel.flush Out_channel.stdout;
              default_smt_instance.smt_timeout <-
                int_of_string_opt @@ In_channel.input_line_exn In_channel.stdin;
              ()));
            match
              if rotation_plan.allow_auxiliary then
                Common.PhaseTime.with_phase "wf-lp" (fun () -> wf_lp_round vs)
              else None
            with
            | Some (cand, certs) ->
                VersionSpace.set_kind_certs vs certs;
                iters_after_updated := !iters_after_updated + 1;
                prev_cand := cand;
                last_proposed_cand := cand;
                vs.VersionSpace.synthesis_stalled := false;
                Cands (cand, [])
            | None ->
            match
              if rotation_plan.allow_auxiliary then per_unknown_round vs
              else None
            with
            | Some (cand, certs) ->
                (* counted as a round of the epoch, so the restart threshold
                   applies as to joint rounds; [prev_sample] is left alone
                   because the joint instance has not seen this round's
                   examples *)
                VersionSpace.set_kind_certs vs certs;
                iters_after_updated := !iters_after_updated + 1;
                prev_cand := cand;
                last_proposed_cand := cand;
                vs.VersionSpace.synthesis_stalled := false;
                Cands (cand, [])
            | None ->
            let diff_sample =
              Set.diff (VersionSpace.synthesis_examples_of vs) !prev_sample
            in
            (* Level 1: a candidate over the qualifiers already in hand.  It
               asks for an unsat core because a failure here is what levels 2
               and 3 work from. *)
            Debug.print @@ lazy "\n*** finding a candidate using [non-ucore]";
            (* the first question after a template rebuild: the whole question
               is in [arg] then, and it is the one a futile round repeats *)
            let memo_round = !iters_after_updated = 0 in
            let arg =
              match !timeout_reuse_pending with
              | Some (sample, arg')
                when !default_cgens_since_renew = 0
                     && Set.is_empty !prev_sample
                     && Set.equal sample diff_sample
                     && take_param_cnstrs default_smt_instance ->
                  (* the stored generation, renamed to the rebuilt templates,
                     stands for this one ([timeout_reuse_store]); its
                     parameter bounds are among its constraints *)
                  timeout_reuse_pending := None;
                  incr default_cgens_since_renew;
                  let _, _, ktu, kc, _, _, _, _ = arg' in
                  ref_key_tvar_update_list_map := ktu;
                  ref_key_clause_map := kc;
                  Common.PhaseTime.event "synthesis/timeout-reuse/reused";
                  (if Lazy.force timeout_reuse_check_on then
                     let fresh =
                       cgen ~incremental:false ~add_param_cnstrs:true
                         diff_sample vs !ref_templates
                     in
                     let a = canonical_cgen_output !ref_templates arg' in
                     let b = canonical_cgen_output !ref_templates fresh in
                     let first_diff =
                       List.find_map (List.zip_with_remainder a b |> fst)
                         ~f:(fun (x, y) ->
                           if String.equal x y then None else Some (x, y))
                     in
                     Stdlib.prerr_endline
                     @@ sprintf "[timeout-reuse-check] %s reused %d fresh %d%s"
                          (if List.equal String.equal a b then "equal"
                           else "DIFFERENT")
                          (List.length a) (List.length b)
                          (match first_diff with
                          | None -> ""
                          | Some (x, y) ->
                              sprintf " first: reused [%s] fresh [%s]"
                                (String.prefix x 400) (String.prefix y 400)));
                  timeout_reuse_store := Some (!ref_templates, diff_sample, arg');
                  arg'
              | _ ->
                  timeout_reuse_pending := None;
                  let first =
                    !default_cgens_since_renew = 0 && Set.is_empty !prev_sample
                  in
                  let add_param_cnstrs = take_param_cnstrs default_smt_instance in
                  let draws = !cell_random_draws in
                  let arg =
                    cgen ~incremental:true ~add_param_cnstrs diff_sample vs
                      !ref_templates
                  in
                  incr default_cgens_since_renew;
                  timeout_reuse_store :=
                    if
                      (not config.timeout_rebuild_reuses_constraints)
                      || !cell_random_draws <> draws
                      || not (Map.Poly.is_empty partial_sol_smt_instance)
                    then None
                    else if first then
                      if add_param_cnstrs then
                        Some (!ref_templates, diff_sample, arg)
                      else None
                    else
                      (* a later generation into the same solver joins the
                         store ([timeout_reuse_store]) *)
                      (match !timeout_reuse_store with
                      | Some (tmpls, sample, stored_arg)
                        when phys_equal tmpls !ref_templates
                             && (not add_param_cnstrs)
                             && Set.equal sample !prev_sample ->
                          Some
                            ( tmpls,
                              Set.union sample diff_sample,
                              union_cgen_outputs stored_arg arg )
                      | _ -> None);
                  arg
            in
            match
              SynthesisBudget.ask_reasking
                ~reask:config.reask_on_timeout_without_rebuild
                ~timeout_only:(function
                  | UnsatCore (ucores, labels) ->
                      !last_query_timed_out && timeout_only_labels ucores labels
                  | Candidate _ -> false)
                ~budget:(fun () -> default_smt_instance.smt_timeout)
                ~expired:PCSatCommon.SolveDeadline.expired_strict
                (fun ~again ->
                  csolve ~ucore:true ~again ~memo:memo_round
                    default_smt_instance arg)
            with
            | Candidate (cand, certs) ->
                (* whether [cand] is the candidate the last round proposed,
                   which is what makes a round "non-progress" *)
                let non_progress cand =
                  let normalize term =
                    let senv, term = Logic.ExtTerm.let_lam term in
                    let senv' =
                      List.mapi senv ~f:(fun i (_, s) ->
                          (Ident.Tvar (sprintf "x%d" (i + 1)), s))
                    in
                    Logic.ExtTerm.mk_lambda senv'
                    @@ Logic.ExtTerm.rename
                         (Map.Poly.of_alist_exn
                         @@ List.map2_exn senv senv' ~f:(fun (x, _) (y, _) ->
                             (x, y)))
                         term
                  in
                  (not @@ Map.Poly.is_empty cand)
                  &&
                  if config.non_progress_up_to_bound_names then
                    PCSatCommon.CandidateEquiv.same_candidates !prev_cand cand
                  else
                    Map.Poly.equal
                      (fun (_, phi1) (_, phi2) ->
                        Stdlib.(normalize phi1 = normalize phi2))
                      !prev_cand cand
                in
                let plain_cand = cand in
                let cand, certs = rotate arg (cand, certs) in
                VersionSpace.set_kind_certs vs certs;
                iters_after_updated := !iters_after_updated + 1;
                prev_sample := Set.Poly.union_list [ diff_sample; !prev_sample ];
                (* [rotate_undecided_grow_too]: the plain question returned the
                   last round's candidate and rotation replaced it; the
                   templates are grown as on a non-progress round, and the
                   rotated candidate is still proposed this round *)
                let grown_beside_rotation =
                  config.rotate_undecided_grow_too
                  && (not (phys_equal plain_cand cand))
                  && non_progress plain_cand
                in
                if grown_beside_rotation then (
                  init_incr ();
                  Common.PhaseTime.event "synthesis/non-progress-beside-rotation";
                  incr template_updates;
                  coupled_update template_modules num_iters state
                    (Some
                       (Map.Poly.map template_modules ~f:(fun _ ->
                            Set.Poly.singleton Shape))));
                let outs_beside_rotation =
                  if grown_beside_rotation then out_space_of () else []
                in
                if not (List.is_empty outs_beside_rotation) then
                  OutSpace outs_beside_rotation
                else if non_progress cand then (
                  (* non progress detecetd *)
                  init_incr ();
                  Common.PhaseTime.event "synthesis/non-progress";
                  incr template_updates;
                  coupled_update template_modules num_iters state
                    (Some
                       (Map.Poly.map template_modules ~f:(fun _ ->
                            Set.Poly.singleton Shape)));
                  Debug.print @@ lazy "*** all templates updated";
                  (* and then ask whether any template has left the space it is
                     allowed, exactly as the two other update sites do.  This
                     one is reached when the candidate did not change -- no
                     progress -- and it used to recurse unconditionally, which
                     is what turns "the constraint is unsatisfiable and nothing
                     was learnt" into a loop that grows the template for ever:
                     105 disjuncts over eleven qualifiers in 45 s on one input,
                     141 over 462 rounds on another, with the answer that says
                     the solution is outside the family never reached because
                     the family was grown instead of exhausted.  With no bound
                     stated this still never fires, so nothing changes for a
                     problem that states none. *)
                  match out_space_of () with
                  | [] -> inner ()
                  | outs -> OutSpace outs)
                else (
                  prev_cand := cand;
                  last_proposed_cand := cand;
                  vs.VersionSpace.synthesis_stalled := false;
                  Cands (cand, partial_candidates_of diff_sample vs))
            (*| UnsatCore (_, _) ->
                init_incr ();
                renew_smt_instance default_smt_instance;
                match
                  csolve ~ucore:true default_smt_instance
                  @@ cgen ~incremental:true (VersionSpace.examples_of vs) vs !ref_templates
                with
                | Candidate (cand, certs) ->
                    VersionSpace.set_kind_certs vs certs;
                    (*unreachable?*)
                    iters_after_updated := !iters_after_updated + 1;
                    prev_sample := VersionSpace.examples_of vs;
                    prev_cand := cand;
                    Cands
                      ( cand,
                        partial_candidates_of (VersionSpace.examples_of vs) vs
                      )*)
            | UnsatCore (ucores0, _)
              when Option.is_some (adm_bottom_refutation vs ucores0) ->
                (* no admissible interpretation fits the core, so no template
                   does: learning and widening would only ask this question
                   again *)
                Refuted
            | UnsatCore (ucores0, _)
              when separate_conflicting_carriers
                     ~current:(VersionSpace.synthesis_examples_of vs) ucores0 ->
                (* the core is unsatisfiable whatever the templates are: ask
                   the round again, templates unchanged, with the core's
                   examples on carriers of their own (the constraints are
                   regenerated, since [init_incr] drops the incremental
                   state) *)
                init_incr ();
                inner ()
            | UnsatCore (ucores0, pvar_labels_map0) ->
                init_incr ();
                let quals_changed, pvar_labels_map =
                  if
                    config.learn_quals_from_ucores
                    && (not @@ Set.is_empty ucores0)
                  then
                    (* Level 2: learn new qualifiers, trying each shape in
                         turn and stopping at the first that learns one.  What
                         each shape is and why the last one is different is at
                         [qualifier_learning_strategies]. *)
                    (* Each attempt that comes back with an unsat core has
                       learned which template parameters that core blames, and
                       every one of those is something the search should widen.
                       Keeping only the last attempt's map -- which is what this
                       did, with a [ToDo] saying so -- throws away what the
                       earlier ones found, so the labels are unioned per
                       predicate instead. *)
                    let merge_labels =
                      Map.Poly.merge ~f:(fun ~key:_ -> function
                        | `Left s | `Right s -> Some s
                        | `Both (s1, s2) -> Some (Set.union s1 s2))
                    in
                    (* REACHABLE ON THE DEFAULT PATH. Off -- which is every
                       shipped configuration -- this discards the accumulator
                       and returns the attempt's own map, so [run] threads a
                       value it never reads and the result is the last
                       attempt's map, exactly as before. *)
                    let merge_labels acc m =
                      if config.learning.blame.every_attempt then
                        merge_labels acc m
                      else m
                    in
                    (* a map that blames something a template module acts
                       on: not empty and not [TimeOut] alone for every
                       predicate *)
                    let informative m =
                      not (timeout_only_labels Set.Poly.empty m)
                    in
                    (* [seen]: the maps returned before, newest first, ending
                       with the candidate search's own *)
                    let rec run acc seen = function
                      | [] -> (false, acc) (* unreachable *)
                      | _ :: _ when PCSatCommon.SolveDeadline.expired_strict () ->
                          (false, acc)
                      | strategy :: rest -> (
                          match
                            learn_quals_from_ucore ~strategy ucores0 vs
                              pvar_labels_map0
                          with
                          | `Learned res -> res
                          | `Unsat_core pvar_labels_map ->
                              let acc = merge_labels acc pvar_labels_map in
                              if List.is_empty rest then (
                                (* every attempt came back with an unsat core: the
                                     given constraint set is likely unsat, but since
                                     parametric examples are used, additional checks
                                     are required to conclude this *)
                                Debug.print
                                @@ lazy
                                     "*** qualifiers not learned from unsat \
                                      core";
                                let blame =
                                  SynthesisBudget.blame_after_learning
                                    ~prefer_informative:
                                      config.learning.widen.from_core_after_timeout
                                    ~informative ~last:acc ~earlier:seen
                                in
                                if not (phys_equal blame acc) then
                                  Common.PhaseTime.event
                                    "synthesis/blame-from-earlier-core";
                                (false, blame))
                              else run acc (pvar_labels_map :: seen) rest)
                    in
                    run pvar_labels_map0 [ pvar_labels_map0 ]
                      qualifier_learning_strategies
                  else (false, pvar_labels_map0)
                in
                (* a pair of examples no qualifier tells apart: grow the
                   vocabulary where the pair differs, since no shape over the
                   qualifiers in hand can fit it (see [separate_examples]) *)
                let quals_changed =
                  quals_changed
                  || config.learning.separate_examples
                     && (not (Set.is_empty ucores0))
                     && separate_examples ucores0
                in
                let widen_shape () =
                  let t0 = Common.Clock.now_float () in
                  incr template_updates;
                  (* level 3 reached: the phase report's count of shape
                     growths *)
                  Common.PhaseTime.event "synthesis/widen-shape";
                  coupled_update template_modules num_iters state
                    (Some pvar_labels_map);
                  if Lazy.force CgenProfile.on then
                    Stdlib.prerr_endline
                    @@ sprintf "[rebuild-profile] widen %.3f"
                         (Time_float.Span.to_sec
                            (Time_float.diff (Common.Clock.now_float ()) t0));
                  Debug.print @@ lazy "*** all templates updated";
                  match config.sync_threshold with
                  | None -> ()
                  | Some thre ->
                      Map.Poly.iter template_modules ~f:(fun (module FT) ->
                          FT.sync thre)
                in
                if quals_changed then (
                  Common.PhaseTime.event "synthesis/learned";
                  consecutive_failures := 0;
                  (* The two moves are NOT symmetric, which is why their order is
                     not a thing that can simply be swapped: learning reports
                     whether it changed anything, and this branch is where it
                     did, whereas growing the shape is unconditional and has no
                     failure outcome except leaving a bound that is unset by
                     default.  So the policy that spends the whole vocabulary
                     budget before the first structural step is not one of two
                     orders but the only one the asymmetry admits -- unless the
                     shape is grown here as well, which is what this does.
                     Measured on a corpus where learning fires 21 times against
                     4 failures on one file and 5 against 86 on another: tying
                     the structural budget to learning's failures hands those
                     two files wildly different budgets, and this does not. *)
                  if config.learning.widen.shape_with_learning then widen_shape ();
                  match out_space_of () with
                  | [] -> inner ()
                  | outs -> OutSpace outs)
                else (
                  consecutive_failures := !consecutive_failures + 1;
                  match config.learning.yield_after_failures with
                  | Some n when !consecutive_failures >= n ->
                      Debug.print
                      @@ lazy
                           (sprintf
                              "*** yielding after %d rounds that fitted nothing"
                              !consecutive_failures);
                      consecutive_failures := 0;
                      (* tell the phases after this one that the loop is not
                         going to synthesise its way out, so that a mechanism
                         which earns its cost only here can switch itself on *)
                      vs.VersionSpace.synthesis_stalled := true;
                      Yield
                  | _ ->
                  (* Level 3: no shape learned a qualifier, so grow the
                     structural parameters from what the last shape's core
                     blamed. *)
                  (* A failure that is only a synthesis timeout -- no core,
                     every predicate labelled [TimeOut] -- leaves the shape as
                     it was, so the rebuild it leads to may keep the doubled
                     budget (see [renew_smt_instance]). *)
                  let timeout_only =
                    timeout_only_labels ucores0 pvar_labels_map0
                  in
                  (* A parity template that reads a timeout as a shape failure
                     ([timeout_as_shape_failure_after]) may change its shape
                     here; the rebuild is then not timeout-only and the new
                     shape is asked at the configured budget.  Off, no template
                     reads [TimeOut] and the states are not compared. *)
                  let states_before =
                    if
                      timeout_only
                      && Option.is_some
                           config.parity_predicate_template
                             .timeout_as_shape_failure_after
                    then
                      Some
                        (Map.Poly.map template_modules
                           ~f:(fun (module FT : Template.Function.Type) ->
                             FT.str_of ()))
                    else None
                  in
                  widen_shape ();
                  rebuild_after_timeout_only :=
                    timeout_only
                    && Option.value_map states_before ~default:true
                         ~f:(fun before ->
                           Map.Poly.for_alli before ~f:(fun ~key ~data ->
                               let (module FT : Template.Function.Type) =
                                 Map.Poly.find_exn template_modules key
                               in
                               String.equal data (FT.str_of ())));
                  match out_space_of () with
                  | [] -> inner ()
                  | outs -> OutSpace outs))
    in
    (* The probe returns before the solver sees this round's examples, and it
       leaves [prev_sample] alone, so the incremental constraint generation
       adds them in the next round exactly as if this round had not happened.
       It leaves [prev_cand] alone too: the non-progress test compares two
       template answers, and the probe is not one.  [last_proposed_cand]
       nevertheless records it for an undecided rotation. *)
    let senv = PCSP.Problem.senv_of APCSP.problem in
    if
      rotation_plan.allow_auxiliary
      && config.false_probe_on_negative_examples && (not !false_probe_done)
      && FalseProbe.applies
           ~kind_map:(PCSP.Problem.kind_map_of APCSP.problem)
           ~senv (VersionSpace.synthesis_examples_of vs)
    then (
      false_probe_done := true;
      Debug.print
      @@ lazy
           "\n\
            *** no example asks a predicate to hold: proposing false for \
            every predicate";
      vs.VersionSpace.synthesis_stalled := false;
      let cand = FalseProbe.candidate senv in
      last_proposed_cand := cand;
      Cands (cand, []))
    else inner ()
end
