open Core
open Common.Util

(* definitions for software model checking [PLDI'24] *)

type cex_typ = QE | Model | MBP of int
(* 0 : use latest, 1 : use saved, 2 : use saved loop invariant *)
[@@deriving yojson]

type com_typ =
  | Or
  | Return of bool (* cex accumulation *)
  | Yield of
      bool (* query weakening *) * bool (* share trace among coroutines *)
[@@deriving yojson]

type strategy = Solve | Refine of cex_typ * com_typ [@@deriving yojson]
type cshare = Level | Global of bool (* use saved *) [@@deriving yojson]

type induct =
  | Normal of bool (* use disjuncts *)
  | Light of bool (* use disjuncts *)
[@@deriving yojson]

(* Which proof search decides a CHC-shaped muCLP problem.
   [Frame_search] is the bottom-up, Spacer-style frame search (with the
   top-down variant of [top_down_search]); [Relational] is the induction-based
   proof search of Unno, Torii and Sakamoto, "Automating Induction for Solving
   Horn Clauses" (CAV 2017), which unfolds, applies induction hypotheses and
   folds lemmas, and reads the fields marked "relational verification" below.  The frame search is the
   default: it is the one every shipped configuration has run.  [Uchc_refine] is the property-directed
   procedure for universally quantified Horn clauses (clause bodies that quantify universally over
   predicate occurrences), which reads an SMT-LIB input's assertions as written, before the reader
   replaces such a universal by a functional predicate; it takes only that input, and decides it alone.
   [Uchc_bounded_unfolding] reads the same inputs as [Uchc_refine] and builds the same clause system,
   then, when every body universal ranges over finitely many values that the clause defines by
   equations (the bounded fragment of Faella and Parlato, "Reachability Games Modulo Theories with a
   Bounded Safety Player", AAAI 2023), unfolds each universal premise into its finitely many instances,
   which gives plain Horn clauses, and hands them whole to [pcsp_solver]; outside that fragment it
   answers unknown with the reason ([UchcBoundedUnfolding]). *)
type proof_search =
  | Frame_search
  | Relational
  | Uchc_refine
  | Uchc_bounded_unfolding
[@@deriving yojson]

(* definitions for QSMT solving *)

(* The level [j'] a lemma learned at level [j] returns to (the model-based projection
   of the unsat core eliminates levels [j - 1] and deeper, so every free variable of the
   lemma lies at level [j - 2] or below).  Odd levels are existential and even levels
   universal, so the levels of [j]'s parity are those of the player who lost at [j].
   [Deepest_own_variable]: the level of the deepest free variable of the lemma that
   belongs to that player (1 or 2 if none), as in Bjorner and Janota (LPAR 2015,
   Algorithm 1); a free variable of the other player may lie deeper.
   [Chronological]: always [j - 2].
   [Deepest_own_variable_projected]: [Deepest_own_variable]'s level, the lemma's
   variables deeper than it projected away once.
   [Deepest_own_variable_projected_repeatedly]: the same, repeated (projecting below
   the new level and taking its deepest own variable again) until the level no longer
   changes, so the lemma mentions no variable deeper than the level returned to.
   [Deepest_any_variable]: the level of the deepest free variable of the lemma of
   either player, moved one level deeper when it has the other parity: the lowest
   level of [j]'s parity that no free variable of the lemma lies deeper than, the
   lemma kept as projected.  This is the return Bocevska, Tsukada, Unno, Padon and
   Shoham (CAV 2026, Section 6.2) propose in place of [Deepest_own_variable]'s, which
   may return below a free variable of the other player and then fail to make
   progress; the paper asks for the largest such level of {j - 2, j - 4, ...}, which
   read literally is always [j - 2] ([Chronological]), so the lowest one is taken.
   For [j >= 3] every choice returns to a level of [j]'s parity at most [j - 2].
   The default is [Deepest_any_variable], with [Entry_model] as the model the search
   resumes with: the CAV 2026 procedure with both of its changes to backjumping, which
   answered the most of every pair measured on the LIA and LRA QSMT corpus and lost
   nothing measured on the Boolean and bit-vector inputs where it acts. *)
(* The exact procedure for stochastic problems over the reals; see the
   [ssmt_engine] field. *)
type ssmt_engine = Generator_or_unknown | Cad_elimination [@@deriving yojson]

(* What a stochastic problem answers on stdout; see the [ssmt_report]
   field. *)
type ssmt_report = Verdict | Value [@@deriving yojson]

(* The single-cell construction of the stochastic Horn clause procedure; see
   the [stochastic_horn_cell] field. *)
type stochastic_horn_cell = Lazard_cell | Full_cad_cell [@@deriving yojson]

(* The interpolant the stochastic Horn clause procedure takes into a bound;
   see the [stochastic_horn_interpolant] field. *)
(* How the stochastic Horn clause procedure computes its weakest
   interpolant; see the [stochastic_horn_weakest] field. *)
type stochastic_horn_weakest =
  | Weakest_by_covering
  | Weakest_by_reading
  | Weakest_by_elimination
[@@deriving yojson]

(* How the stochastic Horn clause procedure divides a cap among the outcomes
   of a randomized quantifier; see the [stochastic_horn_budget] field. *)
type stochastic_horn_budget = Proportional_budget | Water_level_budget
[@@deriving yojson]

(* How the stochastic Horn clause procedure computes its strongest
   interpolant; see the [stochastic_horn_strongest] field. *)
type stochastic_horn_strongest =
  | Strongest_by_covering
  | Strongest_by_elimination
[@@deriving yojson]

type stochastic_horn_interpolant =
  | Strongest_interpolant
  | Weakest_interpolant
  | Strongest_dropped_interpolant
  | Cvc5_interpolant
  | Yices_interpolant
  | Farkas_interpolant
  | Portfolio_interpolant
  | Mathsat_interpolant
  | Portfolio_with_mathsat_interpolant
[@@deriving yojson]

type backtrack_strategy =
  | Deepest_own_variable
  | Chronological
  | Deepest_own_variable_projected
  | Deepest_own_variable_projected_repeatedly
  | Deepest_any_variable
[@@deriving yojson]

(* Which model-based projection turns a refutation at the innermost quantifier block
   into a lemma for the frame two levels out.  The two decide the same question and
   neither is uniformly better.

   [Resolve] resolves the bounds on each variable against each other (Bjorner and
   Janota, "Playing with Quantified Satisfaction", LPAR-20 2015).  Its output never
   exceeds the unsat core it is given, and where the core carries a divisibility
   constraint one lemma describes one congruence class, so refutations that differ
   only by residue need one lemma each.

   [TermSelection] eliminates the whole block at once by choosing a witness term per
   variable (Farzan and Kincaid, "Linear Arithmetic Satisfiability via Strategy
   Improvement", IJCAI 2016) and instantiating the matrix with them.  The instance
   keeps the matrix's disjunctions, so one lemma can do the work of many, and its
   size is the matrix's rather than the core's -- the trade is the number of lemmas
   against the size of each.  It applies only to the innermost block, where every
   remaining variable belongs to the refuted player and the instance therefore stays
   quantifier-free, and only where the selection covers every variable of the block;
   [Resolve] runs wherever it does not.

   On reals, instead of a real term, [TermSelection] takes the upper end of the cell
   of the model's value among the core's bounds, virtually (the end minus an
   infinitesimal, or plus infinity where there is no upper bound), and substitutes it
   into the whole matrix atom by atom by Loos and Weispfenning's rules ("Applying
   linear quantifier elimination", The Computer Journal 36(5), 1993, Theorem 3.5 and
   pp. 453-454), so that no infinitesimal survives in the lemma.  The model satisfies
   the core at the point.  The lemma keeps the refuted level's variables free, so the
   point is taken only where no atom of the matrix mentions both one of them and a
   variable the point replaces (elsewhere one value of them would have to win for
   every small infinitesimal at once, which the win does not give), and a real term is
   selected otherwise.  Where a variable is not affine in some atom of the matrix, the
   core is projected instead.  No effect on integers. *)

(* Which end of the cell the virtual point is taken at: [Upper] (the least strict
   upper bound minus an infinitesimal, or plus infinity), [Lower] (the greatest strict
   lower bound plus an infinitesimal, or minus infinity; the same argument as [Upper]
   under the reflection x |-> -x), or [Both] (one instance per end, each with its own
   fresh copy of the refuted level's variables: with one shared copy the conjunction
   is not implied by the win, as for (x > 0 /\ y > 0) \/ (x < 1 /\ y < 0) with the
   cell (-1, 2), where the ends give y > 0 and y < 0). *)
type virtual_end = Upper | Lower | Both [@@deriving yojson]

type innermost_projection =
  | Resolve
  | TermSelection of {
      (* whenever a level is satisfied, replace the fresh variables
         of each selection lemma in that level's frame by terms selected at the model, and
         add the atoms of the instance to the strategy's atoms.  On its own, a selection
         lemma's atoms that mention its fresh variables never reach the strategy, so the
         next level can propose a move in the region the lemma excludes and the same lemma
         be learned again.  The instance is implied by the lemma's body at that model only;
         it serves as a source of atoms and is never added to a frame, so the frames keep
         the existential lemma.  This follows the elimination of a formula's existentials
         by term selection in Bocevska et al. (CAV 2026, proof of Lemma 4); it changes the
         search, not soundness *)
      instantiate_fresh : bool; [@default false]
      virtual_end : virtual_end; [@default Upper]
      (* where neither a virtual point nor an equality applies and a real
         variable is bounded on both sides at the model, select the midpoint of
         the two bounds rather than the bound nearer the model moved by a step
         computed from the model.  The midpoint has finitely many values over
         the models of one formula; the step does not, so the same exclusion
         can be learned again with a new constant *)
      real_midpoint : bool; [@default false]
    }
[@@deriving yojson]

(* A store, per predicate, of the cubes the blocking loop found blocked,
   indexed by the level (frames counted from the bottom) at which they were
   blocked.  [seed_by_level]: a call at level [j] seeds the cubes recorded at
   [j] without a check and checks once those recorded only at [j - 1] (a
   push).  Sound because, along one search thread, a frame is only ever
   replaced by a formula implying it, and a frame's body is monotone in the
   frames below, so a cube blocked at level [j] stays blocked there.  Used
   only under the [Or] and [Return] strategies, on the queries over
   bit-vectors and Booleans that the cube cache serves.
   [level_solvers = n] (0: off): keep up to [n] Z3 solvers, one per
   (predicate, level), across blocking calls instead of one emptied per call.
   Each antecedent a solver is asked under is asserted once, as the
   implication from a fresh selector, and a check assumes the selector of
   the call's antecedent; asserting differs from a fresh solver only in the
   solver's history, so every answer keeps its meaning (models and cores, and
   with them the search path, may differ).  The antecedent's quantified
   variables are then named by their position, so that the same frames give
   the same antecedent.  Same restrictions as [seed_by_level].
   [bit_level] (only with [level_solvers > 0]): the cube checks of a call
   served by a kept solver are asked of one propositional instance per
   domain holding the bit-blasted antecedents and literals instead (see
   [BitFrame.checker]); a formula it declines (a sort other than Booleans
   and bit-vectors, a quantifier, a function) sends the check to Z3 as
   without it.  The answers and cores mean what Z3's do.
   [incremental_exit] (independent of the other fields): the blocking loop's
   exit check (is the conjunction of the lemmas so far consistent with the
   query's negated right side?) is asked of one Z3 solver per call in the
   call's context, holding the negated right side and each lemma asserted
   once, as it is learned, instead of a fresh pooled question per round.  The
   lemma set only grows within a call, so the solver's assertions are always
   exactly the round's question and no scope is opened; only the solver's
   history differs, so every answer keeps its meaning (models, and with them
   the next cube, may differ).
   [exit_simple_solver] (only with [incremental_exit]): that solver is Z3's
   simple solver (its incremental core without the preprocessing tactics the
   default solver applies to a first check) instead of the default one.  It
   is given the same assertions, so its answers mean what the default
   solver's do; models may differ.
   [lazy_nonlinear] (only with [bit_level]): a leaf the propositional
   instance bit-blasts has its divisions and remainders that are not ground
   and its multiplications of two non-numerals (the applications whose
   circuit is quadratic in the width) replaced by fresh words, their
   non-numeral arguments held equal to fresh
   words too, and an operator's own circuit is added only when a [sat]
   model of a check violates it, the solve then being repeated (lazy
   bit-blasting with abstraction, as in Niemetz, Preiner and Zohar,
   "Scalable Bit-Blasting with Abstractions", CAV 2024).  The abstraction
   only removes constraints, so [unsat] and its cores keep their meaning,
   and [sat] is answered only on a model satisfying every definition of the
   leaves it makes true; so the answers mean what [bit_level]'s do.
   [definition_templates] (only with [lazy_nonlinear]): a definition
   added on demand is encoded through the CNF templates of
   [leaf_templates] (one per operator, numerals and width, Z3 asked once
   per template); the clauses are a CNF of the same definition, so the
   answers mean what [lazy_nonlinear]'s do.
   [lazy_nonlinear_relevant] (only with [lazy_nonlinear]): a round adds
   only the violated definitions the model's value of the checked formulas
   depends on: from the assumed literals through the and/or nodes (one
   true member of a disjunction), into a [let]'s body, and from a leaf
   into the definition of each [let]-bound word its value reads, entering
   one branch of an [ite] and one absorbing argument of a conjunction,
   disjunction, [bvand] or [bvor] (or a zero factor of [bvmul]).  [sat] is
   answered when none is left, the unreached [let]-bound words and
   abstracted results then being recomputable from their definitions
   without changing any value read; so the answers mean what
   [lazy_nonlinear]'s do.
   [kept_bit_models] (only with [bit_level]): the words' values of each
   model of a call's [sat] check are kept for the call, and a later check of
   seeding or generalisation whose literals are all true of a kept model is
   answered [sat] without a solve.  Every kept model is a model of the
   call's antecedent, so such literals have a common model with it and the
   check would have answered [sat]; the answers mean what [bit_level]'s do
   (the solver's learnt clauses and phases, and with them later models and
   cores, may differ).
   [leaf_templates] (only with [bit_level]): a leaf the propositional
   instance bit-blasts whose Z3 expression is, up to a renaming of its
   words, that of a leaf bit-blasted before is given the earlier leaf's
   clauses with the words' bits and fresh auxiliaries substituted, without
   asking Z3's tactics again (see [BitFrame.blast_templated]).  The clauses
   are a CNF of the same guarded leaf, so the answers mean what
   [bit_level]'s do (the CNF, and with it models and cores, may differ).
   [bit_domain] (only with [bit_level]): each check of the propositional
   checker decides only the variables in the cone of its assumptions (the
   variables of the clauses added for an assumed formula and, recursively,
   for its subformulas); the rest stay unassigned.  Every clause of the
   checker is guarded by a subformula's literal, so a model of the cone
   extends to the whole instance and the answers keep their meaning.
   [bit_domain_pin] (only with [bit_domain]): the cone of the call's [phi1]
   stays decided across the checks of one blocking call, so each check walks
   and switches only the cone of its cube's literals.
   [leaf_contexts] (only with [bit_level]): the leaves the propositional
   checker bit-blasts in one encoding batch (the encoding of one formula, or
   one round of definitions added by [lazy_nonlinear]) are bit-blasted in a
   Z3 context made for the batch, each leaf printed as SMT-LIB and read
   back into it, and the context is dropped at the batch's end with one
   full major collection, so that what the tactics allocate is released
   (see [BitFrame.in_batch]).  The leaf read back is the same formula, so
   its clauses are a CNF of the same guarded leaf and the answers mean what
   [bit_level]'s do.  The checker is made once per domain, so the first
   blocking call's setting holds for the domain. *)
type persistent_frames = {
  seed_by_level : bool; [@default false]
  level_solvers : int; [@default 0]
  bit_level : bool; [@default false]
  incremental_exit : bool; [@default false]
  exit_simple_solver : bool; [@default false]
  lazy_nonlinear : bool; [@default false]
  definition_templates : bool; [@default false]
  lazy_nonlinear_relevant : bool; [@default false]
  kept_bit_models : bool; [@default false]
  leaf_templates : bool; [@default false]
  bit_domain : bool; [@default false]
  bit_domain_pin : bool; [@default false]
  leaf_contexts : bool; [@default false]
}
[@@deriving yojson]

(* The two choices of how a conditional and a let-bound definition inside a
   term reach the model-based projection; their meaning is documented with the
   projection, [Interpolation.MbpProject]. *)
type projection_conditionals = Interpolation.MbpProject.projection_conditionals =
  | All_paths
  | All_paths_up_to of int
  | Model_path_for_targets
[@@deriving yojson]

type projection_lets = Interpolation.MbpProject.projection_lets =
  | Inline_lets
  | Name_subterms of {
      compare_branches : bool; [@default false]
      substitute_tainted : bool; [@default false]
    }
[@@deriving yojson]

(* One way of eliminating a counterexample's auxiliary variables (those that are
   not the predicate's arguments) when the frame search turns a model into a
   counterexample, tried in the order of [counterexample_projections]: the first
   that returns wins.
   [Mbp]: the model-based projection of [Interpolation.MbpProject]; it declines by
   raising (a rule that does not apply, an unbound variable, a failed check).
   [Model_values]: the model's value of each eliminated variable substituted (or,
   where the site keeps only the arguments, the arguments equated with their
   values); it never declines, so a step listed after it is never reached.  Its
   result is a single point of the model, so a search that keeps reaching it
   enumerates points: it costs termination, never soundness. *)
type counterexample_projection = Mbp | Model_values [@@deriving yojson]

(* One way of eliminating one non-Boolean variable of a quantifier block in the
   QSMT solver's model-based projection, tried in the order of
   [qsat_projections].  Each step either returns the projected atoms, or
   declines and hands the next step the atoms (possibly rewritten into an
   equivalent-in-the-model form that implies the original); when every step has
   declined, the theory projection's failure is raised.
   [Theory_mbp]: the projection module of the variable's sort (datatype, array,
   or the block's arithmetic theory; an uninterpreted sort has none and
   declines).  An integer variable occurring outside arithmetic positions (under
   an array read or a constructor) declines without being tried, since the
   arithmetic projection is exact only in arithmetic positions.
   [Read_over_write]: integers only; resolves the reads over stores whose index
   mentions the variable by the model (adding the index (dis)equalities that
   decide each), hands the rewritten atoms on, and tries the theory projection on
   them when the variable is then in arithmetic positions only.
   [Extensionality]: integers only; a variable occurring in a single disequality
   [a[i] != e] becomes [a != K(e)], exactly.
   [Formula_term]: a subterm of the formula free of the block, under which every
   touched atom holds in the model, substituted for the variable.
   [Quotient_purify]: integers only; each quotient [t div k] ([k] a positive
   numeral) whose dividend mentions the variable becomes a fresh variable [q]
   bounded by [k q <= t <= k q + k - 1], valued by the model, and the variable
   and the fresh ones are eliminated by the arithmetic projection; declines when
   no such quotient exists or any of them is left outside arithmetic positions.
   The bounds determine each [q], so the result implies the existential
   closure.  On integers term selection divides a bound by the variable's
   coefficient, so its lemmas put such quotients into outer levels' cores, where
   the variable would otherwise reach [Model_value], one point per refutation.
   [Quotient_purify_upto n]: [Quotient_purify], declining when it would make
   more than [n] fresh variables.  Each fresh variable adds a divisibility case
   to the arithmetic projection, so a core carrying many quotients yields a
   large congruence lemma; where finitely many points answer the question (a
   bounded search such as the Frobenius instances) those point lemmas from
   [Model_value] are the cheaper refutation.  The bound is a resource limit,
   not a property of the problem: declining is always sound.
   [Quotient_purify_flat]: [Quotient_purify], declining when the quotients are
   nested, i.e. some purified quotient's dividend holds another one (a
   mixed-radix form such as [(c + v - 11 ((v - 7) div 11)) div 7], which term
   selection builds when it divides bounds by several coefficients in turn).
   Eliminating a nest's fresh variables one after another multiplies the
   divisibility modulus by every layer's divisor, so the lemma's congruence
   classes become as thin as the point lemmas of [Model_value] while each later
   query over them is slower; a flat quotient adds its one divisor only.  The
   condition is on the shape of the atoms, not a size; declining is always
   sound.
   [Model_value]: the variable's value in the model substituted; fails with an
   error for a variable of an uninterpreted sort (the model's name for an
   element is not a term), declines where the model has no value.
   Every step's result holds in the model and implies the existential closure;
   the steps before [Model_value] are determined by the formula (the model only
   picks among finitely many cases), so they keep the set of
   projections finite, which [Model_value] does not. *)
type qsat_projection =
  | Theory_mbp
  | Read_over_write
  | Extensionality
  | Formula_term
  | Quotient_purify
  | Quotient_purify_upto of int
  | Quotient_purify_flat
  | Model_value
[@@deriving yojson]

(* The model the QSMT frame search resumes with at the level [j'] a lemma returns to.
   [Reset] resumes with the empty model, so level [j'] proposes every earlier level's
   values afresh: the model reset (M <- nil) of Bjorner and Janota (LPAR 2015, Algorithm 1).
   [Keep_outer_levels] resumes with the latest model restricted to the variables of the
   levels below [j'], so the search stays in the subgame those values opened.  This goes
   towards the model reuse of Bocevska, Tsukada, Unno, Padon and Shoham (CAV 2026,
   Algorithm 7) but is not that procedure: one model is kept, the latest, not one per
   level, so an atom of the resumed strategy mentioning a variable of level [j'] or
   deeper has no value and is left out of that strategy; and [j'] is the level
   [backtrack_strategy] chooses (Algorithm 7 always returns two levels up, as
   [Chronological] does).  With [Deepest_own_variable], which may return below a free variable of
   the lemma, the kept values can lead the search into a cycle that adds the same lemma
   to the same frame forever.  Every lemma is implied by the win at the level it is added
   to whatever model the search resumes with, so the choice changes the search, not
   soundness.
   [Entry_model] is the model reuse of Algorithm 7: the search records, for each level,
   the whole model that level was last entered with (the model of the last satisfiable
   check one level up), and resumes at [j'] with the recorded model of [j'], uncut, so
   every atom of the resumed strategy has a value.  With [Chronological], [j' = j - 2]
   and the model is Algorithm 7's [M_{j-3}]; with a strategy that returns lower, the
   paper does not say which model to resume with, and the recorded model of the level
   returned to is the one used. *)
type model_after_lemma = Reset | Keep_outer_levels | Entry_model
[@@deriving yojson]

(** how the QSMT frame search keeps and updates its frames *)
type frames = {
  (* handle the outermost existential block by abstraction refinement instead of as one
     more level of the frame search: a candidate is proposed from the instances collected
     so far and checked by a fresh game with it fixed, so the check never carries the
     lemmas learned for other candidates.  Needs a variable at the outermost level and a
     third level below it; otherwise the frame search runs as usual *)
  forward : bool; [@default false]
  (* the model the search resumes with at the level a lemma returns to *)
  model_after_lemma : model_after_lemma; [@default Entry_model]
  update_only_atoms_j_and_before : bool; [@default false]
  update_all_frames_j_and_after : bool; [@default false]
  reuse_prev_frame : bool; [@default false]
  (* compute the strategy on the solver's partial model: a variable the model of a
     satisfiable check leaves without a value still gets a default value for the
     projection (any value satisfying the core will do there), but an atom whose sign
     would depend on such a default is left out of the next strategy instead of being
     assumed with an arbitrary sign.  Assuming fewer atoms keeps every unsat core a
     valid reason; it can cost termination, as any atom left out of the strategy does *)
  strategy_on_partial_model : bool; [@default false]
}
[@@deriving yojson]

(* Which muCLP problem MuCyc works on.  [As_converted] takes the problem as the
   front end built it (from CHC, a transition system or a muCLP file): every
   quantifier the translation wrote is still there, and the ground-query solve
   and the proof search both see it.  [Optimize] first runs the muCLP optimizer
   ([MuCLP.Optimizer], the same rewrite MuVal and MuStrat run before their
   ground solve; [optimizer] names its configuration, by default MuVal's), and
   both steps see the optimized problem.  [rounds] is how many times it runs
   in sequence, by default two as in MuVal's default task: a round decides
   inlining on its input's call graph and leaves predicates unreached and
   arguments irrelevant that the next round removes, and a transition system
   whose ground query one round leaves behind a quantified predicate can be
   closed by the second (MuStrat runs one).  The optimizer preserves the truth
   value of the query (its header states that obligation of every step), and
   MuCyc reports only that truth value, never an interpretation of the
   predicates, so the predicates it renames, merges, inlines or shortens leave
   nothing to translate back. *)
type muclp_preprocessing =
  | As_converted
  | Optimize of {
      optimizer : MuCLP.Optimizer.Config.t ext_file;
          [@default
            Common.Util.ExtFile.Filename "./config/muclp/optimizer/enable.json"]
      rounds : int; [@default 2]
    }
[@@deriving yojson]

(* What solves each recursion-free expansion under the [Solve] strategy.
   [Chc_solver]: the expansion handed whole to [pcsp_solver] (Spacer by
   default), as MuCyc has always done.  [Interpolation (methods, leaves)]: the
   expansion solved by MuCyc's own recursion-free search
   ([Interpolation.RecursionFreeChc.solve_first], the methods asked in order
   until one solves or refutes it) over the interpolation leaves, with
   [Single_refutation] top-down
   interpolation against the least solution, which also yields a
   counterexample when the expansion has no solution. *)
type expansion_solver =
  | Chc_solver
  | Interpolation of
      Interpolation.RecursionFreeChc.system_method list
      * Interpolation.Interpolant.leaf list
[@@deriving yojson]

type t = {
  frontend : Common.FrontendConfig.t; [@default Common.FrontendConfig.default]
      (** how the input is read before this backend solves it (T2 blocks,
          C nondeterministic values, the [?Omega], [ltsrel], BTOR2 witness
          and LLVM IR frontends); the driver reads it, the solver does not *)
  verbose : bool; [@default false]
  hold_z3_objects : bool; [@default false]
      (* hold every Z3 object an OCaml handle refers to until its context is
         deleted, rather than release it when the collector finalizes the
         handle, so that the identifiers Z3 gives terms, which order its
         search, do not depend on when the collector runs; see
         [Z3interface.hold_objects].  Why for MuCyc: the U-CHC refinement
         asks its questions in a long-lived pooled context, and on an input
         with a sequence-of-Booleans read the answer moved between [sat] and
         [unknown] with the collector's settings and with any allocation that
         changes when it runs, a trace message's included.  Process-wide,
         read only from the top-level configuration.  [false] (default): the
         bindings' release by the collector *)
  simplify : bool; [@default true]
  gen_lemmas_with_ai : bool; [@default false]
  gen_determ_conjs : bool; [@default false]
  muclp_preprocessing : muclp_preprocessing; [@default As_converted]
      (** whether the muCLP optimizer runs before the ground-query solve and
          the proof search; off by default *)
  ground_query_solve : MuCLP.GroundSolve.Config.t;
      [@default MuCLP.GroundSolve.Config.default]
      (** whether a ground query is decided before the proof search
          ([MuCLP.GroundSolve.run], which states the class, the budget and
          what an answer guarantees), on the muCLP as [muclp_preprocessing]
          leaves it; the default is every muCLP engine's, on.  It decides greatest and mixed
          fixpoints too, which the proof search refuses. *)
  t2_integers : Ast.IntegerReading.t; [@default Ast.IntegerReading.Mathematical]
      (** how a T2 file's integer variables and arithmetic are read
          ([-p ltssafe], [ltsnsafe], [ltsterm], [ltsnterm], [ltsbuchi],
          [ltsexbuchi], [ltsterminter]): [Mathematical] as integers with no
          wrap-around, [Bit_vector d] as bit-vectors of the width a [TYPE]
          line states and of [d.default_width] (signedness
          [d.default_signed]) where it states none; in JSON [["Bit_vector",
          {}]] for 32 bits, signed.  Read by the reader, before any solving *)
  wp_share_choice : bool; [@default true]
      (** when a transition system is converted to a muCLP, whether a choice
          whose postcondition is large keeps that postcondition shared between
          its branches instead of copying it into each branch; MuVal's field
          of the same name.  The shared form is equivalent, so it changes the
          problem this solver is given but never its answer.  Copied, a
          transition with many successive choices converts to a problem
          exponential in their number: a C program's T2 encoding with a long
          straight-line body ran out of a 6 GB memory cap in the conversion,
          and answered in 2 s shared.  [COAR_WP_SHARE_CHOICE] overrides it
          for debugging ([0] off, any other value on). *)
  wp_share_choice_min_size : int; [@default 256]
      (** the size above which a choice is shared (formula nodes of its
          postcondition); read only when [wp_share_choice] is on *)
  pcsp_solver : PCSPSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/spacer_sol.json"]
  timeout_check_valid : int; [@default 0]
  timeout_prove_each_conj : int; [@default 3]
  (* options for software model checking [PLDI'24] *)
  refinement_strategy : strategy; [@default Common.Util.config_default strategy_of_yojson {|["Refine", ["MBP", 0], ["Return", false]]|}]
  top_down_search : bool; [@default false]
      (* true: top-down proof search a la PPDP'09
         false: bottom-up proof search a la Spacer *)
  monotone_trace : bool; [@default false]
  induction : induct option; [@default None]
  (* also apply the induction rule before each counterexample computed from a
     countermodel of a clause; PLDI'24 Sec. 5.3 applies it only when a
     recursive refinement call finishes and when the trace is extended, which
     is [false].  A candidate that fails a check is dropped, so applying the
     rule more often drops candidates while the frame below is still weak *)
  induction_at_countermodels : bool; [@default true]
  (* after each refinement, frame by frame from the bottom, try to add to a
     predicate's frame the conjuncts that the frame below holds for an atom in
     the body of one of its clauses (renamed through that atom's arguments),
     each kept only when the induction rule's check passes.  A blocking
     interpolant answers only its target, so a fact the premise carries but
     the target does not ask for never reaches the successor's frame
     otherwise; Spacer's pushing moves a lemma up one level of the same
     predicate, which does not cover this *)
  premise_push : bool; [@default false]
  query_reuse : bool; [@default false]
  (* re-pose a child's query at the current level only when the child resolved
     it (returned no counterexample), as Spacer's query reuse does
     [Komuravelli et al., FMCAD 2015].  [false] re-poses it after every
     complete answer of the child, counterexample or not, which is the
     insertion point of PLDI'24 Sec. 5.3 (the end of each middle-loop
     iteration); a query whose counterexample was just found below is then
     posed again where it is reachable too *)
  query_reuse_resolved_only : bool; [@default false]
  (* under [query_reuse], end the search with a refutation when a re-posed
     query returns a counterexample.  Sound when every clause has at most one
     body atom and the thread strategy is [Or] or [Return]: a query's
     complement is then projected from the clause body and the complement of
     the parent's query alone, under the projection's contract
     ([MBP phi => exists y. phi]), so each of its states reaches a goal
     violation whatever level it is posed at; a counterexample is a set of
     reachable states.  The level at which the re-posed query is answered does
     not enter, which lets a witness longer than the current round be
     reported (IC3's re-enqueued obligations, Bradley VMCAI 2011).  Elsewhere
     the field is ignored *)
  query_reuse_refute : bool; [@default false]
  (* under [Refine (_, Return true)], accumulate the counterexamples found so
     far into the query of the first body atom only (the outer loop), as
     PLDI'24 Alg. 5 lines 10-11 do for the right premise while the left one's
     query stays the plain projection (line 14).  [false] accumulates them at
     every body atom; that only weakens a later atom's query by states already
     found reachable under the same counterexample of the earlier atoms, so
     both are sound, and they differ only on clauses with two or more body
     atoms *)
  return_accumulate_first_atom_only : bool; [@default false]
  counterexample_sharing : cshare option; [@default None]
  (* how a frame's interpolant is searched for: the methods asked in order
     until one gives an interpolant or finds that none exists.  [Leaves] asks
     the leaves of [interpolant_leaves] in order; [Spacer_blocking b] runs
     Spacer's blocking loop (with the state this module keeps between calls);
     see [Interpolation.Interpolant.binary_first] *)
  binary_interpolation_methods : Interpolation.Interpolant.binary_method list;
      [@default [ Interpolation.Interpolant.Leaves ]]
  expansion_solver : expansion_solver; [@default Chc_solver]
      (** with the [Solve] strategy, what solves each recursion-free
          expansion; [Chc_solver] is the frame search as it always was *)
  expansion_shape : Interpolation.Unwinding.Config.expansion; [@default Depth]
      (** with the [Solve] strategy, how the recursive system is unwound:
          [Depth], one copy of every predicate per level (the frame search's
          own), or [Tree], one copy per occurrence path, grown where the
          solution fails to cover *)
  report_counterexample : bool; [@default false]
      (** on a refuted expansion solved by [Interpolation], hand the caller the
          refutation's derivation and model (a predicate-constraint caller
          receives it in its [unsat] answer) *)
  interpolant_prefer_quantifier_free : bool; [@default false]
      (** [true] sets a leaf's quantified interpolant aside and takes a later
          leaf's quantifier-free one when there is one (see
          [Interpolation.Interpolant.binary_first]); [false] takes the first
          leaf's answer, as before the field existed *)
  interpolant_leaves : Interpolation.Interpolant.leaf list;
      [@default Interpolation.Interpolant.[ Spacer_chc; Qe_weakest ]]
      (* The procedures an interpolation query is asked of, in order, each
         passing the query on when it declines: [Spacer_chc] the query as two
         Horn clauses to [pcsp_solver]; [Qe_weakest] and [Qe_strongest] one side
         projected onto the vocabulary the two share by quantifier elimination
         (the weakest end eliminates what only the consequent mentions, the
         strongest what only the antecedent mentions; both are interpolants).
         [Mbp_cover n] a disjunction of at most [n] generalised model-based
         projections of the antecedent onto that vocabulary, the projection
         run with this module's shipped [projection_conditionals] and
         [projection_lets] defaults regardless of the fields below (off unless
         listed).  [Bitwuzla_bv o] Bitwuzla's own interpolant of a query over
         bit-vectors and Booleans only, from the executable [./bitwuzla],
         declining when it is absent (off unless listed).  [Yices_model_itp n]
         at most [n] rounds of model interpolation by Yices 2 ([./yices-smt2]
         or on the PATH, run as a process), for arithmetic queries including
         nonlinear ones, Z3-checked, declining when Yices is absent or a model
         value is irrational (off unless listed).  [Cvc5_itp ms] cvc5's own
         interpolant ([./cvc5] or on the PATH, run as a process, at most [ms]
         milliseconds), Z3-checked, declining when cvc5 is absent or finds
         none (off unless listed).  [Mathsat_itp ms] MathSAT 5's proof-based
         interpolant ([./mathsat], [mathsat] on the PATH, or the OptiMathSAT
         executable, run as a process, killed after [ms] milliseconds), for
         linear real and integer arithmetic with divisibility, Z3-checked,
         declining when MathSAT is absent or the query is nonlinear (off
         unless listed).
         [unsat] from the CHC solver ends the list with no interpolant.  When
         every leaf declined: no interpolant if a projection was asked for,
         otherwise the failure is reported. *)
  interpolant_post : Interpolation.Interpolant.post list; [@default []]
      (* Steps applied in order to an interpolant a leaf gave, each keeping
         it an interpolant: [Word_regroup o] replaces a group of literals on
         single bits of one argument in a clause by nothing or by an
         equality or disequality of two arguments of that sort, when the
         replacement still separates the two sides (Z3-checked, at most
         [o.max_queries] queries of [o.timeout] milliseconds per
         interpolant).  [[]] keeps the interpolant as it came. *)
  relative_induction_interpolant : int option; [@default None]
      (* Before an interpolant is asked of [interpolant_leaves] for a frame,
         ask for a lemma by relative induction (the clauses of the predicate
         with the frame below and the unknown itself in their bodies, the
         query as goal) and use it, conjoined with the current frame, when the
         clauses are shown to imply that conjunction within this many
         milliseconds.  This changes the question asked, not the procedure
         answering it, so it is a field of its own rather than a leaf.
         [None] asks the leaves only. *)
  counterexample_projections : counterexample_projection list;
      [@default [ Mbp; Model_values ]]
      (* how a counterexample's auxiliary variables are eliminated, in order;
         the first step that returns wins, and the last failure is raised when
         every step declined *)
  projection_conditionals : projection_conditionals; [@default All_paths]
  projection_lets : projection_lets; [@default Inline_lets]
  (* In the projection that refines the trace, eliminate an integer or a real variable by
     substituting a term chosen under the model (the selection of Farzan and Kincaid,
     "Linear Arithmetic Satisfiability via Strategy Improvement", IJCAI 2016) instead of
     resolving its bounds against each other.  The instance [F[t/x]] implies [exists x. F]
     and the model satisfies it, which is all a projection owes its caller, so this
     changes which under-approximation is returned, not what holds of it.  An integer
     term may carry a Euclidean quotient, which the later rules of the projection may
     decline; a variable the selection declines is projected as before. *)
  select_terms_in_projection : bool; [@default false]
  (* in the bit-vector projection, keep a literal that the slice reading of a left
     shift did not rewrite instead of renormalizing it (the distribution step always
     does so).  The prepass reads the output of the normalization, on which the
     normalization has been observed to return its input unchanged, so this saves its
     cost without, as far as observed, changing the result; the identity is not
     proved, so [false] renormalizes every such literal *)
  bv_reuse_unchanged_prepass : bool; [@default false]
  (* in the bit-vector projection, do not normalize again, at the start of a later step
     of the same projection, a literal that an earlier step returned exactly as its own
     normalization left it (kept by physical identity, within one projection; the
     memo of the normalization across projections is separate and applies to the
     rest).  The normalization has been observed to return nearly all such literals
     unchanged (not all: it is not idempotent on every literal), so this saves its
     cost and, where it is not the identity, leaves an equivalent literal in a form
     the rules may read differently; [false] normalizes every literal at every step *)
  bv_normalize_once : bool; [@default false]
  (* in the projection, when the variable about to be removed is a bit-vector variable
     with a literal x = y or x = c (y a variable, c a numeral), remove every variable
     still to be removed that has such a literal at once: compose the bindings into one
     substitution, apply it to the literals that mention them and normalize each of
     those once.  Each binding is the equivalence (exists x. x = t /\ phi) <-> phi[t/x]
     that the unit-coefficient rule applies one variable at a time, and substitution
     composes, so the literals are those of the one-at-a-time path up to the
     normalization's form; what is saved is renormalizing large literals once per
     binding.  It changes no grammar; [false] leaves every variable to the rules *)
  bv_joint_alias_in_projection : bool; [@default false]
  (* with the [MBP] counterexample strategy, project an implicant of the
     clause body at the countermodel instead of the whole body: every
     conjunct, one true disjunct, with the one-bit circuits first opened into
     Boolean connectives (Spacer projects the implicant of a rule's body at
     its model, after Z3's rewriter has opened them).  The projection then
     sees only the literals of the path the countermodel took, not the
     equalities of the branches it did not take, which the projection would
     otherwise keep or settle by the model's values; [false] projects the
     whole body *)
  mbp_implicant : bool; [@default false]
  (* with [mbp_implicant]: each literal of the implicant also has its
     conditional terms outside binders lifted by the countermodel (the
     condition, or its negation, and the taken branch), as Spacer's implicant
     sees a body whose conditional terms Z3's rewriter has lifted.  The
     projection then works on the branch the countermodel took instead of
     carrying the conditional term into the obligation; [false] keeps each
     conditional term whole *)
  mbp_implicant_lift_ite : bool; [@default false]
  (* with [mbp_implicant_lift_ite] and [mbp_implicant_slice_defs]: the
     implicant is taken with its conditional terms whole, the unused
     definitions of eliminated variables are dropped and the one-bit
     definitions opened, and only then are the conditional terms of the
     remaining literals lifted (and the slice repeated).  Lifting first
     takes the conditions of the conditional terms in every operand of a
     one-bit [or1], where opening it takes one true operand only, and keeps
     the condition of a dropped definition [y = ite c a b] although
     [exists y. y = ite c a b /\ R] is [R] whatever [c] is: the obligation
     then fixes conditions (sign bits of the previous state, say) that the
     kept literals do not need.  Still an implicant; [false] lifts while the
     implicant is taken *)
  mbp_implicant_lift_after_slice : bool; [@default false]
  (* with [mbp_implicant]: the implicant is read off the solver's partial
     assignment rather than off its completion.  Z3's SMT core gives a value
     only to the terms the satisfied formula's Boolean structure needs
     (relevancy), and the model handed to the projection fills the others
     with default values; with this field, where a disjunction has a
     disjunct that holds whatever values those others take, the implicant
     takes it, so the obligation does not depend on the default values.
     Still an implicant at the completed model, so the projection is
     unchanged in kind; [false] takes the first disjunct true at the
     completion *)
  mbp_implicant_partial : bool; [@default false]
  (* with [mbp_implicant]: each [let] variable that a literal of the
     implicant fixes to a bit-vector numeral is replaced by that numeral in
     the other literals before the projection.  Equivalent; it saves the
     projection removing every compound subterm built over such a variable
     one at a time (a one-bit [let] repeated by [concat] into a 128-bit mask
     makes 128 of them); [false] projects the literals as they are *)
  mbp_implicant_fold_lets : bool; [@default false]
  (* with [mbp_implicant]: before one-bit definitions are opened, a literal
     [y = t] is dropped when [y] is a variable the projection eliminates,
     [y] does not occur in [t] and no other literal mentions [y]; repeated
     until none is left.  [exists y. y = t /\ R] is [R] for such [y], so the
     projection is unchanged in meaning.  It keeps the definitions of
     next-state variables the obligation does not constrain from being
     opened, which would fix the current-state bits of their circuits to
     the countermodel's values (a model-based projection removes them by
     substitution instead); [false] keeps every literal *)
  mbp_implicant_slice_defs : bool; [@default false]
  enable_pvar_elim : bool; [@default true]
  check_validity : bool; [@default false]
  proof_search : proof_search; [@default Frame_search]
  (* options for relational verification [CAV'17] *)
  ask_pred_app_to_unfold : bool; [@default false]
  valid_with_smt_threshold : int option; [@default None]
  induct_threshold : int option; [@default None]
  enable_apply_threshold : bool; [@default false]
  normalize_lemma : bool; [@default false]
  check_lemma_lhs : bool; [@default false]
  fold_lemmas : bool; [@default false]
  generalise_goals_by_containment : bool; [@default true]
      (** relational search with user lemmas: for every user lemma of the
          containment shape [K(x~) => W(x~)], each hard goal with a left atom
          on [K] is also tried, after the user lemmas, as a conjecture with
          those atoms on [W] ([Problem.generalise_goals_by_containment]).
          Sound: the renamed goal implies the original once [K <= W] holds in
          the least model, and it is used only when proved.  A goal proved by
          induction on a copy [K] cannot use a lemma about the whole graph [W],
          whose conclusions are [W] atoms the induction hypothesis never
          matches; the renamed goal closes that gap.  On by default: it turned
          relational goals over copies (multiplication commutativity and an
          accumulator variant) from timeouts into answers within 8 s, and it
          adds nothing where no containment lemma exists; a false conjecture
          costs its per-conjecture budget *)
  refute_goal_first : bool; [@default true]
      (** relational search: before searching for a goal's proof, look for a
          counterexample to the goal itself by derivations of bounded height
          of its left atoms ([InductiveEntailmentSearch.counterexample_of]).
          Sound: such a model makes the goal fail in the least model.  The
          depth-first search otherwise refutes only at a leaf where every
          atom has been unfolded, which a recursive case that grows a term
          never reaches *)
  weaken_invariant_context : bool; [@default false]
      (** relational search: before Unfold and Induct, first try the sequent
          without the left atoms that carry, unchanged along their own
          recursion, a variable another left atom's recursion takes apart
          ([InductiveEntailmentSearch.weakening_candidates]); fall back to
          the full sequent when that attempt does not end in a proof.  Sound
          (left weakening): a proof of the weakened sequent is a proof of
          the full one, so it never makes an answer wrong.  Such an atom stays
          in the induction hypothesis on the whole argument while subgoals
          only hold atoms on its parts, so the hypothesis never applies.
          Tried at most once on a path from a goal's root, so the two
          attempts cost at most a weakened search plus the plain one.  It can
          lose answers: a weakened attempt that does not terminate keeps the
          full sequent from ever being tried, which happens on symmetric
          goals such as commutativity, where each left atom is a candidate
          for dropping against the other.  Off by default because, over the
          relational corpora, it lost more answers than it gained *)
  elim_read_only_arrays : bool; [@default true]
      (** relational and frame search: before preprocessing, replace in each
          clause a universally quantified array variable that occurs only
          under reads [select x i_k] by one fresh element variable per
          distinct read, with [i_k = i_l => v_k = v_l] (Ackermann's
          reduction; [ReadOnlyArrays.elim_clause]).  Exact in
          every model of the array theory.  Left in an atom argument, such an
          array makes the induction hypothesis quantify over arrays, and every
          query using it goes to the SMT solver with array quantifiers *)
  (* options for QSMT solving *)
  innermost_projection : innermost_projection; [@default Resolve]
  (* in every projection of a real variable, eliminate a variable bounded on one side
     only by dropping its bounds (the infinite test point of Loos and Weispfenning)
     instead of keeping the order atoms between them; the result is equivalent to the
     existential, where the default is a stronger under-approximation, so this changes
     which projection is returned, not soundness.  Read only when the theory is LRA *)
  lra_one_sided_rest : bool; [@default false]
  (* ask each countermodel question of a clause in one Z3 solver that holds the
     clause's constraint part at its root, the rest of the question asserted in
     a push/pop scope, as Spacer asserts a predicate's transition relation once
     in its solver; the question is the same conjunction, so [sat]/[unsat] are
     unchanged and only the model may differ.  An undecided answer is asked
     again the usual way.  [false] converts and asserts the whole question in
     every check *)
  countermodel_body_session : bool; [@default false]
  (* with [countermodel_body_session], keep the Z3 term of every conjunct of
     the rest of a question converted in a clause's session, so that a
     conjunct asked again (a frame lemma of the next trace, asked by most of
     the clause's checks) is not converted again.  Same question, asserted as
     the list of its conjuncts.  [false] converts the whole rest per check *)
  countermodel_session_memo : bool; [@default false]
  (* the simplifier inlines the [let]s of a nest in one pass, deciding each
     before its body and substituting at the leaves, instead of re-simplifying
     the whole body below every inlined [let] (quadratic on a chain of them).
     Meaning-preserving; the simplified formulas can differ in shape and fresh
     names.  On by default (the simplifier's own default for every engine).
     Process-wide, set from this value when the solver is built; see
     [Ast.Evaluator.simplify_inline_lets_once] *)
  simplify_inline_lets_once : bool; [@default true]
  (* the simplifier does not try to evaluate a bit-vector operation one of
     whose simplified arguments is a variable or another bit-vector operation
     (the attempt fails there, after walking the argument to its leaves:
     quadratic on a nested chain).  Output unchanged.  Process-wide once on,
     set when the solver is built; see
     [Ast.Evaluator.simplify_skip_settled_bv_eval].  On by default: the
     skipped attempt always fails, which COAR_CHECK_BV_EVAL_SKIP=1 checks at
     run time *)
  simplify_skip_settled_bv_eval : bool; [@default true]
  frames : frames; [@default Common.Util.config_default frames_of_yojson "{}"]
  backtrack_strategy : backtrack_strategy; [@default Deepest_any_variable]
  persistent_frames : persistent_frames option; [@default None]
  qsat_pin_bound_pairs : bool; [@default false]
      (* where the strategy of a level bounds an integer variable from below
         and from above by the same value ([x >= v] and [x <= v]), the solver
         call of that level is asked with [x := v] substituted into its main
         formula, and an unsat core it returns is extended by those two
         strategy atoms.  Both questions have the same answer, because the two
         atoms are among the asserted ones and imply [x = v]; the extended
         core is still refuted with the original main formula for the same
         reason.  Z3 (5.1.0) in unsat-core mode was seen not to answer an
         easy query of this shape in 60 s while answering the substituted one
         at once; a tracked equation [x = v] instead of the substitution did
         not help *)
  qsat_universal_quotients : bool; [@default false]
      (* an integer [div]/[rem] of the input whose operands are universally
         quantified, and whose divisor is a nonzero numeral, becomes a
         universally quantified quotient and remainder variable with its
         definition as a hypothesis ([forall q r. def => body]) instead of an
         existential one below the universal block ([exists q r. def /\ body]).
         The two are equivalent because the definition has one solution; the
         universal form adds no quantifier alternation, so the existential
         player below is not left to choose the quotient and the universal
         player's refuted moves are not generalised one residue class at a
         time.  The projection then eliminates a block's dividends before
         their quotients and remainders (an operation nested in another's
         operand before the outer one), so the quotient is substituted away
         through the dividend rather than bounded through the remainder *)
  qsat_drop_implied_quotient_pairs : bool; [@default false]
      (* integer [div]/[rem] operations introduced at one binder are not
         related pairwise by [e1 = e2 /\ n1 = n2 => d1 = d2 /\ m1 = m2] when
         either divisor is a nonzero numeral: the operations' definitions
         already imply it (they have one solution for given operands), and
         the pairs are quadratic in the number of operations (a prenexed input
         with a few hundred operations in one block got 61,779 conjuncts, and
         no solver call returned in 30 s).  Equivalent input; pairs with an
         operation of an enclosing binder are kept *)
  qsat_projections : qsat_projection list;
      [@default
        [ Theory_mbp; Read_over_write; Extensionality; Formula_term; Model_value ]]
      (* how the QSMT projection eliminates one non-Boolean variable, in order;
         the first step that returns wins *)
  ssmt_engine : ssmt_engine; [@default Cad_elimination]
      (* which exact procedure answers a stochastic problem (one with a
         [random] quantifier) over the reals.  [Cad_elimination]: bottom-up
         quantifier elimination over an exact cylindrical algebraic
         decomposition ([SsmtCad], after Lin, Su, Jiang and Unno, SAT 2026),
         for any prefix, polynomial matrices and uniform draws with
         polynomial bounds; [unknown] where it declines.
         [Generator_or_unknown] names a generator-based solver that is not
         part of this build: a problem routed to it is answered [unknown]. *)
  ssmt_report : ssmt_report; [@default Verdict]
      (* what the CAD engine ([ssmt_engine = Cad_elimination]) prints on
         stdout for a stochastic problem.  [Verdict]: [sat] when the
         satisfaction probability exceeds the threshold, [unsat] when it does
         not.  [Value]: [value,<v>] with [v] the exact probability, a
         rational [p/q] or [root(m, k, [lo, hi])] (the [k]-th real root, from
         0, of the minimal polynomial [m], isolated in [lo, hi]) followed by
         an approximate decimal; the threshold is then not used, and [unknown]
         is printed where the engine declines.  The other engines print a
         verdict either way. *)
  qfl_bounded_eval : bool; [@default false]
      (* whether MuCyc answers [-p qfl] by exact bounded evaluation
         ([BoundedEval]): the finite-horizon values V_n(s0), n = 1, 2, ...,
         of a stochastic Horn clause system, each computed exactly by the CAD
         elimination of [SsmtCad], answering [invalid] as soon as one exceeds
         the bound and [unknown] at the depth cap -- it never proves a bound.
         Off by default: it is the refutation baseline of the stochastic Horn
         clause search, not a solver of the class. *)
  qfl_bounded_eval_max_depth : int; [@default 30]
      (* the largest unfolding depth [qfl_bounded_eval] evaluates *)
  sampling_estimate : bool; [@default false]
      (* read for compatibility with configuration files; this build has no
         sampling solver, so it has no effect *)
  stochastic_horn : bool; [@default false]
      (* whether [-p qfl] is answered, by property-directed reachability for
         stochastic Horn clauses ([StochasticHornSearch]): the fragment of
         QFL whose equations are least fixpoints with values in [0, 1] and
         whose query is [P s0 <= p].  Off: MuCyc refuses [-p qfl], as it did
         before the procedure existed. *)
  stochastic_horn_max_depth : int; [@default 1000]
      (* the unfolding depth at which that procedure gives up ([unknown]); a
         true bound need not have an inductive upper bound the search finds,
         so the search is bounded by this shape count, never by a clock.  It
         only turns a run that would go on into [unknown], so it is set far
         above the depths any decided file needed: refutations on finite
         Markov chains need hundreds of unfoldings (357 and 431 on a small
         chain at two thresholds), which a bound of 30 cut off *)
  stochastic_horn_cell : stochastic_horn_cell; [@default Lazard_cell]
      (* the single-cell construction behind every projection, interpolant
         and frame comparison of that procedure.  [Lazard_cell]: the
         levelwise cell on Lazard's projection (coarser cells, fewer covering
         rounds).  [Full_cad_cell]: the cell of a full decomposition adapted
         to the implicant.  Both meet the same projection contract, so the
         answers are the same; only the cost differs. *)
  stochastic_horn_interpolant : stochastic_horn_interpolant;
      [@default Portfolio_with_mathsat_interpolant]
      (* which interpolant between a node's one-step bound and its cap is
         taken into the bound.  [Strongest_interpolant]: the one-step bound
         itself (exact finite-horizon values; an inductive bound is found
         only when those values stabilise).  [Weakest_interpolant]: the cap
         (the bound is lowered only as far as asked, the way the paper's
         worked example reaches an inductive step function).
         [Strongest_dropped_interpolant]: the one-step bound's covering with
         every literal dropped whose removal still leaves it inconsistent
         with the region above the cap, checked exactly (Spacer's literal
         dropping).  [Cvc5_interpolant], [Yices_interpolant]: cvc5's Craig
         interpolant, or Craig interpolation from Yices's model interpolants,
         each checked exactly before use; when the solver cannot answer, the
         strongest interpolant is taken.  [Farkas_interpolant]: for linear
         formulas, a Craig interpolant from Farkas certificates (the linear
         interpolation of lib/interpolation), checked exactly; otherwise, or
         when it declines, the strongest.  [Mathsat_interpolant]: MathSAT
         5's proof-based Craig interpolant (a separate program: [./mathsat],
         [mathsat] on the PATH, or the OptiMathSAT executable), checked
         exactly; MathSAT interpolates linear arithmetic only, so on a
         nonlinear pair, or when it is absent, the strongest.
         [Portfolio_interpolant]: two
         searches, one with the strongest and one with the weakest
         interpolant, alternated one unfolding depth at a time; the first
         proof or refutation is the answer.
         [Portfolio_with_mathsat_interpolant]: the same two searches and a
         third whose interpolant is MathSAT's (the strongest where MathSAT
         cannot answer), alternated in that order; every answer of every
         search is sound on its own, so the third search changes only which
         answer comes first and the time.  The default: on the stochastic
         Horn census (31 files, 3 runs each) it decided 26 files against the
         strongest leaf's 20, keeping all 20, at the cost of time on the
         strongest leaf's own fast answers (three searches share a run). *)
  stochastic_horn_portfolio_cpu_slice : float option; [@default Some 0.25]
      (* how the searches of a portfolio interpolant ([Portfolio_interpolant],
         [Portfolio_with_mathsat_interpolant]) take turns.  [None]: one whole
         unfolding depth per turn, in order, deterministic up to the external
         solvers; a depth that never finishes in one search starves the
         others, so a file the weakest search alone decides in seconds can
         go undecided because the strongest search's next depth runs out of
         time or memory first.  [Some t]: each search gives way at its next
         pause point (each refinement call, satisfiability query, CAD cell,
         projection step and factorisation) once its turn has used [t]
         seconds of CPU time, and the next turn goes to the search that has
         used the least CPU so far, so none is starved; which search answers
         first then depends on the timing.  Every answer is sound either way.
         No effect on a single-leaf interpolant.  The lower iteration
         ([stochastic_horn_lower]) is not one of the searches: it steps
         between turns, its share taken from the CPU the turns used.
         Default [Some 0.25] because the depth-per-turn schedule starves
         searches behind one long depth: on the 63-file stochastic Horn set
         (3 runs, 300 s) the sliced portfolio decided 42 files in every run
         against 37, losing none, the gains being files one search decides
         in seconds while another's depth does not finish; the price is
         sub-second files, up to about 4x slower (a fraction of a second)
         from the turns' overhead. *)
  stochastic_horn_portfolio_depth_turns : bool; [@default false]
      (* with a CPU slice, whether a turn also ends where its search
         completes an unfolding depth (a turn is then the shorter of a slice
         and a depth, and the next turn goes, as with slices, to the search
         that has used the least CPU time).  On: while depths are cheap the
         searches alternate depth by depth, so a file the second search
         decides at its second depth no longer waits for the first search's
         whole slice.  Off by default: once the reachable-point evaluation
         and the template lemmas answer most small files, the first
         (strongest) search answers the remaining sub-second ones inside its
         first slice, and ending its turns at each depth then hands time to
         the other searches first (22 sub-second files of the paper's
         portfolio: 2.0 s against 3.8 s in all).  A scheduling change: every
         answer is sound either way. *)
  stochastic_horn_linear : bool; [@default false]
      (* whether that procedure covers a formula whose polynomials are all
         linear by linear elimination (models from Z3, the model-based
         projection of linear real arithmetic) rather than by single CAD
         cells.  Both coverings are exact and denote the same existential.
         Off: measured, the linear covering returns as many disjuncts as the
         cell covering and takes longer (one solver call per disjunct). *)
  stochastic_horn_tighten : bool; [@default true]
      (* whether that procedure, before splitting a cap into a budget at a
         randomized quantifier, lowers the bound of every node of the child
         still at the trivial bound 1 to its one-step bound (exactly, from
         its children's bounds).  On: the budget goes where the true value
         can be positive instead of being spread over branches ending in
         bottom.  Off: every new node starts at 1, as in the paper's
         appendix.  Both keep the trace condition, so both are sound. *)
  stochastic_horn_tighten_calls : bool; [@default true]
      (* whether that tightening also lowers a fresh predicate application
         whose callee's bound is one constant (through chains of calls) to
         that constant.  On: a predicate whose value is 0 (Y = Y) gets no
         share of a budget.  Off: predicate applications keep their bound,
         as before.  Both keep the trace condition, so both are sound. *)
  stochastic_horn_tighten_callee_structure : bool; [@default false]
      (* whether that tightening, at a predicate application, first lowers
         the callee (once) to the minimum of its bound and the one-step bound
         of its conditionals, maxima and minima, and then gives the
         application the callee's bound composed with the arguments where
         that bound is piecewise constant.  On: a branch whose argument falls
         where the callee's body is bottom gets no share of a budget although
         the callee was refined elsewhere.  Off: as before.  Both keep the
         trace condition, so both are sound. *)
  stochastic_horn_exact_requests : bool; [@default false]
      (* what a predicate application asks of its callee after a violation.
         On: the exact projection of its whole cap onto the callee's
         arguments (the least cap over the states mapped to each argument),
         one disjunct of the cap at a time, where every eliminated variable
         is pinned by an equality with a constant coefficient or occurs
         linearly; elsewhere the single cell around the violation.  Only
         the searches whose interpolant leaf is the weakest send exact
         requests (in a portfolio, the weakest search).  Off: the
         single cell always, one callee refinement per violation.  Both
         requests are projections of the same cap that the application must
         meet, so both are sound; the exact one asks in one request what the
         cells ask piecewise.  Default off: with the budget fields of the
         paper configurations a cap is a disjunction of up to about a hundred
         pieces, most of whose eliminations decline, and the exact request
         becomes a large union whose violation checks (twenty variables and
         more) dominate the search; on the four additive-noise files it lost
         four (configuration, file) answers and gained three in one run each.
         Before those budget fields it was gain-only on the 63-file set. *)
  stochastic_horn_budget : stochastic_horn_budget; [@default Proportional_budget]
      (* the budget a randomized quantifier gives its child: the same
         fraction of every outcome's gap between its witness value and its
         bound ([Proportional_budget], the paper's default), or a level
         theta(x) with every outcome at min(bound, max(witness, theta))
         ([Water_level_budget]; where the level cannot be computed exactly,
         the proportional budget).  Both meet the paper's budget contract, so
         both are sound and terminate. *)
  stochastic_horn_lower : bool; [@default true]
      (* whether that procedure's searches are joined by the value iteration
         from below: one more Kleene iterate of the clauses per step,
         computed exactly on functions held as partitions, answering a
         refutation when the initial predicate's iterate violates the cap.
         It never proves.  On: a refutation that needs many unfoldings
         comes at the cost of one exact step per depth, not of refining the
         whole trace at every depth.  Off: the refinement searches alone.
         The iterates lie below the least model, so both are sound. *)
  stochastic_horn_partial_cells : bool; [@default false]
      (* whether the reading of a piecewise function by cells builds a
         partial decomposition (Collins and Hong 1991): a cell whose reading
         the signs of the polynomials of its own and lower variables already
         fix is not lifted over, and that reading holds on its whole
         cylinder.  Exact either way; on, a reading whose formula is decided
         by its lower variables over most of the state space builds far
         fewer cells.  Off: the full decomposition. *)
  stochastic_horn_reading_max_cells : int; [@default 1_000_000]
      (* the most cells the reading of a piecewise function by cells (a
         cylindrical decomposition of the states, in the reading of a formula
         linear in the value variable) builds before that question is left
         undecided, as an undecided satisfiability query is; 0: no bound.
         The decomposition holds every cell until the reading ends, so an
         unbounded one ends a run at its memory cap instead of its time
         limit (about 2.8 million cells within 6 GB on a planar race).  At
         one million the bound acted only on runs that no setting decides
         (memory-cap kills became time-outs or early unknowns), so it costs
         no answer measured.  Sound either way: an undecided reading only
         keeps a bound at 1 or fails a refinement. *)
  stochastic_horn_reading_coords_pairs : bool; [@default false]
      (* whether the reading by cells of a piecewise function over three or
         more state variables first chooses the first two coordinates: two
         linear forms each shared by several of its line polynomials made
         the variables, when the decomposition's estimated cost there is
         under half of that in the given coordinates; the reading is then
         done in those coordinates and its pieces mapped back.  Exact either
         way (an invertible linear map). *)
  stochastic_horn_cover_coords_pairs : bool; [@default false]
      (* whether a covering by single cells whose first two variables are
         both kept first chooses those two coordinates as
         [stochastic_horn_reading_coords_pairs] does for a reading (two linear
         forms each shared by several line polynomials, when the estimated
         decomposition cost there is under half), covers the formula in them
         and maps the covering back.  Exact either way: the change is
         invertible and mixes only kept variables. *)
  stochastic_horn_cover_coords_pairs_skip_base : bool; [@default false]
      (* with [stochastic_horn_cover_coords_pairs]: take the two forms
         whenever they exist, without estimating the decomposition in the
         given coordinates, whose projection is the expensive one exactly
         when the forms pay.  Exact either way. *)
  stochastic_horn_cover_by_models : bool; [@default false]
      (* whether the Lazard covering takes each uncovered model from Z3
         (re-checked exactly) instead of the sample points of a full
         decomposition of the uncovered part every round; the same disjuncts'
         contract, so the same set.  Falls back to the decompositions when Z3
         answers unknown. *)
  stochastic_horn_cover_by_disjuncts : bool; [@default false]
      (* whether a covering of a disjunction covers each top-level disjunct
         by its own decomposition and returns the disjunction of the
         results, instead of one decomposition adapted to the polynomials of
         every disjunct at once; the existential distributes over the
         disjunction, so the same set. *)
  stochastic_horn_cover_coords_forms : bool; [@default false]
      (* whether each covering (each disjunct's, with
         [stochastic_horn_cover_by_disjuncts]) first makes linear forms of two
         kept variables coordinates while that lowers the number of
         (polynomial, variable) incidences -- x1 + x2 when cubics depend on
         x1 and x2 only through it -- covers the transformed formula and maps
         the cells back; the change mixes only kept variables and is
         invertible, so the same set. *)
  stochastic_horn_cover_incremental : bool; [@default false]
      (* with [stochastic_horn_cover_by_models]: whether one covering asks
         its rounds of one incremental Z3 session (phi asserted once, each
         new disjunct's negation added) instead of a fresh query of phi and
         all the negations per round; a check the session cannot answer goes
         to the fresh query, and every model is re-checked exactly, so the
         same contract and the same covered set. *)
  stochastic_horn_reading_by_models : bool; [@default false]
      (* whether a reading over three or more state variables whose domain
         would be decomposed for more than 32 polynomials first covers the
         domain by Z3 models and single cells, one value per region, falling
         back to the decomposition when a region cannot be built; the same
         function either way.  With [stochastic_horn_cover_incremental] its
         queries go to one incremental session. *)
  stochastic_horn_integrate_coords_pairs : bool; [@default false]
      (* whether an integral over a draw whose density mentions only the
         drawn variable, with at least two state variables, is computed in
         the two-form coordinates the covering's choice would take (two
         linear forms shared by the integrand's line polynomials as the
         first two variables) and mapped back; the same function. *)
  stochastic_horn_integrate_linear_cells : bool; [@default false]
      (* whether an integral whose formulas and denominators are all linear
         (total degree at most one) is computed over the faces of the
         arrangement of the x-only polynomials and of the differences of the
         roots in the drawn variable, instead of a cylindrical decomposition
         of all the variables; the same function on a coarser partition.  A
         nonlinear integral, or an arrangement over the size bounds, uses the
         decomposition as before. *)
  stochastic_horn_reading_by_models_signs : bool; [@default false]
      (* with [stochastic_horn_reading_by_models]: regions are the sign
         conditions of the polynomials asked at each model instead of
         single cells; the same function. *)
  stochastic_horn_reading_by_models_min_polys : int; [@default 0]
      (* with [stochastic_horn_reading_by_models]: when positive, a reading
         over three or more variables with at least this many polynomials
         that would be decomposed in full is read by sample points first;
         0 leaves such readings to the decomposition.  The same function. *)
  stochastic_horn_coarsen_budget : int; [@default 0]
      (* when positive, the strongest interpolant is coarsened before it
         becomes a frame's bound: pairs of its disjuncts are replaced by the
         conjunction of their shared literals when that stays inconsistent
         with the region above the cap (each checked exactly, at most this
         many checks per interpolant; a failed check keeps the pair).  The
         result is still an interpolant, so the frame stays an upper bound
         below the cap. *)
  stochastic_horn_coarsen_ladder : int; [@default 0]
      (* when positive (d), each disjunct of the strongest interpolant is
         first rounded up to a constant value: its value literals are
         replaced by 0 <= tau <= k/d for the least k with the disjunct still
         contained, kept only when the rounded disjunct stays inconsistent
         with the region above the cap (each checked exactly; otherwise the
         disjunct is kept).  Disjuncts of equal rounded value can then be
         joined by [stochastic_horn_coarsen_budget].  A pointwise larger
         bound below the cap, so still an interpolant. *)
  stochastic_horn_coarsen_box_grid : int; [@default 0]
      (* with [stochastic_horn_coarsen_ladder]: when positive (g), each
         rounded disjunct's region is replaced by its box hull with bounds
         on the grid 1/g (each bound an exact refutation), when the boxed
         disjunct stays inconsistent with the region above the cap.  A
         superset below the cap, so still an interpolant. *)
  stochastic_horn_box_integrate : bool; [@default false]
      (* whether the expectation of a predicate application over draws that
         each shift one argument integrates the callee's bound in closed form
         when the bound is axis-aligned (every atom in one variable, values
         polynomials not in the shifted variable): sums of interval-overlap
         lengths, no decomposition.  The same function; otherwise the
         integral is computed by decomposition as before. *)
  stochastic_horn_query_lemma : bool; [@default false]
      (* whether the search, at each depth and once per zero set, proposes
         for the predicate the query calls the bound 0 on a zero set (first
         the polyhedral zero sets' greatest fixpoint, then the zero lemmas
         learnt so far), the query's constant cap on the query's region outside it, and
         1 elsewhere, and answers valid when the procedure's own refinement
         shows it inductive and below the query (Park induction).  Only the
         queries of the shape sup y. ite(c(y), P(y), 0) take part. *)
  stochastic_horn_query_lemma_learnt : bool; [@default false]
      (* with [stochastic_horn_query_lemma]: whether the candidate's zero part
         is taken only from the zero lemmas the search learnt by relative
         induction ([stochastic_horn_zero_induct]), generalised to a part
         closed under one step: the learnt boxes covered by grid cells, minus
         one box grown to cover every counterexample to closure (its ends
         found by bisection), or else minus the cells holding
         counterexamples one by one; only predicates of two arguments.  The
         polyhedral greatest fixpoint is then never computed.  The check is
         the same exact one-step comparison. *)
  stochastic_horn_reading_coords : bool; [@default false]
      (* whether the reading by cells of a piecewise function over two state
         variables first chooses the plane's coordinates: the variables
         swapped, or a linear form shared by several of its polynomials made
         a variable, when the decomposition's estimated cost there is under
         half of that in the given coordinates; the reading is then done in
         those coordinates and its pieces mapped back.  Exact either way: the
         change is an invertible linear map, so only the pieces' formulas
         and the cost differ. *)
  stochastic_horn_points : bool; [@default false]
      (* whether a point query is first answered, where possible, by value
         iteration on the points the clauses reach from the query's point:
         from below (rounded down) for a refutation and from above (rounded
         up, every iterate an inductive upper bound, checked exactly) for a
         proof.  It applies when every draw is a finite weighted sum at each
         point (conditions linear in the drawn variable, no application
         argument mentioning it), there is no supremum over a real, and the
         reachable points are finite and within the cap below: a finite
         Markov chain or decision process.  Undecided (declined, stalled, or
         over its budget), the procedure runs as without it.  Off: the
         procedure alone.  Both bounds are sound, so both settings are. *)
  stochastic_horn_points_max_points : int; [@default 100_000]
      (* the most reachable points that evaluation explores before it
         declines (a count, so the answer does not depend on the machine).
         The largest finite model of the probabilistic model checking
         benchmarks it decides has about 10,000 points; exploring 500,000
         before declining took up to 15 s on a problem it cannot decide,
         time the search then lacks. *)
  stochastic_horn_points_max_updates : int; [@default 50_000_000]
      (* the most point evaluations it performs before it gives up: about a
         minute of processor time at a few microseconds per evaluation *)
  stochastic_horn_points_shape_decline : bool; [@default true]
      (* whether that evaluation declines as soon as a point it reaches is an
         earlier point it came from with some counter arguments raised (an
         argument no guard of a call reads, passed on as itself plus a
         constant): then the reachable points are infinitely many, so the
         exploration would only end at [stochastic_horn_points_max_points]
         and decline there.  The answer is the same (nothing); only the time
         to reach it changes (two infinite chains of the regression set
         declined in 3.5 s and 0.7 s at the cap) *)
  stochastic_horn_template : bool; [@default true]
      (* whether the searches of that procedure, after each unfolding depth
         whose refinement succeeded, try to close the frames with a template
         lemma at a point query: a piecewise-affine upper bound over the
         states (one affine function per piece of the top case splits' cells,
         the cells cut along a shifted argument), whose coefficients come from
         a linear program over counterexamples to induction and which is
         admitted only after an exact check that it is inductive and below the
         cap.  An admitted lemma is an inductive upper bound, so it is a
         proof.  Off: the frames close only by comparison, as before.  Both
         are sound. *)
  stochastic_horn_template_max_pieces : int; [@default 32]
      (* the most pieces per cell a template lemma is tried with: the attempts
         use 1, 2, 4, ... pieces, one attempt per depth.  A chain whose value
         is concave in its counter (1 - (1 - q)^k) needs more pieces the
         closer the threshold is to the value. *)
  stochastic_horn_template_rounds : int; [@default 40]
      (* the most counterexample rounds (one exact inductiveness check and one
         linear program each) per attempt *)
  stochastic_horn_template_regions : bool; [@default false]
      (* whether those attempts' upper templates also read a draw whose body
         applies a predicate at arguments that mention the drawn variables,
         draws again or takes a supremum: the expectation at a
         counterexample is integrated exactly over the regions the body's
         conditions and the callee's pieces cut out of the draws' box (each
         linear in the drawn variables), and a supremum is read at the ends
         of its guard.  Off: such a body declines the template, as before.
         Only the proposal changes; a lemma is still admitted by the exact
         check, so both are sound. *)
  stochastic_horn_template_query_cut : bool; [@default false]
      (* whether the upper templates are cut at the query's point along a
         counter: when the cell of the query's predicate that holds the
         query's point bounds an argument on one side only, and every
         application of that predicate in the cell shifts the argument by a
         constant towards that bound (t -> t + 1 under t <= 100), the cell is
         split at the query's coordinate, the side the query cannot reach
         read as the constant 1 and the other side cut into pieces between
         the coordinate and the bound; and in a template so cut, a draw whose
         applications mix the state and the drawn values is read over regions
         too (with [stochastic_horn_template_regions]).  Off: such a cell is
         one piece (a counter bounded on one side gives no breakpoints) and
         such a draw declines the template, as before.  Only the proposal changes; a
         lemma is still admitted by the exact check, so both are sound. *)
  stochastic_horn_template_query_cut_negated : bool; [@default false]
      (* whether that query cut also reads the bound of the query's cell from
         an else branch's condition: the cell [not (c <= 0)] of
         [if c <= 0 then .. else ..] bounds the counter [c] below by 0 over
         the reals, so a run with rounds left (c -> c - 1) is cut at the
         query's [c] as a cell stated [c > 0] would be.  Off: such a cell
         has no bound for the cut and stays one piece, as before.  Only the
         proposal changes (the two parts still partition the cell exactly);
         a lemma is still admitted by the exact check, so both are sound.
         Read only with [stochastic_horn_template_query_cut]. *)
  stochastic_horn_template_query_box : bool; [@default false]
      (* whether that query cut also boxes the query's cell: every other
         argument that no application of the query's predicate moves the
         wrong way over the draws' supports (x -> x + z with z in [0, 1]
         never lowers x) is cut at the query's coordinate, the side no
         application moves towards read as the constant 1, and the reached
         side closed, also read as 1, at the nearest point beyond the
         query's coordinate at which a condition of the body compares that
         argument with a constant (x >= 1).  The affine pieces then live on
         a bounded box instead of an unbounded cell, where one affine
         function over every value of the state could not stay below the
         bound.  Off: only the counter is cut, as before.  Only the proposal
         changes (the parts still partition the cell exactly and 1 is above
         every one-step value); a lemma is still admitted by the exact
         check, so both are sound.  Read only with
         [stochastic_horn_template_query_cut]. *)
  stochastic_horn_template_sup_draws : bool; [@default false]
      (* whether those attempts' upper templates read a supremum together
         with a draw: a draw whose body takes a supremum (its conditions over
         the supremum's own variable do not cut the drawn interval; the
         supremum is read at its candidates, as above), a draw below a
         supremum, and an application below a draw whose argument mentions a
         supremum's variable but no drawn one.  Without it such a body
         declined, because a supremum's variable was taken for a drawn one.
         Needs [stochastic_horn_template_regions] (the supremum's reading).
         Only the proposal changes; a lemma is still admitted by the exact
         check, so both are sound. *)
  stochastic_horn_template_region_ends : bool; [@default false]
      (* whether those attempts' upper templates, at each counterexample to
         induction, also constrain the program at the ends of the piece of
         the one-step value the counterexample lies in (moving one
         coordinate at a time, staying in the candidate's piece), and read
         the bounds of cells and pieces from negated conditions too (the
         cells reached through else branches, which had a single piece
         because their bounds were not read).  Without it a lemma that is
         tight where that piece ends is approached by counterexamples ever
         closer to the end and never reached within the rounds.  Only the
         proposal changes; a lemma is still admitted by the exact check, so
         both are sound. *)
  stochastic_horn_template_check_exceed : bool; [@default false]
      (* whether an upper template's inductiveness check F(G) <= G asks, per
         part of the body's structure, whether the set where the one-step
         value exceeds G is empty -- a supremum's variable left free in the
         query (sup_w a > t iff some w has a > t) -- instead of building
         F(G) as a partition, which eliminates every supremum's variable
         and reads the result by a decomposition.  The same question, so
         the same candidates pass; the counterexamples returned may differ
         (another model of the same set), and so may the proposals after
         them. *)
  stochastic_horn_template_mixed : bool; [@default false]
      (* whether those attempts' upper templates read a draw over regions
         also where an application argument below it mixes a state variable
         and a drawn one (read only for a template cut at the query's point
         otherwise), and check every candidate by pieces, as a cut template
         is.  Proposals only: a candidate is admitted by the same exact
         check.  For bodies such as [P (x + z) y (c - 1)] under a draw [z],
         on which the template otherwise never makes a proposal. *)
  stochastic_horn_template_limit_ends : bool; [@default false]
      (* whether those attempts' upper templates, at each counterexample to
         induction, also constrain the program at each exclusive end of the
         counterexample's piece (an end lying in the next piece or another
         cell) by the limit of the counterexample constraint from inside
         the piece: the body read at the end with every choice -- the
         piece an application's argument lies in, a case split, a draw's
         cuts -- made from the piece's side.  Meant for a lemma that holds
         with equality at the closed end of the next piece, which
         counterexamples approach from the open side.  On an adversarial
         up-chance walk whose bound is tight at 1/4 and 3/4 it lets the
         16-piece attempt find the lemma (proved in every run, none without
         it); the 4-piece attempt by itself found the lemma in some runs
         only.  With [stochastic_horn_template_region_ends] also on, at each
         end of the piece of F(G) a counterexample lies in where the excess
         G - F(G) vanishes whatever the coefficients, the program also gets
         the excess's first derivative toward the counterexample >= 0: the
         limit the point constraints only approach (a walk whose step stops
         meeting an absorbing cell inside a piece).  Only the proposal
         changes; a lemma is still admitted by the exact check, so both are
         sound. *)
  stochastic_horn_template_work_share : int; [@default 0]
      (* the work share of template attempts, rho (0: off, no limit).  Work
         is counted deterministically, never by the clock: the cells the CAD
         library builds plus the exact satisfiability queries asked, in the
         solving domain.  With rho > 0 an attempt may start and run only
         while the attempts' total work W_t stays below
         max(work_first, W_s / rho), W_s being the rest of the run's work;
         at the first cell or query past it the attempt stops as "no
         lemma".  So at any time W_t <= max(work_first, W_s / rho) + one
         unit (one cell, or one query).  Why: on an invalid query every
         upper attempt fails (an inductive bound below the cap would prove
         the query), and on a refutation that already took most of its time
         budget the attempts' work alone moved the answer past the cap.
         Only proposals are omitted, so answers stay sound. *)
  stochastic_horn_template_work_first : int; [@default 0]
      (* A_0: the work the attempts may always use, whatever the share
         (read only when stochastic_horn_template_work_share > 0), so that
         a template that closes a query at once is not stopped by a search
         that has done little work yet *)
  stochastic_horn_template_lower : bool; [@default true]
      (* whether those attempts also look for a lower template: a
         piecewise-affine function below its one-step value everywhere
         (checked exactly), under a ranking function that bounds every chain
         of applications (checked exactly), which then lies below the least
         model and refutes the bound when it exceeds the cap at the query's
         point.  For one predicate only.  Off: template attempts only prove.
         Both are sound. *)
  stochastic_horn_lower_share : float; [@default 0.25]
      (* the lower iteration's share of the processor time
         ([stochastic_horn_lower]): it steps only while its own CPU time is
         at most this multiple of the time the refinement searches have
         used (plus a grace of a second), so they keep at least
         1 / (1 + share) of the run.  Only the time to a refutation of the
         iteration changes, never an answer: every answer of either side is
         sound on its own.  0.25 as measured when the iteration was
         introduced; a larger share serves refutations that need many cheap
         exact steps (a finite horizon of hundreds of unfoldings over one
         counter). *)
  stochastic_horn_simplify : bool; [@default true]
      (* whether that procedure rewrites each piece of a function read from a
         decomposition (a union of cells, each the sign vector of the whole
         basis) as a union of maximal cubes inside it, by dropping literals
         under exact checks.  The same sets, so no answer changes; the caps,
         budgets and queries below a randomized quantifier get smaller. *)
  stochastic_horn_localise : bool; [@default false]
      (* whether that procedure, at a randomized quantifier, reads the
         child's bound only inside the child's region -- the branch of the
         enclosing conditionals that leads there and the draws' supports --
         and as 1 outside it, before integrating.  The node's value outside
         that region is never read, so every check against a cap answers as
         before; the pieces read, their formulas and the integral's pieces
         cover only the region that matters.  Off: the bound is read over
         the whole space, as before. *)
  stochastic_horn_zero_set : bool; [@default false]
      (* whether that procedure first computes, for an affine system whose
         draws range over boxes, the sets where each predicate is 0 (the
         greatest fixpoint of "every successor stays in the set", by
         operations on unions of polyhedra), proves "0 on the set, 1
         elsewhere" with its own search, and adds the proved bound to every
         frame of the main search.  The analogue of the probability-0
         precomputation of probabilistic model checkers.  A system that is
         not affine with box draws, or whose iteration does not settle within
         30 rounds, is searched as without it. *)
  stochastic_horn_compose_calls : bool; [@default false]
      (* whether that procedure, at a randomized quantifier whose child is a
         predicate application, integrates the callee's bound composed with
         the call's arguments (read over the callee's own variables) instead
         of the application node's own bound (read over the state and every
         draw).  Both are upper bounds of the child's value; the composition
         is the tighter, by the trace condition. *)
  stochastic_horn_strategy : bool; [@default false]
      (* whether that procedure, on a system with minima (a controller's
         choice), first searches the query on the system with every minimum
         replaced by one branch per region -- the branch with the smaller
         one-step value under "0 on the zero sets, 1 elsewhere" -- and answers
         with that search's proof.  Sound for upper bounds: a minimum is at most
         each branch, so the restricted system's least model lies above the
         original's.  A refutation of the restricted system is discarded.
         Needs the zero sets (affine system with box draws); otherwise skipped. *)
  stochastic_horn_zero_step : int; [@default 0]
      (* when positive, an upper-bound query is first tried on the functions
         f_0 = "0 on the zero sets, 1 elsewhere", f_{j+1} = min(f_j, F_k(f_j))
         (at most this many steps, for each branch index k), F_k the one-step
         operator with every minimum replaced by its k-th branch: each f_j is a
         pre-fixpoint of the clauses' operator (a minimum is at most each
         branch, and f_0 is one because the zero sets are kept surely), so the
         first f_j whose initial predicate lies below the query's cap (an
         exact check) is a proof.  Needs the zero sets (affine system with box
         draws); otherwise skipped.  0 = off. *)
  stochastic_horn_budget_strict : bool; [@default false]
      (* whether that procedure, at a randomized quantifier whose integral is
         above the cap, first asks the child for 0 wherever its known lower
         bound is 0 (on the draw's support) before the proportional budget;
         a success there is a 0-valued lemma, a failure a witness. *)
  stochastic_horn_budget_strict_late : bool; [@default false]
      (* with [stochastic_horn_budget_strict]: whether, once a zero lemma
         split off around a counterexample has failed to pass to a newer
         frame, the strict budget is offered only after another budget of
         the same call has failed, instead of first.  Such lemmas are zero
         only up to their frame's depth and keep the frames apart.  Every
         budget is sound; only progress changes. *)
  stochastic_horn_budget_uniform : bool; [@default false]
      (* whether that procedure first tries the uniform budget D = C on the
         draw's support (constant along the draw, integral C), the shape of a
         piecewise-constant bound, before the proportional one. *)
  stochastic_horn_zero_generalise : bool; [@default false]
      (* whether that procedure generalises 0-obligations IC3-style: at a
         call, literals of a 0-obligation's cube are dropped while the callee
         blocks the larger obligation; after each depth, every frame's
         0-regions are grown the same way and pushed to the newer frames.
         Every change is a checked refinement; failures are discarded. *)
  stochastic_horn_strongest_uncovered : bool; [@default false]
      (* whether that procedure's strongest interpolant is the hypograph
         formula itself when it has no auxiliary variable left, instead of
         its covering by single-cell projections: the same set, so the same
         interpolant, written with the bound's own atoms. *)
  stochastic_horn_closure_uncalled : bool; [@default false]
      (* whether that procedure's frame comparison leaves out the predicates
         no body calls (the query's own), answering their bound from the
         newer frame: still an inductive bound, found one depth earlier. *)
  stochastic_horn_min_prefer : bool; [@default false]
      (* whether that procedure, at a minimum, asks first the child that met
         an earlier request in the region of the current violation (the
         other order of the same step; a minimum is symmetric). *)
  stochastic_horn_zero_induct : bool; [@default false]
      (* whether that procedure, after a call's callee blocks a request that
         the callee be 0 on a cube (the strict budget asks for such), widens
         the cube by relative induction as in IC3 -- a literal is dropped
         while the callee's one-step value is 0 on the larger cube from the
         bounds below with the larger lemma assumed of its own recursive
         calls -- and adds "0 on the cube" to every frame where it is checked,
         offering every such lemma to each new frame.  Each addition is a
         checked one-step fact, so the trace condition holds; only progress
         depends on it. *)
  stochastic_horn_zero_closed : bool; [@default false]
      (* with [stochastic_horn_zero_induct]: whether that procedure checks a
         zero lemma for closure -- from every point of its region (with the
         other closed regions of its predicate) every draw of positive
         density and every branch leads into the union or to 0 -- and adds a
         closed one to every frame unchecked (it is 0 at every depth), while a
         lemma that is not closed, met inside the strict budget's attempt,
         declines that attempt for the proportional budget (it is 0 only up
         to its frame's horizon and would keep the frames apart). *)
  stochastic_horn_budget_cap : bool; [@default false]
      (* whether that procedure first tries the budget (C / Ihi) U, the
         proportional budget with the lower bounds ignored, before the
         proportional one.  Either alternative is tried once per call; any cap
         given to a child is sound, only the progress depends on it. *)
  stochastic_horn_budget_anchor : bool; [@default false]
      (* whether that procedure, at a randomized quantifier whose child
         applies the query's predicate at arguments that do not move with the
         draw, first tries the budget that holds each such application at the
         query's cap where that cap is below 1 (composed with its arguments,
         clipped between the known lower bound and the bound) and splits the
         rest proportionally over the other outcomes; tried once per call,
         and only where it fits under the cap.  A budget like any other: its
         success is a checked refinement, its failure a witness, so both
         settings are sound.  On a cycle through the query's point the
         proportional budget hands the query's predicate a different cap at
         every depth, so the frames never agree; this one keeps them equal,
         as IC3 keeps the property in every frame. *)
  stochastic_horn_sat_attempt_work : int; [@default 0]
      (* that procedure's satisfiability queries (Z3's nlsat through
         [Cad.NraSat]) are asked as a sequence of attempts on different
         variable orders, each with a conflict budget that doubles.  A
         positive value [w] also gives attempt [k] Z3's resource limit
         [w * 2^k] and lets a sliced portfolio switch searches between
         attempts.  0 (the default): conflict budgets only, and a query is
         never interrupted.  Answers do not change (the last attempt is
         unbounded); only which order answers and when. *)
  stochastic_horn_sat_smt_work : int; [@default 0]
      (* a positive value [w]: each of those satisfiability queries without
         a resource budget of its own is first asked of Z3's SMT core (the
         [smt] tactic) within Z3's resource limit [w], before the nlsat
         attempts, and answers there only when it decides exactly (a model
         is re-checked by exact arithmetic; an exhausted limit, an unknown or
         a rejected model goes on to the attempts, the last of which is
         unbounded).  0 (the default): no such attempt.  Answers do not
         change; which step answers, its model and the time do.  Why an
         option: the SMT core answered large violation queries (thousands of
         atoms, one wide disjunction) in seconds where the nlsat attempts
         took about 50 s or did not end; it is not the default because the
         models it returns steer the search differently, which is
         unmeasured. *)
  stochastic_horn_nlsat_fixed_tactic : bool; [@default false]
      (* whether those attempts' first and last steps run the fixed tactic
         [simplify; propagate-values; qfnra-nlsat] instead of Z3's QF_NRA
         strategy, whose wall-clock limits and memory probe make the model a
         query returns depend on the machine's load and the process's
         garbage.  A repeatability option: with it (and a fixed address
         layout) a run's queries get the same models run to run.  Answers do
         not change (nlsat decides QF_NRA exactly and every model is
         re-checked); the models, and so the searches they steer, do. *)
  stochastic_horn_cancel : bool; [@default false]
      (* whether that procedure, integrating a piece whose denominator
         mentions the drawn variable, first multiplies it by the density
         and divides numerator and denominator by their greatest common
         divisor.  The quotient is the same function wherever the piece is
         defined, so the integral is the same; a piece whose denominator
         the density cancels (an inner integral 1 - 1/(4u) under the
         density 2u) is then integrated instead of refused.  Off: such a
         piece stops the search (the closure assumption as stated). *)
  stochastic_horn_lower_candidates : bool; [@default false]
      (* whether the lower iteration also tries, at every step, to prove the
         bound by Park induction on a candidate built from its last two
         iterates (stable pieces kept, unstable ones raised to 1, or to the
         threshold on a piece of the query), repaired where its exact
         one-step image exceeds it.  An answer is a checked inductive upper
         bound, so it is sound; off: the iteration only refutes. *)
  stochastic_horn_candidates_allowance_scaled : bool; [@default true]
      (* with [stochastic_horn_lower_candidates], the lower iteration's free
         processor-time allowance (beyond its share of the refinement
         searches' time): 30 s at once (off), or 1 s plus seven times the
         largest cost of one of its own steps so far (or the budget a step
         was abandoned at), at most 30 s (on).  A candidate is the iterate
         plus at most six exact one-step images, so the allowance covers one
         candidate at the measured step cost; where steps take milliseconds a
         candidate whose repair takes seconds no longer delays the searches
         (a two-step gap file: 42 s against 20 s, median of 3; four files of
         the weakest leaf about 30 s faster each).  The cost: a refutation
         the iteration reaches after many cheap steps comes later, since it
         no longer runs ahead for free (0.3-0.7 s against 1.3-3.3 s).  Which
         search answers first may change; every answer is sound either
         way. *)
  stochastic_horn_bracket : int; [@default 0]
      (* when positive, k: that procedure integrates across a boundary at an
         irrational constant root (two pieces of the integrand crossing at an
         algebraic number) by bracketing the root in a rational interval of
         width at most 2^-k and bounding the integrand there by 1 (for an
         upper bound) or 0 (for a lower bound), instead of giving up.  Sound
         (an upper bound stays above, a lower bound below, the exact
         integral), not exact: the error is at most twice the density's mass
         on the interval.  0: such a boundary stops the search. *)
  stochastic_horn_nonpoly_bound : bool; [@default false]
      (* when on, that procedure integrates a piece of the integrand with the
         drawn variable in its denominator (whose exact integral can be a
         logarithm) by an outward bound instead of giving up, when its caller
         needs one side of the integral: on a sector where the piece is
         monotone in the drawn variable, its value at the sector's end where
         it is largest (upper) or smallest (lower) times the density's mass
         there, when that end is a rational function of the other variables
         and the piece is defined there; otherwise the mass (upper) or 0
         (lower).  Sound, not exact; tried only after the exact integration
         refused.  Off: such a piece stops the search. *)
  stochastic_horn_nonpoly_split : int; [@default 1]
      (* with [stochastic_horn_nonpoly_bound], k >= 1: a sector whose two ends
         are rational functions of the other variables is cut into k parts of
         equal length in the drawn variable, each bounded at its own end, so
         the bound's error shrinks with k (the piece is monotone on each part
         as on the whole).  1: the sector is bounded whole. *)
  stochastic_horn_weakest : stochastic_horn_weakest;
      [@default Weakest_by_elimination]
      (* how that procedure computes the weakest interpolant (the leaf
         [Weakest_interpolant], and the portfolio's weakest search): the
         existential over the cap's value variable eliminated by covering it
         with single cells ([Weakest_by_covering], a decomposition per
         round), by reading the cap's lower boundary from one decomposition
         ([Weakest_by_reading]), or by linear elimination of the value
         variable where it occurs linearly ([Weakest_by_elimination]).  The
         last two fall back to the covering where they do not apply.  All
         three give the same set, so no answer changes; only the formula
         denoting it differs, and with it the time of later checks. *)
  stochastic_horn_strongest : stochastic_horn_strongest;
      [@default Strongest_by_elimination]
      (* how that procedure computes the strongest interpolant (the leaf
         [Strongest_interpolant], the strongest search of a portfolio, and
         the fallback of the external leaves), the existential over the
         hypograph's auxiliary value variables: by covering the formula with
         single cells in the space of all of them ([Strongest_by_covering]),
         or by eliminating each auxiliary that occurs linearly first and
         covering the result in the space of the arguments and the value
         alone ([Strongest_by_elimination], which falls back to the covering
         where an elimination declines).  Both give the same set, so no
         answer changes; a decomposition with one dimension per auxiliary is
         what the second avoids. *)
  stochastic_horn_print_certificate : bool; [@default false]
      (* whether that procedure, on a [valid] answer, prints on stderr the
         certificate behind it, after every verdict is printed and flushed
         on stdout: the route that proved it (a closed frame trace and its
         depth, the lower iteration's Park candidate, or a refutation of a
         lower query), then each predicate's inductive bound read as a
         partition -- its pieces, (guard, value), each also as SMT-LIB terms
         over the predicate's arguments -- and a last line
         "[stochastic-horn certificate] preds=N pieces=P
         max_pieces_per_pred=M".  The search, the verdict and stdout are the
         same either way; the reading asks satisfiability questions of its
         own, but only after the verdicts are out.  Off: nothing is printed.
         A reporting aid (how many pieces a proof's invariant has), not a
         solving option. *)
  (* The extensions of the UCHC procedure ([proof_search = Uchc_refine]) over
     its published form.  With the seven below off (the last field, [uchc_collapse], is the draft's own
     corollary rather than an extension) the procedure blocks a losing
     state by the exact complement of the level below and records a winning
     state by the exact winning condition, keeps each lemma at the level it
     was found at, and tests closure on the frames as they are; each field
     adds one generalisation or one IC3 step on top of that.  Every one of
     them keeps the answers sound; they change which inputs are answered and
     how fast.  The defaults are the procedure as shipped. *)
  uchc_constant_search : bool; [@default true]
      (* a losing state over a real parameter is blocked by an inductive
         region with constants of its own (guard alternatives and selections,
         thresholds, real directions read off the clauses), tried before the
         cube; needs [uchc_lose_cubes] *)
  uchc_relative_induction : bool; [@default true]
      (* a region blocking a premise over the clause's own predicate need
         only be disjoint from the level below with its own lemmas in it
         (Bradley's relative induction); needs [uchc_monotone_frames] *)
  uchc_monotone_frames : bool; [@default true]
      (* a lemma found at a level is added to every level below it (IC3's
         monotone frames), for the predicates without a real parameter whose
         premises are all such predicates *)
  uchc_propagation : bool; [@default true]
      (* before each closure test, every lemma whose reason still holds one
         level up is copied there (IC3's propagation) *)
  uchc_lose_cubes : bool; [@default true]
      (* a losing state is blocked by a cube around it outside the level below
         (or a region of that level's own faces over a real parameter), reused
         across states, instead of by the exact complement of the level *)
  uchc_lose_real_regions : bool; [@default true]
      (* over a real parameter, where no cube is found, the losing state is
         blocked by a region of the level's own faces; needs [uchc_lose_cubes] *)
  uchc_win_cubes : bool; [@default true]
      (* a winning state of a child is recorded by a cube (a region of the
         condition's own faces over a real parameter) inside the child's
         winning condition instead of by the exact condition *)
  uchc_select_implicant : bool; [@default false]
      (* the term selection of the UCHC procedure (witnesses from an
         over-approximation, universal values from the negated
         under-approximation) is asked of one implicant of the formula at the
         model -- the literals of every conjunct and of the first true
         disjunct -- instead of the whole formula.  Terms that keep the
         implicant true at the model keep the formula true, so the selection's
         contract is unchanged; only which terms are found, and the cost,
         differ.  Off: the selection reads every atom true at the model. *)
  uchc_select_implicant_min_atoms : int; [@default 0]
      (* with [uchc_select_implicant]: the implicant is taken only of a
         formula with more than this many atoms (counted from the formula's
         shape, before the selection); smaller formulas are read whole as
         without the field.  0: every formula. *)
  uchc_widen_exact : bool; [@default false]
      (* a bound of the cube of a blocked state is widened to the largest
         widening that keeps the cube outside the level (bisection after the
         doubling), not to the largest power of two; the cube only grows.
         Off: doubling only. *)
  uchc_pair_sums : bool; [@default false]
      (* the pairing of a blocked state's cube also tries the sum of two
         bounds of one direction ([t1 + t2 <= n1 + n2]), after the
         differences; the cube only grows.  Off: differences only. *)
  uchc_pair_one_side : bool; [@default false]
      (* in the cube of a blocked state under relative induction (or on the
         winning side), where the difference of two kept bounds cannot
         replace both, it replaces one of them and the other is kept and
         widened (the cube only grows, so it stays a region outside the
         level).  Off: only the replacement of both bounds is tried. *)
  uchc_raise_single_faces : bool; [@default false]
      (* in the inductive-region constant search, a face over one parameter
         that a point must move may also be raised to the next threshold
         (as a face over several is), the cheaper of that and dropping it
         taken; off: such a face is dropped. *)
  uchc_drop_empty_premises : bool; [@default false]
      (* before the search, a clause with an unguarded premise over a
         predicate that no clause can make non-empty (computed as the
         complement of the least set of predicates with a clause whose
         unguarded premises are all over the set) is replaced by [false];
         every level is unchanged.  Off: such clauses are kept. *)
  uchc_derived_region_facts : bool; [@default false]
      (* in the inductive-region constant search, a derived region (over a
         predicate without witnesses) also excludes the states where a
         clause's own constraint is false and the clauses [P(x) <= P(x)],
         and such a clause asks no point of the region; off: a predicate
         with a fact clause or a restating clause gets no derived region
         there (unless [uchc_lose_generalise] gives the former). *)
  uchc_threshold_halves : bool; [@default false]
      (* the thresholds the inductive-region search widens a constant to
         also hold half of each (the numerals of the clauses, their sums and
         differences); off: those values only. *)
  uchc_direction_pair_sums : bool; [@default false]
      (* the directions of the inductive-region template also hold the sum
         of every two directions read off the clauses whose supports are
         disjoint ([b_i + b_j] from [b_i] and [b_j]), when at most sixteen
         were read.  Off: only the directions read off the clauses. *)
  uchc_shifted_directions : bool; [@default false]
      (* the directions of the inductive-region template are also read
         through a premise whose arguments are shifted by the clause's own
         quantified variables ([P(x + a)] with a constraint on [a]): the
         variables are changed to the premise's arguments first, so a
         constraint [sum a <= 1] offers [sum] over [P]'s parameters and over
         the clause's.  Off: only premises whose arguments are distinct
         variables are read. *)
  uchc_clause_shifted_directions : bool; [@default true]
      (* with [uchc_shifted_directions], the shifted reading also (a) skips
         a premise's constant arguments instead of giving up on the premise
         ([P(x1 + a1, 0)] is read through [a1] alone), and (b) changes the
         variables clause-wide: a quantified variable [w] of the clause
         whose every occurrence in the premises' arguments is one same
         linear argument [t = c w + r] at one position of one predicate
         ([r] free of the clause's quantified variables) is replaced by that
         argument, so a constraint [sum a = 1] of a clause with premises
         [P(x1 + a1, x2 + a2, 0)] and [P(0, x2 + a2, x3 + a3)] offers
         [sum x] over the clause's parameters and over [P]'s, which no
         single premise gives (the printed UCHC form of a game whose move
         adds a distribution [a] to the state).  Off: each premise is read
         alone and one with a constant argument gives nothing. *)
  uchc_drop_self_instances : bool; [@default false]
      (* a clause of a predicate with a premise over the predicate itself
         loses the instances where that premise's state is the head state
         (a self-loop, such as a clause that forgets an argument, at the
         value it forgets to); every level of the least solution is
         unchanged, since such an instance derives only a state already
         derived one level lower; a predicate with a real parameter is left
         as it is (the real disequality the drop adds made the closure test
         over the reals ten times slower on a real-valued game) *)
  uchc_win_first_choice : bool; [@default false]
      (* Refine's choice of a clause at a state of a predicate whose clauses
         have no existential witness tries first a clause already known to
         win there: one whose under-approximation at the level holds at the
         state, or, for a clause without universal variables, one whose
         constraint holds and each of whose active premises' states lies in
         the under-approximation of the level below.  Only the order of the
         choices changes (the procedure leaves the clause free; a known
         winning clause is one of its choices), so every answer and every
         level are those of the procedure.  Off: the clause is the first one
         true at the model of the over-approximations, which in a game can
         be a move into a far region whose win the search then builds anew
         although another move's successor was already won (a counter game
         spent most of its refinement under such choices) *)
  uchc_win_first_moves_only : bool; [@default false]
      (* with [uchc_win_first_choice], the known-winning clause is tried first
         only at a predicate naming a disjunction under a universal (the
         existential player's choice of move after the universal player's);
         at any other predicate the clause is the model's, as without the
         order.  Why: at a termination problem's own state predicates the
         order took the clause whose successor already won and so never
         refined the alternative that loses, whose lemma the closure test
         needed; three satisfiable termination inputs answered within a
         second without the order went on deepening with it *)
  uchc_flat_disjunction_naming : bool; [@default false]
      (* a disjunction under a universal with predicate occurrences in two or
         more of its alternatives is named by one fresh predicate with one
         defining clause per alternative, instead of one fresh predicate per
         binary [\/] node of the formula as parsed.  Both translations have
         the same least solution; they differ in derivation height: a nested
         chain of [n] binary names puts up to [n - 1] extra levels between a
         state and its successors, so a game whose move is a choice among
         [n] alternatives needs about [n] levels per move instead of two, and
         a refutation whose height is finite in moves is pushed out of reach
         of the deepening (a three-counter game with sixteen alternatives
         per move was still losing at depth 115 of 300 s) *)
  uchc_clause_atom_faces : bool; [@default false]
      (* a losing state's region over a real parameter starts from the
         literals the clauses offer that hold at the state (atoms of the
         predicate's own constraints, and [x_k = c] for a premise argument
         that is a constant there), before the projection of the level adds
         its faces; the deletion then keeps whichever stay needed *)
  uchc_lose_generalise : bool; [@default false]
      (* over a real parameter, a losing state's region from the projection
         of the level below is generalised by dropping literals while the
         lemmas it induces stay inductive relative to the level-free lemmas;
         when that succeeds they are added at every level (inductive
         generalisation, Bradley, VMCAI 2011); needs [uchc_lose_cubes], and
         [uchc_constant_search] takes precedence when on *)
  uchc_lose_generalise_ints : bool; [@default false]
      (* the inductive generalisation of [uchc_lose_generalise], applied to
         the cube that blocks a losing state of a predicate without a real
         parameter: literals are dropped from the cube while the lemmas the
         region induces over every premise into its predicate stay inductive
         relative to the level-free lemmas, and when the region (with those
         lemmas) is inductive they are added at every level.  A loop that never
         leaves a region, such as [x = y /\ y >= 1] for [y := y + 1; x := x
         + 1], is otherwise blocked one level at a time by cubes pinned to the
         states the level below had blocked.  Off: the cube is kept as found
         and blocks at its level *)
  uchc_family_model_selections : int; [@default 0]
      (* when positive: the family of a region (the lemmas
         [~(g /\ r(t))] it induces over every premise into its predicate)
         also takes, for a premise whose guard or arguments mention the
         clause's universal variables, up to this many instances whose terms
         are selected from a model of [g /\ r(t)] (for a premise of the
         region's own predicate, at a state inside the region), each model
         asked outside the instances already taken.  The instances read off
         the guard alone need an equality, or a real variable whose range does
         not depend on the state; an integer successor that a transition only
         bounds by the state ([a' > 3 /\ a' - 3 <= a]) gets none, so a
         recurrent region whose successors are chosen that way has no family
         lemma over its own predicate and is never generalised beyond the
         level it was found at.  Any terms are valid instances, so this
         changes which lemmas are tried, never what one states.  Within one
         lose-region generalisation the selections of a premise are read
         once and reused for every region its deletion loop asks (read anew
         each time, they cost most of a run's time on a large termination
         input), and a premise that gave no instance in 3 consecutive
         generalisations is skipped in the next ones, for a span that doubles
         with each further miss (most premises never reach the region, and
         asking each again at every generalisation was most of the field's
         questions).  Each such question is bounded by 1 s, and the
         instances are read in the lose-region generalisation only, not in
         the template search for an inductive region.  0: off *)
  uchc_blame_alternatives : bool; [@default false]
      (* when a premise loses at a universal choice and its region did not
         generalise to every level, the same pair is asked again for another
         universal choice that keeps every premise lost so far out of the
         region it lost in, and a premise that loses there is blocked too
         (both blocks are valid, each holding at the pair).  A clause whose
         universal ranges over the successors of a nondeterministic choice
         otherwise blames, at every level, the successor that needs the most
         steps to terminate (a counter set to an unbounded value), and never
         the one that does not terminate, whose region alone could close *)
  uchc_blame_dig_reuse : bool; [@default false]
      (* with [uchc_blame_alternatives]: a premise met under an alternative
         choice is refined digging (its frames read with only their
         level-free lemmas and the lemmas added since the dig began); a state
         dug again within the same depth reads from where its first dig of
         that depth began, so the lemmas that dig found are read and the
         state is not searched anew from the level-free frame.  Without it
         one state was dug many times in one depth (a termination input:
         1,248 digs of 130 states), each a full re-search below it.  Any
         frame reading that keeps the level-free lemmas is one the loop may
         make, so only which valid blocks are added changes *)
  uchc_blame_alternative_backoff : bool; [@default false]
      (* with [uchc_blame_alternatives]: an alternative is asked at a clause
         only while alternatives pay.  An opportunity at the clause is a miss
         when no region has been generalised to every level by a blame since
         the clause's previous opportunity; after 3 consecutive misses the
         next 2^(m-3) opportunities (at most 32) after the m-th miss are
         skipped, and a generalisation since ends the skip.  The
         alternatives are there to find a premise whose region generalises
         (one that never terminates); where none is found they only multiply
         the blocks of regions the level bounds (a termination input: 2 to 4
         times the regions per depth, each generalisation attempt costing
         seconds).  Only which valid blocks are added changes *)
  uchc_blame_alternative_recurrent : bool; [@default false]
      (* with [uchc_blame_alternatives]: an alternative is asked only for a
         premise that the same clause also blamed, in a region not
         generalised to every level, at the level below (never at level 0).
         A blame that recurs from level to level is the shape the
         alternatives are for: a counter some universal choice sets to any
         value, blamed at [x >= j + 1] at every level [j].  Without it the
         alternatives also fired at level 0, where every premise loses at
         once (a termination input: more than 20,000 alternatives at depths
         up to 5).  Only which valid blocks are added changes *)
  uchc_blame_alternative_new_only : bool; [@default false]
      (* with [uchc_blame_alternatives]: under an alternative, a block equal
         to a lemma the clause's frame at that level already holds is not
         added again and asks no further alternative (the pair is already
         blocked, so such a block is no new blame).  Without it the same
         block was added thousands of times at one pair (a termination
         input: 23,263 blocks, 37 distinct), and every later query read each
         copy.  Skipping a block that is already a lemma changes no frame *)
  uchc_blame_no_dig_at_zero : bool; [@default false]
      (* with [uchc_blame_alternatives]: a premise met under an alternative
         at level 0 is refined reading its whole frame, not digging.  The
         level below 0 is empty, so each lemma of a level-0 frame is a block
         of a premise lost in the whole space, the block a dig would find
         again; the answer does not depend on the frame read, and a dig at
         level 0 only re-added those blocks one choice at a time (a
         termination input: 698 of 752 digs at level 0, the same 37 blocks
         added 23,263 times) *)
  uchc_blame_alternative_once : bool; [@default false]
      (* with [uchc_blame_alternatives]: within one depth, an alternative is
         asked at most once at a given state, level and clause.  Its blocks
         stay in the frames, so asking again there (after another witness
         was chosen at the same state) met the same blames again: on three
         termination inputs the alternatives repeated at the same state and
         clause 7 to 50 times on average (20,776 alternatives at 410 such
         places on one), against at most 1.4 on the inputs they gain *)
  uchc_blame_alternative_private : bool; [@default false]
      (* with [uchc_blame_alternatives]: the refinement outside every
         alternative reads the frames without the lemmas, other than
         level-free ones, that an alternative added.  Those blocks cut the
         chain the search outside them digs at low levels one level above the
         region that generalises (a termination input: a diagonal region at
         depth 34 without alternatives, threshold regions only and depth 39
         with them); the region of a premise lost outside every
         alternative is also searched against those frames *)
  uchc_blame_alternative_sibling_once : bool; [@default false]
      (* with [uchc_blame_alternatives]: within one depth, an alternative is
         asked at most once for a given state and level of a predicate, a
         premise predicate and the region that premise lost in, whatever the
         clause of the predicate that asks it.  The clauses of one predicate
         (one per combination of a transition's cases) each blamed the same
         region at the same state for themselves and asked the same
         alternative clause after clause (a termination input: a loop
         predicate of 64 clauses, more than 14,000 alternatives at level 0
         over 15 distinct depth-and-state pairs).  Keyed by the region and
         not only the state, an alternative after a different blame at the
         same state is still asked.  Only which valid blocks are added
         changes *)
  uchc_blame_alternative_cost_share : float; [@default 0.]
      (* with [uchc_blame_alternatives], when positive ([rho]): an
         alternative is asked only while the processor time spent under
         alternatives (their universal choices, and the refinements, blocks
         and lose-region generalisations of the premises met under them) is
         at most [rho] times the time spent outside them, so they take at
         most a share [rho / (1 + rho)] of the run, up to the cost of the
         last one admitted.  Their count does not separate the inputs they
         gain from those they lose; their total cost does: seconds to a
         minute before the region that closes on the gains, against 80-97 %
         of a 300 s run on the losses (a generalisation of seconds each, or
         thousands of alternatives).  Only which valid blocks are added
         changes.  0: off *)
  uchc_blame_alternative_cost_grace : float; [@default 0.]
      (* with [uchc_blame_alternative_cost_share]: processor seconds of
         alternatives admitted before the share applies (an alternative is
         asked while their time is at most this grace plus [rho] times the
         time outside them).  A gain can need almost all of its first
         seconds in alternatives (a termination input: 18 alternatives,
         about 90 % of a 30 s run, before the region that closes); under the
         share alone it was cut off and the search below ran out of memory *)
  uchc_blame_preference : bool; [@default false]
      (* the aim of [uchc_blame_alternatives] without its second blocks: for
         each clause, the last two regions a premise lost in without the region
         generalising to every level are kept, and the inner loop's universal
         choice is first asked outside them, then anywhere.  Any choice the
         solver may return is a valid one to refine, so only which valid
         blocks are added changes; a [Win] is still answered only when no
         choice at all is left.  At most one more query per inner round *)
  uchc_blame_preference_drop_on_win : bool; [@default false]
      (* with [uchc_blame_preference]: a clause's kept regions are forgotten
         as soon as a choice taken from the preferred query wins (every
         premise holds), so later choices are asked anywhere until a premise
         loses again.  Without it, where the choices outside the blamed
         regions all win, the inner loop enumerates them one winning cube per
         choice and never returns to the losing ones the refutation needs (a
         termination file: more than a thousand single-state cubes at one
         level).  Only which valid blocks are added changes *)
  uchc_constant_search_memo : bool; [@default false]
      (* the inductive-region constant search of a predicate stops when it
         reaches a constant vector that a failed search of the same predicate
         passed through while the predicate's level-free lemmas were the same:
         from the same vector and the same lemmas the iteration repeats, up to
         the models the solver returns.  Skipping a search never makes an
         answer wrong (the search only adds lemmas it has validated); it bounds
         the searches a lost game repeats where no inductive region exists *)
  uchc_constant_search_fail_cap : int; [@default 0]
      (* when positive: once that many constant searches of a predicate have
         failed while the level-free lemmas stayed the same, its further
         searches are skipped until a level-free lemma is added.  In a lost
         game no inductive region exists and every search fails, each from a
         different start; a new level-free lemma is what can make a later
         search succeed where an earlier one failed.  Skipping is sound: the
         search only adds lemmas it has validated.  0: no cap *)
  uchc_constant_search_won_prune : bool; [@default true]
      (* the inductive-region constant search of a predicate stops at the
         first round whose region contains a state at which a refinement of
         the same predicate has answered Win.  Exact for the search: its
         regions only grow from round to round, and a region it returns
         contains no state of any level, while a Win puts its state in a
         level, so such a search could not succeed.  Aimed at lost games,
         where no inductive region exists and the searches otherwise run to
         their last round.  On by default: stopping a search that could not
         succeed changes no region the procedure adds, only how long a lost
         search runs *)
  uchc_level_free_closure : bool; [@default false]
      (* after a depth that did not refute, the frontier lemmas are pushed
         jointly to every level (Houdini over the lemmas whose reason a region
         outside a predicate's level-free frame gives), and when the goal's
         frame by the level-free lemmas alone is empty the system is answered
         satisfiable, the level-free frames being the solution: each of their
         lemmas is valid relative to them.  A predicate whose levels grow
         forever (a terminating counter the frames bound by the level) then
         no longer keeps every level from closing *)
  uchc_level_free_closure_isolated : bool; [@default false]
      (* with [uchc_level_free_closure]: the closure test and its joint push
         ask their questions in a pooled solver context of their own, draw the
         fresh names of their clause parts from a replay of their own, and
         create no frame, so that a test that neither answers nor adds a lemma
         leaves the search exactly as it found it.  Off: the questions go to
         the pooled context, whose models for every later question of the
         refinement then come from another state, and the global name
         counter moves; on one termination input that alone sent the
         refinement down a path whose levels never closed (it closed at depth
         10 without the test, and was still deepening at depth 225 with it).
         The test asks the same questions; only the context answering them
         differs *)
  uchc_level_free_closure_test_only : bool; [@default false]
      (* with [uchc_level_free_closure] (and [uchc_lose_generalise] off): the
         joint push's surviving lemmas are held aside, the closure test reads
         the goal's level-free part with them conjoined, and they are added to
         the frames only when the test answers; a test that does not answer
         then leaves every frame as it found it.  Sound because the joint
         push's survivors are valid at every level whether or not they are
         added (their joint inductiveness uses only the level-free lemmas and
         themselves).  Off: they are added at every level after every depth
         that did not refute, which changes the frames the refinement reads
         even when the closure never answers: on a termination input whose
         plain closure answered at depth 5 in 1 s, the added lemmas sent the
         search to depth 8 and 36-55 s.  Not a replacement for committing:
         on another termination input the committed lemmas are what lets
         refinement reach a goal part the closure then finds empty (answered
         in 1 s in every run with them, in no run of 300 s without) *)
  uchc_ite_witness_defs : bool; [@default false]
      (* a clause's existential variable is also removed by the one-point rule
         when a conjunct of its constraint is a formula-valued [ite] each of
         whose branches defines it ([y := ite(b, t_A, t_B)], the conjunct kept);
         exact, it changes only how many witnesses the frames quantify *)
  uchc_closure_shared_witness : bool; [@default false]
      (* the closure test first asks, clause by clause and with the clause's
         witnesses shared between the two levels, whether [O(p, j, c)] implies
         [O(p, j-1, c)]: a sufficient condition for [Over(p, j) => Over(p,
         j-1)], quantifier-free when the lower frame has no variables of its
         own; the alternating query is asked only when it fails *)
  uchc_clause_atom_terms : bool; [@default false]
      (* a losing state's cube over integer parameters is also offered
         bounds, at the state's values, on the terms [a - b] of the
         comparisons in the predicate's own clauses that relate two or more
         of its parameters (a sum of coordinate differences in a game's
         guard), kept by the deletion where they are the most general *)
  uchc_region_one_pass : bool; [@default false]
      (* the deletion of a losing state's region over a real parameter makes
         one pass when its test is monotone (no relative induction, no
         counterexamples to generalisation), where it made two to six; the
         region is the same, but the search differs (probably through the
         pooled solver's history, which the questions not asked change), and
         on Cinderella games under single runs it did not answer more *)
  uchc_ctg : bool; [@default false]
      (* while a losing state's region over a real parameter is shrunk by
         deleting literals, a point of the level below that stops a deletion
         is refined at that level (at most three per region, not within such
         a refinement); when it loses, the deletion is asked again against the
         level it strengthened (counterexamples to generalisation, Hassan,
         Bradley and Somenzi, FMCAD 2013) *)
  uchc_collect_direct_contexts : bool; [@default true]
      (* the procedure's satisfiability checks that make a Z3 context of
         their own (QSAT's rounds in the closure test) first force a full
         collection when the process's native memory has grown by 128 MB
         since the last one, so that the contexts dropped by earlier checks
         are released, and then return the freed C heap pages to the system
         (glibc's malloc_trim); no answer changes, only memory and collection
         time.  On by default: a memory mechanism, not a step of the
         procedure *)
  uchc_unfold_domain_split : int; [@default 0]
      (* in the unfolding into plain Horn clauses (the [Uchc_bounded_unfolding]
         search and [uchc_collapse]), a clause whose guarded premises
         [dom => q(u)] have at most this many distinct domains is split into
         one clause per assignment of truth values to them, instead of naming
         each guarded premise by a fresh predicate; exact either way, it
         changes only the plain system the CHC solver is given.  0: always
         the fresh predicates *)
  uchc_collapse : bool; [@default false]
      (* an input in the bounded fragment (every body universal ranges over
         the finitely many values equations of its guard define) is first
         decided by unfolding it into plain Horn clauses and solving them with
         [pcsp_solver] (the draft's corollary on a bounded Safe player, after
         Faella and Parlato, AAAI 2023); its satisfiable or unsatisfiable
         answer is the input's, and anything else leaves the refinement to
         run as without the field *)
  uchc_rank_refute : bool; [@default false]
      (* once, after the round at depth [uchc_rank_refute_depth] did not
         refute the goal, look for a refutation of unbounded height: a region
         of each recursive predicate with a lexicographic ranking function
         that decreases along every premise the safety player can make
         active (affine templates, counterexample-guided search, at most 60 s),
         and answer unsatisfiable when the certificate checks.  Sound for the
         standard structure only (the rank's well-foundedness is the standard
         integers'), and a different method from the refinement's finite
         unfoldings, which cannot refute a goal whose premise states need
         derivations of unbounded height.  Off: no such attempt. *)
  uchc_rank_refute_depth : int; [@default 8]
      (* the depth after which [uchc_rank_refute]'s single attempt is made *)
  uchc_rank_templates : int list list; [@default []]
      (* the templates [uchc_rank_refute] tries, in order, each
         [[d; m; r]] or [[d; m; r; e]]: [d] rank components, [m] affine lower
         bounds per component, a region of [r] affine inequalities and [e]
         affine equations (absent: none).  An equation is the pair of
         inequalities with opposite coefficients, so [e] only shares
         coefficients that [r] could find too; a region that fixes a
         coordinate the run never writes, or ties a coordinate to a prophecy
         of its final value, is a conjunction of equations, which one
         inequality cannot express.  Every template is sound (the certificate
         is checked whatever its shape); a larger one only costs search time.
         Empty: the built-in list, ten templates with at most one inequality
         and no equation. *)
  uchc_rank_coeff_ladder : int list; [@default []]
      (* the coefficient boxes [-b, b] [uchc_rank_refute] searches, in
         order, per template: each box has its own round cap, and the
         constraints learned from counterexamples are kept from one box to
         the next (each holds of every certificate, whatever its box), so a
         ladder ending in 16 can find whatever the single box finds, in
         another order of candidates.  A box whose question has no candidate
         or whose rounds are spent passes to the next.  Empty: the one box
         [-16, 16].  Not part of the refinement procedure: an order of the
         ranked search's candidates only, the answer resting on the same
         re-check *)
  uchc_rank_check_certificate : bool; [@default false]
      (* a certificate [uchc_rank_refute] found is checked again by a
         separate construction of its conditions from the certificate alone
         (regions and lower bounds, the unfolding's universals kept as
         quantifiers, each negated condition asked of a fresh solver
         context); a condition found invalid refuses the certificate.  One
         stderr line per condition and a summary ([rank-cert-check]) *)
  uchc_pfwn_translation : bool; [@default false]
      (* under [Uchc_refine], a predicate constraint problem read from a
         clause file (functional and well-founded unknowns allowed) is
         translated into a universally quantified Horn system whose goal is in
         its least solution only if the problem is unsatisfiable (the refuter
         picks clause instances, the solution picks functional values, head
         disjuncts and atoms' truth, and a well-founded unknown becomes a rank
         the solution must lower; [PfwnUchc]); an unsatisfiable answer of that
         system is the problem's, any other answer is [unknown].  Off: such a
         problem is refused, since the procedure reads SMT-LIB assertions *)
  uchc_pfwn_projection : bool; [@default true]
      (* with [uchc_pfwn_translation]: a well-founded unknown whose atoms all
         relate the same function of the state to something becomes a rank
         argument of the carrier; off, well-founded atoms only contribute
         their irreflexivity *)
  uchc_pfwn_split_bools : bool; [@default false]
      (* with [uchc_pfwn_translation]: one carrier predicate per valuation of
         the carrier's Boolean parameters (an exact renaming), so that the
         ranked refutation's affine regions and bounds may differ between
         control locations *)
  uchc_pfwn_max_instances : int; [@default 256]
      (* with [uchc_pfwn_translation]: at most this many refuter instances per
         clause; fewer instances only weaken the refuter, so a cut is sound *)
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  Or_error.(
    PCSPSolver.Config.load_ext_file cfg.pcsp_solver >>= fun pcsp_solver ->
    (match cfg.muclp_preprocessing with
    | As_converted -> Ok As_converted
    | Optimize { optimizer; rounds } ->
        MuCLP.Optimizer.Config.load_ext_file optimizer >>= fun optimizer ->
        Ok (Optimize { optimizer; rounds }))
    >>= fun muclp_preprocessing ->
    Ok { cfg with pcsp_solver; muclp_preprocessing })

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "MuCyc"
  let instantiate = instantiate_ext_files
end)
