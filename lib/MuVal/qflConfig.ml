(* The quantitative solver's own configuration: the fields read only by
   [QflSolver] (validity checking for Quantitative Fixpoint Logic, the
   supermartingale and distribution-bound syntheses), nested in MuVal's record
   as its [qfl] member.  The muCLP solver reads none of them; the fields both
   solvers read (tracing, the answer's format, the two constraint solvers) stay
   in MuVal's record. *)

type sm_kind =
  | SSM (* Streett supermartingale (SSM) *)
  | GSSM (* generalized Streett supermartingale (GSSM) *)
  | LexGSSM (* lexicographic GSSM (LexGSSM) *)
  | PMSM (* progress-measure supermartingale (PMSM) *)
  | LexPMSM (* lexicographic PMSM (LexPMSM) *)
[@@deriving yojson]

(* The quantitative solver's Pareto cache: the invariants found for earlier
   postconditions are kept, and once [threshold] queries have been checked, the invariant for
   a new postcondition is first sought from them -- with weight templates of
   [num_conds] conditions of degree [cond_degree], and a reward fixed at zero
   with [zero_reward] -- by the dual PCSP solver within [timeout] milliseconds
   (unbounded with [None]); if that does not settle it, the problem without the
   cache is solved as a backup. *)
type pareto_cache =
  | No_cache
  | Cache_after of {
      threshold : int; [@default 2]
      timeout : int option; [@default None]
      num_conds : int; [@default 4]
      cond_degree : int; [@default 1]
      zero_reward : bool; [@default false]
    }
[@@deriving yojson]

(** a quantitative template's shape: [num_conds] conditions of degree
    [cond_degree] over terms of degree [term_degree], the input's own
    if-then-else structure kept with [use_orig_ite] *)
type quant_template = {
  num_conds : int; [@default 1]
  use_orig_ite : bool; [@default false]
  cond_degree : int; [@default 1]
  term_degree : int; [@default 1]
  annot_branches_follow_ite : bool; [@default false]
      (** with [use_orig_ite], the branch an annotation's condition selects
          also follows the input's if-then-else structure; off, it is one
          affine template *)
  cond_branches_follow_ite : bool; [@default true]
      (** with [use_orig_ite], the branch each of the [num_conds] template
          conditions selects follows the input's if-then-else structure; off,
          it is one affine template *)
  fix_exit_leaves : bool; [@default false]
      (** with [use_orig_ite], a leaf of the input's if-then-else structure
          that applies none of the system's functions (a loop's exit value,
          the post) is kept as that term instead of an affine template.
          There the body's value is the leaf itself, so the leaf is the
          tightest value a pre- or post-fixpoint can take: the template loses
          no certificate whose exit pieces are tight, and the remaining
          unknowns enter the obligations linearly when [num_conds] is 0 (the
          fixed-partition template of Batz et al., TACAS 2023,
          doi:10.1007/978-3-031-30820-8_25).  Read by the pre- and
          post-fixpoint templates; the ranking template ignores it.  Off,
          every leaf is templated. *)
  lift_arith_ites : bool; [@default true]
      (** with [use_orig_ite], an if-then-else that is an operand of real
          arithmetic and whose condition is over the arguments is first
          lifted above it ([w * (if c then a else b)] becomes [if c then w * a
          else w * b], an exact rewrite), so the template splits on [c] as
          on a top-level condition.  Off, such a conditional is inside one
          leaf, and a certificate that differs on the two sides of [c] is not
          in the template (an input whose step multiplies a probability by a
          mode test had none) *)
}
[@@deriving yojson]

(** the under-approximation template's degrees *)
type underapprox = {
  cond_degree : int option; [@default Some 1]
  term_degree : int option; [@default None]
}
[@@deriving yojson]

(** the non-negativity asked of a lexicographic component (read by the
    lexicographic progress-measure supermartingale only).  [Strong]: every
    component is non-negative at every state of the invariant, the
    definition of Kura and Unno, PLDI 2026 (Definition 5.9).  [Lazy_mclc]:
    the lazy lower bounds of Takisaka, Zhang, Wang and Liu, CAV 2024
    (doi:10.1007/978-3-031-65633-0_19), in their LP-friendly subclass MCLC
    (Definition 6.1): a component is asked to be non-negative only at the
    states of the function it ranks, and each function still to be ranked
    later either keeps it non-negative or never increases it on any
    successor (a worst-case condition, not one in expectation).  Proved
    sound for almost-sure termination of linear programs (their Theorem
    5.4) and, by Takisaka, Qing and Zhang's arXiv 2607.17798 (Theorem 6.11),
    for the parity condition of a program MDP; a QFL system that is not the
    parity question of a program MDP is outside both theorems, which is why
    this is not the default. *)
type nonneg = Strong | Lazy_mclc [@@deriving yojson]

(** how each solve of the LexPMSM synthesis finds its invariant.  [Joint]:
    invariant and ranking coefficients are unknowns of one problem (Appendix
    E.1 of the PLDI 2026 hierarchy paper); the invariant stands in the
    premise of every ranking entailment, so the problem is bilinear, and
    showing it has no solution is slow (a measured system: 53 s, against
    0.17 s with the invariant fixed).  [Reuse_then_joint]: the solve first
    fixes the invariant to the one the last successful solve of the run
    found, which makes the problem linear, and on failure runs the joint
    problem; the same certificates, found sooner when the old invariant
    serves.  [Reuse_only]: the failure of the fixed-invariant problem is the
    solve's answer whenever an earlier invariant exists; faster on failing
    solves, and incomplete relative to [Joint] (a certificate needing a new
    invariant is missed).  [True_then_joint]: as [Reuse_then_joint], and a
    solve before any invariant has been found first fixes every invariant
    to [true] (the template with all coefficients zero), which also makes
    that problem linear; the same certificates as [Joint], since a failure
    of the fixed attempt always falls back to the joint problem.
    [Separate_then_joint]: as [Reuse_then_joint], and before any invariant
    has been found the invariants computed in a separate first step (the
    reachable-state boxes and [separate_inv_rounds] template solves) are
    fixed; the same certificates as [Joint] by the same fallback. *)
type inv_search =
  | Joint
  | Reuse_then_joint
  | Reuse_only
  | True_then_joint
  | Separate_then_joint
[@@deriving yojson]

(** how the template invariant solves of [Separate_then_joint]'s first step
    state consecution.  [General]: as an entailment with the template in the
    premise (bilinear: an unknown coefficient times a multiplier).
    [Unit_multiplier_then_general]: first with the template's premise
    multiplier fixed to 1 (the template's value does not decrease along a
    step; Colón, Sankaranarayanan and Sipma, CAV 2003), which is linear and
    implies the general condition, then, if that has no model, the general
    problem; the same invariants are found or more, never an unsound one. *)
type consecution = General | Unit_multiplier_then_general [@@deriving yojson]

(** the abstract domain of the reachable-state analysis that the separate
    first step of [Separate_then_joint] runs.  [Boxes]: an interval per real
    argument ([QflReachInv]; a function with a non-real argument gets
    nothing).  [Polyhedra]: a convex polyhedron over the integer and real
    arguments ([QflReachPoly], Apron's PolKa domain, widening with the
    body's guards as thresholds, then descending rounds), which keeps
    relations between arguments that a box loses.  [Boxes_and_polyhedra]:
    both, conjoined.  Whatever the domain, a result is used only after Z3 has
    proved it contains the query's points and is closed under the equations,
    so the choice changes which invariant is found, never its soundness. *)
type sep_domain = Boxes | Polyhedra | Boxes_and_polyhedra [@@deriving yojson]

(** how many equations one round of the LexPMSM synthesis asks to make
    strictly decreasing.  Each round gives every equation still to be ranked a
    weight [eps] in [0, 1] and eliminates those whose weight is positive.
    [One]: the weights sum to at least 1 (the PLDI 2026 hierarchy paper's
    constraint), so a solver may return a model that eliminates one equation,
    and a system of n equations can take n rounds.  [All_then_one]: the round
    first asks for every weight to be 1 (sum at least n), and on failure asks
    the [One] problem.  [Halving]: thresholds n, ceil(n/2), ..., 1, the first
    with a model wins.  Each stronger problem only adds to the [One] problem's
    constraints, so any model it has is a model of the [One] problem: the
    certificate is one the [One] procedure could have returned, and a
    threshold above 1 that fails costs one more solve and nothing else. *)
type round_target = One | All_then_one | Halving [@@deriving yojson]

(** how a quantitative lower bound on a [0,1] system with greatest fixpoints
    finds its certificate: a post-fixed point [l] on the region
    [{l >= 0}] (the stochastic invariant) plus progress-measure
    supermartingales there.  [Two_step]: [l] is chosen first, from the
    post-fixed-point conditions alone, and the progress measures are then
    sought with it fixed; a choice of [l] that keeps a region where no
    progress measure exists (a loop of value 0 inside it) makes the second
    step fail.  [Two_step_then_joint]: when every cheaper attempt has
    failed (the bound's and its negation's, by the value 1 and by the two
    steps), the joint search: [l]'s coefficients become unknowns of every
    progress-measure solve as well (each problem bilinear through the
    premise [l_X >= 0]), so that the region is chosen for the ranking, first
    for the bound, then for its negation.  It answers every query [Two_step]
    answers, with the same verdict and the same work before it. *)
type si_search = Two_step | Two_step_then_joint [@@deriving yojson]

(** the omega-regular objectives' invariant shape and supermartingale kind *)
type omega_regular = {
  inv_shape : int list; [@default [ 1 ]]
  accumulate_invariants : bool; [@default true]
      (** the LexPMSM synthesis keeps the conjunction of the invariants of the
          iterations that eliminated something and states each later
          iteration's ranking constraints under it as well as under that
          iteration's own invariant (Appendix E.1 of the PLDI 2026 hierarchy
          paper); off, every iteration uses its own invariant only *)
  uniform_rescale : bool; [@default true]
      (** the rankings of one iteration are rescaled by one factor, the
          reciprocal of the least positive weight, as the paper's Remark does,
          so that the recorded certificate is a LexPMSM; off, each eliminated
          equation's ranking by its own weight (the verdict is the same) *)
  supermartingale : sm_kind; [@default LexPMSM]
  nonneg : nonneg; [@default Strong]
  inv_search : inv_search; [@default Joint]
  joint_unit_multiplier_first : bool; [@default false]
      (** every LexPMSM solve whose invariants are templates (the joint
          problem, alone or as the fallback of a fixed-invariant attempt of
          [inv_search]) is first asked with the multiplier of each invariant
          template atom in a premise fixed to 1: [P /\ l >= 0 => c] becomes
          [P => c] for a conclusion [c] with no unknown, and
          [P => c - l >= 0] for another affine conclusion [c >= 0] (or [> 0]).  Every
          model of that problem is a model of the joint one (from [c - l >= 0]
          and [l >= 0], [c >= 0]; dropping a premise strengthens), and the
          invariant's unknowns then stand in conclusions only, so it is linear
          in them where the joint problem is bilinear.  It is asked only when
          the rewrite leaves no invariant unknown in a premise; on no model (or
          a back-end error) the joint problem is solved as before, so it finds
          every certificate the joint problem finds.  Off: the joint problem
          only. *)
  round_target : round_target; [@default One]
  separate_inv_rounds : int; [@default 1]
      (** with [inv_search] [Separate_then_joint], the number of template
          invariant solves of the separate first step (0: the reachable-state
          boxes only) *)
  separate_inv_domain : sep_domain; [@default Boxes]
      (** with [inv_search] [Separate_then_joint], the domain of the
          reachable-state analysis of the separate first step *)
  separate_inv_relative : bool; [@default false]
      (** with [inv_search] [Separate_then_joint], each template invariant
          solve after the first states its closure obligations under the
          invariants the earlier solves found, so a new atom need only be
          inductive relative to them (off: each atom must be inductive on its
          own, relative to the reachable-state analysis only) *)
  separate_inv_consecution : consecution; [@default General]
      (** with [inv_search] [Separate_then_joint], how the template invariant
          solves of the separate first step state consecution *)
  stochastic_invariant : si_search; [@default Two_step]
  si_constant_functions : bool; [@default true]
      (** before the stochastic-invariant step builds its templates, the
          functions whose solution the system's shape gives are substituted
          ([QFL.UnitInterval.eliminate_constant_functions]: a closed set of
          least fixpoints reading 0, of greatest fixpoints reading 1, and
          bodies that apply nothing).  Exact: every equation keeps its
          solution.  Why: a rejecting loop [R =mu R] reached after a draw had
          to be kept out of the region by a template whose sign test then sat
          under the integral, with an unknown coefficient of the integration
          variable, which the exact integration refuses; and a loop of value
          0 left inside the region has no progress measure.  Off: the step
          reads the system as given. *)
  stochastic_invariant_step : bool; [@default true]
      (** the almost-sure procedure's quantitative step: a bound it does not
          prove by the value 1 (of the system, or of the dual for an upper
          bound) is tried by a stochastic invariant ([stochastic_invariant]);
          off, the value-1 progress measures are its only certificate, the
          procedure the almost-sure query had before it became the bound
          [F e >= 1] (with [refute_by_negation] off, it answers what that
          procedure answered) *)
  si_every_state : bool; [@default true]
      (** with [stochastic_invariant_step], the step is also tried on a query
          over every state of its function with no precondition and a bound
          [b >= 0] of the system it reads, when that function's solution
          depends on none of its arguments (the query then asks one value,
          at the queried point).  The step's region holds the queried
          function's states but not those of a rejecting loop it reaches, so
          it proves values strictly between 0 and 1 there (a race won with
          probability 0.4), which the value-1 certificates cannot.  Sound
          either way (an extra certificate attempt, after the value-1 ones);
          on a function of its state it is not tried (its bilinear problem
          did not return within a minute on walks).  Off: such a query is
          answered by the value-1 certificates only. *)
  si_irrelevant_args : bool; [@default true]
      (** the step's templates fix to 0 every argument the solution of its
          function does not depend on (the complement of the least fixpoint
          of relevance: read by the body other than passed on to another such
          argument).  Sound, since it only narrows the templates, and it
          loses no certificate of the step's templates (affine in the
          argument on cells that do not test it, where a non-zero
          coefficient would exceed 1 inside the region); an arbitrary
          certificate, one capped by a [min], can be lost.  Why: a variable drawn and then overwritten (a fresh draw per
          round) is passed to the next function, whose template coefficient
          on it put the integration variable into the sign test
          [l_Y t >= 0] under the integral, which the exact integration
          refuses.  Off: templates over every argument. *)
  si_guard_cells : int; [@default 3]
      (** when a body tests a condition on its function's arguments under a
          sampling binder (an integral or a draw), which the input-following
          template ([use_orig_ite]) does not reach, the step's template of
          that function is split into the cells of the first [si_guard_cells]
          distinct such conditions of its body, each cell one affine
          template, and a cell shown to be of value 0 ([si_zero_cells]) gets
          the constant [-1].  A template only restricts or enlarges the
          candidates: a certificate found is checked by both steps as before,
          so this cannot make an answer wrong.  Why: an integer tested for
          [f = 0] is relaxed to the reals, where an affine [l] cannot be 1 at
          [f = 0] and negative at every [f <> 0], so a loop of value 0 (a
          faulty server that never grants) stayed inside the region and step
          2 found no progress measure.  0: the template as before. *)
  si_zero_cells : bool; [@default true]
      (** with [si_guard_cells], the cells whose body, with the cell's
          conditions decided, reads only 0 or applications landing in such
          cells (each landing proved valid by Z3 under the path's guards),
          and where each cell of a greatest-fixpoint function reaches a cell
          of an earlier (higher-priority) least-fixpoint function by steps of
          positive constant probability, are a closed set of states of value
          0 (every run stays there, collects no constant, and almost surely
          unfolds a least fixpoint as its earliest recurring function); the
          template is the constant [-1] there (outside the region).
          Exact: any certificate stays one with [l = -1] there, since its [l]
          is at most 0 there ([l+] is at most the value, 0).  Why: step 1
          alone admits [l = 1] on a loop of value 0 (a post-fixed point of
          its greatest-fixpoint reading), which leaves step 2 no progress
          measure; on a dual system the loop of value 0 can pass through
          greatest-fixpoint functions (a sound server, whose pending request
          is granted almost surely, refuting a bound through the dual).
          Off: every cell is an affine template. *)
  si_closed_domains : bool; [@default true]
      (** the substitution of functions of known solution
          ([si_constant_functions]) and the closed-form verdict also take
          functions with a declared domain ([requires], or the [x >= 0] of a
          [nat] variable), when every call a body makes from a state of its
          function's domain is proved (Z3, valid) to land in the callee's
          domain.  Exact: the system restricted to closed domains is closed,
          its solution on the domains is the one the input means, and the
          three rules hold of it as of a system without domains.  Why: a
          [nat] variable gives every function the domain [g >= 0], so no
          function of such a program was substituted, and a draw choosing
          between an accepting and a rejecting loop ([g ~ geometric(1/2); if
          g >= 1 ...]) was left to the step, whose integrand then tested a
          template of the drawn value.  Off: such functions are taken as
          they are. *)
}
[@@deriving yojson]

(** a second template shape for the bound check, raced beside the first or
    tried when the first does not settle the query (see [templates.retry]) *)
type retry_shape = {
  prefp : quant_template;
      [@default Common.Util.config_default quant_template_of_yojson "{}"]
  postfp : quant_template;
      [@default Common.Util.config_default quant_template_of_yojson "{}"]
  first_budget_s : int option; [@default None]
      (** the first shape's attempt is given this many seconds and then
          counts as unsettled, the two shapes then asked in sequence
          ([None]: no budget, the two shapes raced).  Masked by
          an enclosing time budget already armed in this process (a nested
          [Timer.enable_timeout] runs unbounded), in which case only an
          [unknown] of the first attempt leads to the retry. *)
}
[@@deriving yojson]

(** the templates of the pre-fixpoint, the ranking supermartingale and the
    post-fixpoint, with the post-fixpoint's non-constancy constraint.

    Defaults: the three shapes follow the input's if-then-else structure with
    no template condition of their own ([num_conds 0], [use_orig_ite]), and,
    when the configuration states no [templates] object at all, the bound
    check also asks the free-hyperplane shape, raced beside it ([retry],
    below; the default is set on the [templates] field of [t], not here).
    Why: with one free template condition
    ([num_conds 1]) the condition's coefficients multiply the branch
    templates', so each synthesis step of a CEGIS back end asks a nonlinear
    question; on a pGCL loop whose certificate follows the loop guard, the
    steps were 30-70 times slower (about 2-5 s against 0.03-0.07 s) and the
    check ran out of time where the fixed partition answers in about one
    second.  The fixed partition cannot split a piece the body does not
    split (a body with no conditional gets one affine piece), and on some
    queries its search does not end at all where the free-hyperplane shape
    answers, which is what the raced retry restores.  The shared
    [quant_template] defaults are left at the free-hyperplane shape, which
    [retry] and the other template users read. *)
type templates = {
  prefp : quant_template;
      [@default
        Common.Util.config_default quant_template_of_yojson
          {|{"num_conds": 0, "use_orig_ite": true}|}]
  rank : quant_template;
      [@default
        Common.Util.config_default quant_template_of_yojson
          {|{"num_conds": 0, "use_orig_ite": true}|}]
  postfp : quant_template;
      [@default
        Common.Util.config_default quant_template_of_yojson
          {|{"num_conds": 0, "use_orig_ite": true}|}]
  postfp_force_non_const : bool; [@default false]
  guard_complement_template : bool; [@default false]
      (** in the lower-bound check, a guarded predicate's template takes an
          affine template (of the pre-fixpoint template's term degree) where
          its guard is negative; off, the value there is zero *)
  underapprox : underapprox; [@default Common.Util.config_default underapprox_of_yojson "{}"]
  retry : retry_shape option; [@default None]
      (** [Some r]: a bound check ([Check] query) is asked with both
          [prefp]/[postfp] and [r.prefp]/[r.postfp].  With no
          [r.first_budget_s], the two shapes race in two forked copies and
          the first [valid] or [invalid] is printed (when forking is
          impossible, a pareto cache is on, or the check is a probe of a
          distribution bound, whose certificate the caller reads, in
          sequence as follows);
          with one, the attempt with [prefp]/[postfp] comes first, and
          one that ends unsettled ([unknown], a backend timeout, or the
          budget spent) is asked again with [r]'s shapes, whose verdict is
          then the one printed.
          Meant for the fixed-partition template first ([num_conds 0],
          [use_orig_ite], [fix_exit_leaves]: a linear search that answers
          most loops in few rounds but cannot split a piece) and the
          free-hyperplane shape second ([r]'s fields default to that shape),
          the refinement order of Batz et al., TACAS 2023.  A problem with
          integrals keeps its body-guard shape (no retry).  [None]: one
          attempt.  Default: [None] for a configuration that states a
          [templates] object (it keeps exactly the shapes it states, so a
          configuration that fixes its templates -- a paper's arm, a stage
          of a portfolio -- is never asked a second shape it did not name);
          [Some r] with [r]'s defaults when the configuration states no
          [templates] at all (the default of [t.templates]): no budget, so
          the two shapes race, the free-hyperplane one beside the
          configured one; the ranking template is not retried. *)
  omega_regular : omega_regular;
      [@default Common.Util.config_default omega_regular_of_yojson "{}"]
}
[@@deriving yojson]

(** the distribution-bound synthesis *)
type dist_bound = {
  use_l1_norm : bool; [@default false]
  use_optimathsat : bool; [@default false]
  initialize_standard_basis : bool; [@default false]
  use_strict_bound : bool; [@default false]
  relax : float option; [@default Some 0.1]
  support_probe : bool; [@default true]
      (** a tangent-plane cut's probe asks for the least bound the checker
          proves in the cut's direction (a linear optimisation where the
          encoded system is linear), its direction rounded to a dyadic grid
          and its constant rounded up, the grid halved while the rounded cut
          does not exclude the counterexample vertex; off, the probe asks
          the tangent plane's own bound and takes any certificate *)
}
[@@deriving yojson]

(** Which procedure answers a bound query on a [0,1]-valued system that both
    can take (one without alternation, today one with least fixpoints only):
    the lower-bound procedure (a post-fixpoint with a ranking supermartingale
    for uniqueness, Kura, Unno and Tsukada, PLDI 2026) or the almost-sure one
    (progress-measure supermartingales for the value 1, the dual for upper
    bounds, a stochastic invariant for other bounds; Kura and Unno, PLDI 2026).
    A system with alternation goes to the almost-sure procedure whatever this
    says. *)
type unit_backend =
  | Lower_bound_first  (** the lower-bound procedure, then the other on [unknown] *)
  | Almost_sure_first
  | Lower_bound_only
  | Almost_sure_only
[@@deriving yojson]

(** Upper bounds of least-fixpoint systems through the admissible/integrable
    Horn clauses of Kura and Unno (ICFP 2024), solved by [adm_solver]
    ([QFL.AdmClauses]): off, the only method, or tried before the template
    route. *)
type adm_clauses = Adm_off | Adm_only | Adm_first [@@deriving yojson]

(** How a bound query's own attempt and the attempt on its negation (the
    refutation, [refute_by_negation] and the almost-sure procedure's) are
    scheduled. *)
type negation_schedule =
  | Bound_then_negation
      (** the bound first, the negation only when the bound is not settled,
          each with the time the other left *)
  | Bound_and_negation_raced
      (** both at once, each in a forked copy of the process; the first
          decided answer (the bound proved or refuted, the negation proved) is
          kept and the other copy is killed with its descendants; when neither
          decides, the bound's own answer is kept as in sequence.  Two cores
          per query while both run.  Falls back to the sequence where a copy
          cannot be forked (another domain runs) and, on the bound checker's
          path, under a [pareto_cache], whose entries do not survive the trip
          back from a copy. *)
[@@deriving yojson]

(** The exponential-template stage for upper bounds of least-fixpoint
    systems ([QflExpTempl]): a pre-fixpoint [u * t_1^x_1 * ... * t_n^x_n] per
    equation that a cut of the system's call graph keeps (the other equations
    are inlined), with rational [u] and bases, checked in exact rational
    arithmetic over every guard region's vertices and rays.  It answers
    [valid] only after that exact check; anything else falls through to the
    other procedures unchanged.  Off, the stage is not run. *)
type exp_shape =
  | Per_equation
      (** one template per cut equation (Wang et al.'s choice), on the
          pieces of its inlined body that apply an unknown; the pieces that
          apply none keep their exact constant *)
  | Per_region
      (** one template per class of pieces applying the same unknowns at the
          same arguments: needed where one
          piece's states must decay in a coordinate along which another's do
          not (a walk whose speed changes with a guard) *)
[@@deriving yojson]

type exp_templates = {
  enabled : bool; [@default false]
  shapes : exp_shape list; [@default [ Per_equation; Per_region ]]
      (** the shapes tried, in order, until one gives a certificate *)
  complement : bool; [@default true]
      (** each shape is also tried with the candidate [1 - theta] ([theta]
          the template, kept at most 1): a failure probability whose
          complement decays exponentially (a fault that can strike at every
          step), where [theta] itself is a post-fixpoint-like lower bound of
          the success probability *)  lower : bool; [@default true]
      (** after the upper forms, refute the bound by a lower bound: a
          post-fixpoint [theta] or [1 - theta] above the threshold, below
          [u = 1] on the template pieces, with an affine ranking
          supermartingale for [u] found by a linear program (the rule of
          Kura, Unno and Tsukada, PLDI 2026, Theorem 4.1, which needs no
          almost-sure termination); answers [invalid] after the exact
          check *)
  certificate : bool; [@default false]
      (** print, for each answer of the stage, its certificate as one JSON
          line on stderr ([[exp-certificate] ...]): the lattices, the cut,
          the classes and their polyhedra, the exact bases and prefactors
          and, for a lower bound, the ranking supermartingale, for a separate
          checker to re-derive and decide every obligation; changes no
          answer *)
  poly_degree : int; [@default 0]
      (** when positive, a shape whose exponential candidate fails its exact
          check (plain form, one template, every application a translation)
          is tried as [t^v * h(v)], [h] a polynomial of at most this degree
          (at most 6) found by a linear program, every obligation decided
          exactly; and, on a system whose equations have one integer
          coordinate and whose applications are translations, the upper
          bound [q_k(x) t^x] per template with one base [t] shared by every
          template, [t] a rational root of a self-loop's harmonic equation,
          the unbounded cases' residuals identically zero; 0 tries neither.
          A binomial tail (two counters racing) is a polynomial times an
          exponential, and its best single exponential is the Chernoff
          bound; a walk restarted after a kill has a value whose polynomial
          factor grows by one degree per restart *)
  poly_lower : bool; [@default false]
      (** with [poly_degree > 0] and [lower], after every other form (and
          the polynomial upper template) has failed: a lower bound
          [eta'_k(x) = q_k(x) t^x] per template of one integer coordinate,
          [q_k] of degree at most [poly_degree] and one rational base [t]
          shared by every template, with [u = 1] and the direct lower form's
          affine ranking supermartingale; every obligation decided exactly.
          A walk restarted after a kill (an Erlang clock) has a value whose
          polynomial factor grows by one degree per restart, which no single
          exponential per equation reaches *)
  finite_table : bool; [@default true]
      (** before the templates, try the finite-table route
          ([QflFiniteTable]): when the states reachable from the query close
          in a finite set (at most 20000 states, strongly connected
          components of at most 400), solve the least fixpoint there exactly
          by rational elimination and answer by one comparison of the value
          with the bound, a threshold equal to the value included; an
          infinite reachable set, a body it does not evaluate or a query
          parameter read other than by copying declines it and leaves the
          stage as it was.  Exact: on a problem it declines it changes
          nothing, and where it answers the answer is the least fixpoint's *)
  level_saturation_skip : bool; [@default true]
      (** skip the level split of a coordinate with [K'] levels once its
          split with fewer levels [K] left no rest piece: when
          [v_i >= b + K/d] has no real point on any template piece, every
          level [j >= K] and the [K']-rest lie inside that empty set, so the
          [K']-split is the [K]-split (the same pieces, order and labels)
          and its attempts repeat the [K]-split's, which all failed.  A skip
          gives no answer, so it cannot be unsound; it loses only a second
          draw of a query with a time limit.  On by default: over the
          stage's corpora it fired on few files and lost no verdict there,
          and on a file whose ladder runs past the smaller split unanswered
          it removes a whole repeated round.  Off: the split is tried again
          (with [COAR_ACT_CENSUS] set, each skip it would make is noted) *)
}
[@@deriving yojson]

type t = {
  adm_clauses : adm_clauses; [@default Adm_off]
  adm_solver : string; [@default "./config/solver/pcsat.json"]
      (** the predicate constraint solver for [adm_clauses], a configuration file *)
  adm_refute_by_negation : bool; [@default false]
      (** under [adm_clauses], an upper bound the clauses do not prove is
          refuted by solving the clauses of its negation, a lower bound
          ([X t <= b] becomes [X t > b]): a liberal admissible post-fixed
          point with a ranking on a stochastic invariant
          ([QFL.AdmClauses.translate_lower]), on a [0,1]-valued system only,
          once the query's precondition is shown to have an instance;
          scheduled by [negation_schedule].  Off, such a query is [unknown]
          (or goes to the template route under [Adm_first]). *)
  unit_backend : unit_backend; [@default Lower_bound_only]
  value_one_backend : unit_backend option; [@default Some Lower_bound_first]
      (** the order of the two procedures for a non-strict lower bound whose
          bound is the constant 1 ([F t >= 1]), on a [0,1]-valued system with
          least fixpoints only, in place of [unit_backend]; [None] follows
          [unit_backend].  The shape is read off the query before any solver
          call.  When [F] is a termination probability this query is almost
          sure termination, and the two procedures certify different classes
          of it: the lower-bound procedure's ranking bounds the expected
          number of steps, so it proves only programs whose expected running
          time is finite, while the progress-measure supermartingales of the
          almost-sure procedure also prove programs whose expected running
          time is infinite (Kura and Unno, PLDI 2026, Example 4.11).
          The default runs the lower-bound procedure first, then the
          almost-sure procedure on a query it did not settle, and last, on a
          query neither settled, the refutation by the almost-sure procedure
          on the negation that the lower-bound procedure alone makes (moved
          behind the almost-sure proof attempt, which it would otherwise
          keep from starting where it runs to the run's limit); a refusal of
          the second attempt leaves the first's outcome.  The other order is not the
          default because the almost-sure attempt can spend the whole budget
          on a query the lower-bound procedure decides in seconds. *)
  refute_by_negation : bool; [@default true]
      (** a bound query on a least-fixpoint system that the bound checker
          does not prove is refuted by proving its negation ([X t >= b]
          becomes [X t < b], an upper bound proved by a pre-fixpoint, and
          [X t <= b] becomes [X t > b], a lower bound proved by a
          post-fixpoint with a ranking supermartingale), once the query's
          precondition is shown to have an instance; on a [0,1]-valued
          system whose almost-sure procedure is not run as well, the
          negation is also tried by that procedure (the dual for an upper
          bound).  Off, such a query is answered [unknown]; on, a bound
          that ends [unknown] costs the time of the negation's attempt
          under [negation_schedule = Bound_then_negation]. *)
  fixed_multipliers_race : bool; [@default true]
      (** with [negation_schedule = Bound_and_negation_raced], the
          almost-sure procedure's bound attempt runs in one more forked copy
          in which the native PQE back end asks its restriction with every
          multiplier of a premise product mentioning an unknown at 0 or 1
          before the first attempt (PolyQEnt's [native_fixed_multipliers =
          Before_first]); the first decisive copy wins.  The two bound copies
          are the same procedure with different checked models, which steer
          the omega-regular synthesis to different later questions; one
          more core per query while it runs.  The copy is not forked when
          the primal solver is not the native PQE back end (the stage never
          acts there), and where it is forked it takes each call's answer
          from the bound's copy instead of computing it, until its own
          stage answers a call (PolyQEnt's [race_shadow]); so it spends
          solver time only from the first call with a multiplier to fix.
          Guarantees: every answer is still a checked certificate, and the
          other two copies compute exactly what they compute with the field
          off, so it can cost an answer only through the core it takes.
          Why on: neither order of the restriction keeps every answer -- the
          restriction first gets past a first-attempt system Z3 never
          answers on some omega-regular pGCL programs, and itself never
          returns on a large entailment that the plain first attempt answers
          in seconds -- and racing both orders kept every answer of either
          (153 files reached, 3 + 3 runs: four to five gained, none lost,
          about 5 % slower on the files both arms decide).  [false] restores
          the two-copy race. *)
  negation_schedule : negation_schedule; [@default Bound_and_negation_raced]
      (** the bound checker's refutation ([refute_by_negation]) and the
          almost-sure procedure's on a [0,1]-valued system with greatest
          fixpoints: the bound's attempt and its negation's in sequence or
          raced *)
  output_time : bool; [@default false]
      (** append the solving time to the answer line *)
  output_witness : bool; [@default false]
      (** append the witness, when there is one, to the answer line *)
  templates : templates;
      [@default
        {
          (Common.Util.config_default templates_of_yojson "{}") with
          retry = Some (Common.Util.config_default retry_shape_of_yojson "{}");
        }]
      (** absent: the default shapes with the free-hyperplane retry on;
          stated (even as [{}]): exactly what it states, the retry off unless
          it states [retry] (see [templates.retry]) *)
  enable_geometric_pla : bool; [@default false]
  pareto_cache : pareto_cache; [@default No_cache]
  dist_bound : dist_bound; [@default Common.Util.config_default dist_bound_of_yojson "{}"]
  integer_states : bool; [@default false]
      (** a problem over integer-sorted states is still relaxed to the reals,
          but its fixpoint obligations are stated at the integer states only
          (an [is_int] hypothesis per relaxed argument) instead of at every
          real state; no effect on a problem without an integer sort *)
  int_guards_wide_retry : bool; [@default true]
      (** a query over integer-sorted states whose relaxation to the reals
          with the narrow reading of the integer comparisons settles nothing
          is decided once more on the relaxation with the wide reading
          ([a >= b] as [a + 1 > b]); both readings agree with the input on
          the integers, so either verdict is the integer problem's.  No
          effect on a query already relaxed wide ([lb_widen_int_guards]) or
          on one without an integer comparison. *)
  int_guards_wide_raced : bool; [@default true]
      (** with [int_guards_wide_retry], when the narrow reading's bound
          attempt and its refutation race in forked copies
          ([negation_schedule = Bound_and_negation_raced]), the bound checker
          on the wide reading runs as one more copy beside them, its [valid]
          or [invalid] kept as the retry keeps it.  Why: a true bound that the
          narrow reading cannot certify leaves its refutation searching for
          a proof of a false negation, which need not end within the run's
          limit, so the retry, which waits for the narrow attempt to end,
          was never reached although the wide reading proves the bound at
          once.  It changes no verdict (each reading's verdict is the integer
          problem's), only whether the wide reading's proof is reached in
          time; in sequence ([Bound_then_negation]) nothing is added. *)
  integer_states_raced : bool; [@default true]
      (** with [integer_states] off, when the bound's attempt and its
          refutation race in forked copies
          ([negation_schedule = Bound_and_negation_raced]), the reading of
          [integer_states] (obligations at the integer states only) runs as
          two more copies beside them, its bound attempt and its
          refutation (the attempt on a false bound need not end, so the
          refutation does not wait for it); a decisive answer of either kept.
          The race does not wait for these two: it ends when its other
          copies have ended, so what follows an undecided race (the retry,
          a later stage) starts exactly when it did without them.
          Started only where the reading exists: some argument is shown to
          hold an integer at every state the query reaches (an
          integer-sorted one, or a real-sorted one that only integral terms
          reach) or some query parameter is an integer.  Why: on such
          states a bound guarded by open real comparisons ([0 < x < 20])
          can have no affine certificate valid at every real state although
          one valid at the integer states exists, and the refutation then
          searches for a proof of a false negation that need not end within
          the run's limit.  It changes no verdict (the reading's verdict is
          the input's), only whether its certificate is reached in time; as
          a default for the main attempt the reading lost answers, so it is
          raced rather than switched on.  In sequence nothing is added. *)
  integer_states_chained : bool; [@default false]
      (** with [integer_states_raced], the reading's bound attempt is forked
          only once the bound's own attempt has ended without a decisive
          value, and its refutation only once the refutation has, instead of
          both at the start; each is then given as long a run as it would
          have had from the start.  Why: where the bound's attempt and the
          refutation run to the run's limit (every input neither reading
          answers, in the copies observed), the reading's two copies ran
          beside them to the limit too, doubling the copies' processor time
          for no answer; chained, they are never forked there.  It changes no
          verdict, and keeps every answer of the reading the race kept
          unchained, provided a copy's run does not depend on when it is
          forked and its trigger ends; the answer may come later, by at most
          the trigger's time. *)
  lb_widen_int_guards : bool; [@default false]
      (** a lower-bound query over integer-sorted states is relaxed to the
          reals with every integer comparison of the bodies and of the bound
          read as the strict real comparison that agrees with it on the
          integers ([a >= b] as [a + 1 > b], [a < b] as [a < b]) instead of
          the narrow reading ([a < b] as [a + 1 <= b]); both agree on the
          integers, so either is sound, and the wide one keeps a bound linear
          in a loop counter true between the integers (with the narrow one a
          loop guarded by [n < M] runs [floor (M - n)] times from a real
          state, and a bound linear in [M - n] is false between the
          integers).  Off, the narrow reading; upper bounds always read
          narrow *)
  lb_rank_deg2_fallback : bool; [@default true]
      (** a lower-bound check whose ranking template is affine and that ends
          without a certificate is tried once more with a quadratic ranking
          template, solved by [lb_rank_deg2_solver], when the query's function
          is a loop of constant translations whose exit value accumulates a
          parameter no guard reads ([QFL.AccumulatorLoop]): there no affine
          ranking exists, and a degree-2 ranking everywhere loses other
          queries to the time limit.  Only the templates change, never the
          question, so a [valid] is never changed; the retry can only turn an
          [unknown] into [valid] or into a time-out.  On by default: on the
          inputs where the detector fires, the retry answered six lower-bound
          queries that the affine template leaves undecided (in about 2 s
          each) and lost none *)
  lb_rank_deg2_solver : string; [@default "./config/solver/pqe_native_deg2.json"]
      (** the constraint solver for [lb_rank_deg2_fallback]'s retry, a
          configuration file: products of a quadratic ranking with the guards
          need Handelman products of degree 2.  The default is the native
          encoding of PolyQEnt's certificates at degree 2, which answers [sat]
          only after checking its answer; it answers the same retries as the
          external PolyQEnt process, faster, and keeps the default path free
          of that external tool *)
  lb_max_on_invariant : bool; [@default false]
      (** in the lower-bound check (without the geometric PLA), the
          certificate is [max(0, L)] for an unconstrained-sign template [L],
          whose post-fixpoint obligation is required only where [L > 0], plus
          the body's non-negativity at zero unknowns; and every obligation is
          restricted to an SMT-checked invariant of the states the query
          reaches, when one is found *)
  lb_ladder_retry : bool; [@default true]
      (** a lower-bound check (without the geometric PLA) that ends with no
          certificate -- the solver answers [unsat] or [unknown], not a time
          out -- is tried once more with the under-approximation's term
          degree 0 (each leaf scaled by a constant in [0,1]) and the
          [lb_max_on_invariant] certificate shape, by the same constraint
          solver.  Only the templates and the certificate shape change, each
          sound on its own, so a certificate the retry finds proves the bound
          exactly as one found under that configuration would; the retry runs
          only after the first attempt ended with no certificate, so it can
          turn an [unknown] into [valid] or into a time out and never changes
          a [valid].  No effect when the configuration already asks that
          question ([lb_max_on_invariant] with the under-approximation's term
          degree 0) *)
  lb_on_invariant : bool; [@default true]
      (** in the lower-bound check (without the geometric PLA and without
          [lb_max_on_invariant]), every obligation is asked only on an
          SMT-checked invariant of the states the query reaches, when one is
          found ([QflReachInv]): the least solution restricted to a family of
          states that contains the query's points and is closed under the
          equations is the least solution of the restricted equations, so a
          lower-bound certificate needs to hold only there.  This only
          weakens obligations; its use is that the invariant's linear facts
          become premises, which a certificate needs when the body's own
          conditions bound the state only non-linearly (a disc) *)
  bound_inv_domain : sep_domain; [@default Boxes]
      (** the abstract domain of the bound checker's reachable-state
          invariant ([lb_on_invariant], [lb_max_on_invariant],
          [ub_on_invariant]): interval boxes ([QflReachInv]), convex
          polyhedra ([QflReachPoly]), or the conjunction of both families
          (each proved closed on its own, so the conjunction is closed).
          Every family is used only after its closure obligations are proved
          valid, so the choice changes which premises the obligations get,
          never their soundness.  A box cannot state a relation between
          arguments ([y <= x] for a walk whose [y] moves by at most the step
          of [x]), which a positivity certificate on a compact region may
          need *)
  ub_on_invariant : bool; [@default true]
      (** in the upper-bound check (without the geometric PLA), the
          pre-fixpoint and template non-negativity obligations are asked
          only on an SMT-checked invariant of the states the query reaches,
          when one is found ([QflReachInv]): Park induction on a family of
          states that contains the query's points and is closed under the
          equations bounds the least solution there, so a pre-fixpoint
          needs to exist only on it.  This only weakens obligations, so it
          never loses a certificate the unrestricted check finds.  Why: a
          loop that diverges from the states [i >= n + 1] and exits at
          once where [n - 1 < i < n + 1] has the value 1 just below
          [i = n + 1] and 0 on it, so the termination probability's upper
          bound [< 1] at a diverging point of that line has no
          pre-fixpoint with one affine piece per branch of the body over
          all states (the loop branch, guarded by [i >= n + 1 \/ i + 1 <=
          n], is pushed to at least 1 by its states [i <= n - 1]); on the
          states reachable from the point, [i] at least the start, the
          constant 0 on the loop branch is one.  Off, every obligation at
          every state *)
  exp_templates : exp_templates;
      [@default Common.Util.config_default exp_templates_of_yojson "{}"]
      (** the exponential-template stage, tried before the other procedures
          on an upper-bound query of a least-fixpoint system *)
}
[@@deriving yojson]
