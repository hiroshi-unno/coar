(* Configuration of the PolyQEnt wrapper: the path of the external PolyQEnt
   executable and of its own configuration file ([None] for none), a
   timeout in milliseconds enforced by running it under [timeout], the Z3
   executable PolyQEnt is to run ([z3_path]; [None] leaves PolyQEnt to run
   the first [z3] on [PATH]), and a directory into which each query is copied before PolyQEnt runs on it
   ([None] for none), so that a query can be re-run by hand. *)
open Core
open Common.Util

(** who decides the entailments: [External], the PolyQEnt executable at [path];
    [Native], CoAR's own encoding by positivity certificates (module [Native]),
    solved by the Z3 library CoAR links; [Native_then_external], [Native]
    first and, on anything but a checked [sat] from it, the same query asked
    of [External] *)
type backend = External | Native | Native_then_external [@@deriving yojson]

(** with [Native], who decides the encoded system: [Z3], the Z3 library CoAR
    links; [Yices], Yices's MCSAT run as a separate program ([yices-smt2]);
    [Race], both at once, the first decided answer winning;
    [Race_keep_z3_models], both at once, Yices's [unsat] winning at once but
    its model taken only when Z3 decides nothing; [Race_mathsat], Z3 and
    MathSAT 5 (a separate program the user installs, [mathsat] on the path)
    at once, the first decided answer winning *)
type native_smt = Z3 | Yices | Race | Race_keep_z3_models | Race_mathsat
[@@deriving yojson]

(** with [Native], where the restriction of Theorem 8 of the native encoder
    (every multiplier of a premise product mentioning an unknown fixed to 0 or
    1) is asked: [Off], never; [After_first], when the first attempt (the
    system without emptiness certificates, or the only one) gives no checked
    model, before the next system; [Before_first], before the first attempt.
    Every position changes which checked model is found and when, never an
    answer's correctness (see [native_fixed_multipliers]) *)
type fixed_multipliers = Off | After_first | Before_first [@@deriving yojson]

(** how the standalone reader ([-p pqe]) reads a declared sort Int, of an
    unknown or of a universally quantified variable: [Declared] keeps it (an
    answer gives an Int unknown an integer value, and an Int universal ranges
    over the integers); [As_real] reads it as Real, the PolyQEnt tool's
    reading (it declares every variable Real unless asked for integer
    arithmetic), under which the input asks a weaker question *)
type int_reading = Declared | As_real [@@deriving yojson]

type t = {
  path : string; [@default "./polyqent/PolyQEnt"]
  config_path : string option; [@default None]
  timeout_ms : int option; [@default None]
  z3_path : string option; [@default Some "./polyqent_z3"]
  query_copy_dir : string option; [@default None]
  prune_infeasible_guards : bool; [@default false]
      (** split each entailment's premise into its disjunctive normal form and
          leave out the cases whose atoms free of unknowns are unsatisfiable
          (decided by Z3); the system's meaning is unchanged *)
  backend : backend; [@default External]
      (** who decides the entailments: [External] runs PolyQEnt; [Native]
          encodes them by positivity certificates here and asks Z3, and answers
          only after the values found are checked against the entailments;
          [Native_then_external] asks [Native] first and PolyQEnt when that
          gives no answer *)
  native_degree : int; [@default 1]
      (** with [Native], the degree of the products of premises in a
          conclusion's certificate (PolyQEnt's [degree_of_sat]); a case affine
          in its universals always uses 1, which is exact there *)
  native_infeasibility : bool; [@default true]
      (** with [Native], also accept a certificate that a case's premise is
          empty (PolyQEnt adds it unless its [SAT_heuristic] is on) *)
  native_smt : native_smt; [@default Z3]
      (** with [Native], who decides the encoded system (see [native_smt]);
          with [Yices] or [Race] and no [yices-smt2] binary, Z3 alone *)
  native_int_tighten : bool; [@default false]
      (** with [Native], round each premise atom over integer universals only
          to an equivalent one over the integers with an integral constant and
          no strictness ([x > 0] becomes [x >= 1]), so that a certificate over
          the reals exists more often; sound for integer universals.  A
          universal with a premise [is_int x] is rounded with this off too:
          the premise states its integrality *)
  native_linear_emptiness : bool; [@default true]
      (** with [Native] and [native_infeasibility], give a case with exactly one
          premise atom mentioning an unknown (or one such equation) its
          emptiness certificate with that atom's multiplier fixed to 1, which
          is linear in the unknowns where the general form is bilinear.  On by
          default because it is exact: it is applied only where the case's
          unknown-free atoms are proved satisfiable, and then every emptiness
          certificate gives that atom (or, for an equation [p = 0], the
          difference of the multipliers of [p >= 0] and [-p >= 0]) a non-zero
          weight, since a zero weight would refute the satisfiable atoms; so
          dividing by it loses no certificate, and the encoding's models in
          the unknowns are the same (module [Native]).  Where that
          satisfiability is undecided the general form is kept.  Measured: on
          the files where it acts it lost no answer and turned timeouts into
          answers on several omega-regular and termination inputs. *)
  native_fixed_multipliers : fixed_multipliers; [@default Off]
      (** with [Native] and [After_first], when the first attempt (the system
          without emptiness certificates, or the only one) gives no checked
          model, ask a restriction of the next system in which every
          multiplier of a premise product mentioning an unknown is 0 or 1 (local and
          incremental consecution, in the invariant-generation terms of
          Sankaranarayanan, Sipma and Manna, SAS 2004), with the emptiness
          certificates when [native_infeasibility] is on, before that system
          itself.  The restriction is linear in the unknowns and the remaining
          multipliers wherever the premise atoms are affine in the unknowns,
          where the whole system multiplies the unknowns of a premise atom by
          a fresh multiplier.  A model of the restriction is a model of the
          whole system and is checked like any, so every answer stays a
          checked one; the stage changes which model is found and when.  A
          call where no multiplier is fixed skips the stage.  [Before_first]
          asks the same restriction before the first attempt instead, so it
          also answers calls the first attempt would answer, with other
          models; on the omega-regular queries, whose synthesis narrows its
          parameters from each call's model, that gained some inputs and lost
          others against [Off] (measured, 3 runs a side at 120 s). *)
  native_candidate_file : string option; [@default None]
      (** with [Native], a file of proposed values of the unknowns, one
          [name value] per line (module [Candidate]), typically written by a
          floating-point optimiser.  A call whose unknowns all have a value
          there first tries each vector of [Candidate.schedule] (the values
          rounded to small rationals, then exact): the unknowns are fixed in
          the encoding, Z3 is asked for its multipliers (a linear system for
          the Farkas and Handelman certificates), and the values are answered
          only after they pass the check every answer passes.  A call the
          file does not cover, or whose vectors all fail, goes on as without
          it.  [None]: never. *)
  native_check_timeout_ms : int; [@default 20000] (* wallclock-ok: bounds only how long an undecided check holds an answer back, and no work budget is calibrated for these validity questions *)
      (** with [Native], the Z3 budget of the check of each entailment under the
          values found; an undecided check makes the answer [unknown] *)
  native_sample_refuter : bool; [@default false]
      (** with [Native], when the encoding of a call gave no checked model
          and did not refute the system itself (or could not read it), the
          system is instantiated at finitely many points of its universals
          found by counterexamples ([Samples.refute]); when the instantiation
          has no model (confirmed on its core) the system has none either,
          and the call is [unknown] ([unsat] under [-p pqe]).  Exact: it
          changes no answer the encoding gives, only whether an [unknown] is
          a refutation *)
  native_sample_rounds : int; [@default 30]
      (** with [native_sample_refuter], the most instantiations solved per
          call; part of the procedure, which need not terminate otherwise *)
  native_sample_conjuncts : int; [@default 200]
      (** with [native_sample_refuter], the most conjuncts an instantiation may
          have; a larger one is not asked and the encoding runs as without the
          refuter *)
  native_sample_gate : bool; [@default false]
      (** with [native_sample_refuter], ask the refuter only on a call whose
          shape it can refute quickly ([Samples.gate], decided from the
          formulas before any solver call): every entailment is convex in the
          unknowns, or every entailment has at most one universal.  A
          declined call runs as without the refuter, so the gate changes no
          answer the refuter alone could not change; it removes refuter time
          on systems whose instantiations measured to stay satisfiable for
          tens of rounds (an unknown in a premise and two or more
          universals) *)
  native_sos : bool; [@default false]
      (** with [Native], when the other stages give no checked model, a last
          stage in which a conclusion of degree at least 2 in its universals
          also gets a sum-of-squares addend (a Gram matrix [L L^T] over the
          monomials of half its degree): Putinar's multiplier of 1, which
          certifies a conclusion no premise bounds ([n^2 + a n + b >= 0]);
          sound for every model, bilinear in the Gram factors *)
  native_putinar : int; [@default 2]
      (** with [Native], when the other stages give no checked model (after
          the [native_sos] stage), a last stage in which every premise atom
          of a case with a conclusion also gets a sum-of-squares multiplier
          of this degree in the case's universals (Putinar's form
          [h_0 + sum_i h_i f_i], each [h_i] a Gram matrix [L L^T]); 0 (or 1):
          no such stage.  2 by default: the stage runs only where every
          other stage gave no checked model, so it can add answers and never
          take one away.  Sound for every model; it certifies conclusions
          whose degree-bounded products of premises cannot (an invariant
          [Q >= 0] carried across a nonlinear guard [i j >= 1]) *)
  native_putinar_univariate_skip : bool; [@default true]
      (** with [native_putinar], leave out the sum-of-squares multipliers on
          the premise atoms of a case with one universal [x], a conclusion of
          degree at most 2 in [x], certificate products of degree 2, and
          premise atoms affine in [x], free of every other variable and
          satisfiable together (the constant 1's multiplier is kept); and
          skip the stage with every premise atom's multiplier when no case
          keeps one, its system being the previous stage's.  Exact: at fixed
          unknowns a degree-2 conclusion non-negative on an interval [[a,
          b]] is a degree-2 sum of squares plus [l (x - a)(b - x) + u (x -
          a) + v (b - x)] with [l, u, v >= 0] (the S-lemma at degree 2; a
          half-line, a point and the line likewise), which the previous
          stage's products of premise atoms already express.  [false]: every
          such case keeps them *)
  native_sdp : bool; [@default false]
      (** with [Native], at the candidate stage (the values of
          [native_candidate_file]) every constraint is also checked at the
          values by an exact certificate ([SdpCheck]: the encoding's case
          system with the unknowns fixed, its Gram matrices found by the
          external SDP solver at [native_sdp_path], then rounded and
          projected to rationals and proved positive semidefinite by an
          exact LDL^T factorisation).  This replaces the Z3 sum-of-squares
          diagnostic there, and when the Z3 validity check of the values is
          undecided and every constraint is certified, the values are
          answered: each certificate is an exact rational identity, so the
          answer holds in every model.  [false]: never *)
  native_sdp_path : string; [@default "./csdp"]
      (** the SDP solver [native_sdp] runs, with CSDP's command line (a
          problem in SDPA sparse format, a solution file); when the file is
          absent the check is skipped with one line on stderr *)
  native_candidate_diagnostic : bool; [@default false]
      (** with [Native] and [native_candidate_file], after a candidate vector
          has been answered by [valid] while its fixed system had no model
          (or was undecided), also ask whether the richer certificate spaces
          express a certificate at those values: the Z3 system with the
          [native_sos] addends and [native_putinar] multipliers, or, with
          [native_sdp], the exact SDP certificate.  Diagnostic only: it
          decides nothing, and it runs before the answer is returned, so it
          holds a decided answer back for as long as it takes (the Z3 one
          up to two minutes; on one query a valid answer found in 3.4 s was
          returned after 125 s).  [false]: never, so an answer is returned as
          soon as it is checked.  The [native_sdp] promotion of values whose
          [valid] check was undecided is not a diagnostic and is not gated
          by this field. *)
  native_affine_refutation : bool; [@default true]
      (** with [Native] and [native_infeasibility], when the stage with the
          emptiness certificates answers [unsat] on a system that has both
          cases affine in their universals and other cases, the system of
          the affine cases alone is asked (stage [affine]); when it too is
          [unsat] and every unknown-free premise was decided, the [native_sos]
          and [native_putinar] stages are skipped.  Exact: an affine case
          that holds at some values of the unknowns has a degree-1 Farkas or
          Motzkin certificate there, so a model of any stage's system gives
          one of the affine cases' system, and those stages could only fail
          (answer [unsat] or not return).  A model of the [affine] system is
          checked like every answer *)
  native_presolve : bool; [@default true]
      (** with [Native], a system that is a conjunction of linear real
          comparisons is asked over the reals after an exact Gaussian
          elimination of its equalities that never increases its number of
          nonzero coefficients ([Native.presolve]); the eliminated values
          are computed back from the model.  An equivalence: it changes the
          question's size, never its answer *)
  native_int_search : bool; [@default true]
      (** with [Native], [native_smt = Z3] and unknowns of sort Int, beside
          each question a stage asks, a search over integral values of the
          unknowns with the bound 1, 2, 4, ... ([Native.bounded_ints]: the
          unknowns in binary, a bilinear system becoming linear over
          Booleans), in a thread of its own; its first model answers the
          question unless Z3 has decided it, and it ends with the stage's
          question.  Complete for integral models; every answer is still
          checked *)
  native_int_beside : bool; [@default true]
      (** with [Native], [native_smt = Z3] and unknowns of sort Int, the
          system with [is_int] asked in a thread of its own beside its real
          relaxation from the start, instead of only after the relaxation is
          undecided or its model fails; whichever decides first answers.
          Every answer is still checked *)
  native_farkas_first : bool; [@default true]
      (** with [Native], when some case's conclusion has a higher degree in its
          universals than [native_degree] (which raises that case's
          certificate to the conclusion's degree), a stage before all others
          asks the system with every certificate at [native_degree] (Farkas's
          form at 1, PolyQEnt's [farkas]): its models are models of the
          raised system (the products it leaves out have multiplier 0), it is
          far smaller, and a premise holding a template of high degree under
          a conclusion of that degree made the raised system too large to
          build at all *)
  int_reading : int_reading; [@default Declared]
      (** with [-p pqe], how a declared Int is read (see [int_reading]) *)
  verbose : bool; [@default false]
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg = Ok cfg

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "PolyQEnt"
  let instantiate = instantiate_ext_files
end)
