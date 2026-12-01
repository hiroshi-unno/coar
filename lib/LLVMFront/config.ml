(* The readings and encodings of the direct translation that are a choice.
   Every field has a default (the SV-COMP reading where the choice is a
   reading), so an empty JSON object is the default configuration. *)

type ub_reading =
  | Stop_path  (** an execution that reaches UB is not considered *)
  | Literal_c
      (** from the UB on anything may happen: a violation under safety, an
          execution that does not end under termination *)
[@@deriving yojson]

type int_reading =
  | Mathematical  (** the [C] route and TermComp; no wrap-around *)
  | Modulo  (** the [C_Mod] route *)
  | Termcomp
      (** termCOMP's reading of C, every integer a member of Z, as CoAR's C
          frontend reads them (termCOMP's expected answers take a C integer as
          an unbounded one): a value is its holder, with no conversion into a
          type's range -- [to_S], [zext] and a variable's [to_U] are the
          identity, so an unsigned division, remainder or logical shift computes
          on the holder as it is; a constant read as unsigned still converts,
          since the IR spells one such as [UINT_MAX] by its signed pattern
          ([-1]); a [__VERIFIER_nondet_T] is a value of [T]'s range (termCOMP's
          rules give "a non-deterministic value according to the function's
          return type"), and one whose type is not known is any integer; no
          wrap-around, and [trunc] is the identity *)
  | Wrap_unsigned
      (** C's arithmetic made explicit, as llvm2lts's int-wrap-unsigned: the
          result of every [add], [sub], [mul] and [shl] is reduced into
          [[0, 2^N)]; [nsw] and [nuw] are promises whose breach is UB, as in
          BV mode; [trunc] and the overflow builtins reduce as in the
          modulo reading *)
  | Wrap_all
      (** as [Wrap_unsigned] with [nsw] not read, so that signed arithmetic
          wraps too, as llvm2lts's int-wrap-all (gcc's -fwrapv) *)
[@@deriving yojson]

(* What an operation whose signed result leaves its type's range yields,
   where the integer reading reads [nsw] (the mathematical, modulo and
   unsigned-wrapping readings, and BV mode outside [Wrap_all]): [nsw] on
   [add], [sub], [mul] and [shl], [sdiv]/[srem] of the minimum by -1,
   [llvm.abs] of the minimum with its poison flag, and a left shift clang's
   [shift-base] check rejects. *)
type signed_overflow =
  | Undefined
      (** undefined behaviour, read as [ub_reading] says (the execution stops by
          default; a program that traps there has the same terminating
          executions and the same reachable errors) *)
  | Arbitrary_value
      (** a value of the type, any of them, each to be covered (a demonic
          choice): a YES then holds for every implementation in which such an
          operation yields some value of its type or ends the program; a NO may
          rest on such a choice *)
[@@deriving yojson]

(* Under [Arbitrary_value], who chooses the value an overflowing signed
   operation yields. *)
type value_choice =
  | Demonic
      (** every value of the type is covered: [forall v. holder v => Q v]; a
          YES holds whatever value an implementation yields *)
  | Angelic
      (** some value of the type: [exists v. holder v /\ Q v]; a YES says that
          some implementation's values make the property hold, and so the
          solver's NO, the dual's validity, says that the property fails
          whatever values an implementation yields, the dual keeping the
          universal choice ([forall v. holder v => not Q v]).  The run with
          undefined behaviour read as stopping of Athena's three-valued
          verdict under [Arbitrary_value] *)
[@@deriving yojson]

type choice_encoding =
  | Split  (** [(c => Q[a/v]) /\ (not c => Q[b/v])] *)
  | Ite  (** [Q[ite(c, a, b)/v]] *)
  | Named
      (** [forall x. x = ite(c, a, b) => Q[x/v]], [x] fresh: [Q] once.
          [Split] copies [Q] into both branches, so a block whose rest holds
          [m] further choices is written [2^m] times, and on one SV-COMP task
          that copying exhausted 15 GB before the problem was built. The
          guard defines [x] (the one-point rule), so the formula is
          equivalent to both others, and substituting the definition back
          gives [Ite]'s formula. *)
[@@deriving yojson]

(* How a reduction modulo 2^N that the new Ptr2Arr asks for
   ([__p2a_wrap_kN]) is written in Int mode when the value it reduces is
   known to lie within one period of the type's range (its interval, from
   the translation's interval analysis, meets at most the range and one
   neighbouring copy of it, as the holder of an unsigned counter plus or
   minus one does).  On that interval both are the same function. *)
type wrap_reduction =
  | Remainder  (** [erem a 2^N] (shifted by [2^(N-1)] when signed) *)
  | One_period
      (** a choice, written as [signedness_conversion] says, between [a] and
          [a - 2^N] (above the range) or [a + 2^N] (below it): a linear term
          on each side, where the remainder is not one *)
  | One_period_all
      (** [One_period], and the same form for the reductions the wrapping
          readings ([Wrap_unsigned], [Wrap_all]) write at every [add],
          [sub] and [mul] result and every load, from the operands' holder
          intervals: none where the value is already in the range, a choice
          within one period, a three-way choice within [-2^N, 2^(N+1)), the
          remainder elsewhere *)
  | Unguarded_only
      (** in [Wrap_unsigned], reduce only a result that can leave its type's
          range: an [add], [sub] or [mul] with neither [nsw] nor [nuw] (C's
          unsigned arithmetic), written as
          [One_period_all] writes it; every other value keeps the holder the
          mathematical reading gives it (a signed result its signed value, a
          load the holder stored), which is the same C value, since a guarded
          result lies in its flag's range on every execution the reading
          continues.  [__p2a_wrap] calls as under [One_period]; under
          [Wrap_all] as [One_period_all] *)
[@@deriving yojson]

type copy_encoding =
  | Lambda  (** an array [lambda] term *)
  | Loop  (** a loop with a predicate of its own *)
[@@deriving yojson]

(* Which program points get the fixpoint predicates ([mu] for termination).
   Any set that every cycle of the reference graph passes is sound; fewer
   cut points leave the solver fewer ranking functions to find. *)
type cut_selection =
  | Back_edges  (** the targets of a depth-first search's back edges *)
  | Feedback_set
      (** a small feedback vertex set, chosen greedily as the T2 route does: a
          block with a self-loop is taken, a block on no cycle is dropped, a
          block with one predecessor and one successor is bypassed, and
          otherwise the block of the highest degree is taken; in a nest of
          loops, the inner head alone usually cuts the outer loop too *)
[@@deriving yojson]

(* How a call of a function the module declares and does not define (one of
   a library the program is linked with) is read. *)
type external_calls =
  | External_refused  (** the input is UNKNOWN *)
  | External_no_effect
      (** the call changes nothing the program reads, its result (an integer,
          or none) an arbitrary value of its type ([nondet_range]); whether it
          returns is [external_return]'s; a function returning anything else is
          still refused (termCOMP's rules: a declared-only function has "no
          side effects"). An assumption about the library: each function read
          so is named on standard error as [assumption: ...] before the
          answer, which holds only under it *)
  | External_havoc
      (** as [External_no_effect], and the call may also write every object
          the program does not keep private to a function: every global
          variable, the rewriting's region arrays included (after the
          rewriting every object a pointer can reach is one of those), each
          getting arbitrary contents.  This over-approximates any library
          function that writes through its pointer arguments or to global
          state; one returning a pointer is still refused *)
[@@deriving yojson]

(* How a call of a declared-only function read by [External_no_effect] or
   [External_havoc] may end: whether it always returns. *)
type external_return =
  | Returns
      (** it returns (termCOMP's rules: a declared-only function is
          "considered to be terminating") *)
  | May_not_return
      (** it may also never return (it diverges, or ends the program): a
          termination question fails wherever such a call is reachable, and a
          safety question reads the call's end as the end of the execution *)
[@@deriving yojson]

(* The range of a value the program receives from outside -- a
   [__VERIFIER_nondet_T], the result of a declared-only function read by
   [External_no_effect] or [External_havoc] -- under the [Termcomp] reading
   (every other reading holds such a value in its type's range anyway). *)
type nondet_range =
  | Type_range
      (** a value of its C type's range: termCOMP's rules ("a
          non-deterministic value according to the function's return type")
          and SV-COMP's ("an arbitrary value of the indicated type").  For a
          [__VERIFIER_nondet_T] the name gives the type; for another
          declared-only function the IR gives the width but not the
          signedness, so its result is bounded by the union of the signed and
          the unsigned range of that width, an over-approximation under which
          a NO is answered MAYBE where such a result is read *)
  | Unconstrained
      (** any integer, whatever the type: the reading of some tools (the
          Athena artifact's mathematical-integer mode, Ultimate Automizer with
          its "assume nondeterministic values are in range" off) *)
[@@deriving yojson]

(* What [__VERIFIER_assume(c)] with [c] equal to 0 does when the program
   declares [__VERIFIER_assume] without defining it (a program's own
   definition is always its meaning) *)
type assume_reading =
  | Assume_loops
      (** it loops forever (SV-COMP's rules: "If 'expression' is evaluated to
          '0', then the function loops forever"), so under termination such an
          execution is a counterexample *)
  | Assume_exits
      (** it ends the execution, as [exit(0)] does (termCOMP: the definition
          its benchmark collection gives the function, "so that termination
          is only checked on traces where all assumptions hold") *)
[@@deriving yojson]

(* How a [float] or [double] value is read. *)
type float_reading =
  | Refuse  (** a floating-point value makes the input UNKNOWN *)
  | Havoc
      (** every floating-point operation's result is an arbitrary value, every
          [fcmp] an arbitrary Boolean and every conversion to an integer an
          arbitrary integer of the result's type; values are only copied. This
          over-approximates every execution, so a YES is sound; a NO is not, and
          is answered MAYBE where the problem read a floating-point value
          (Frontend.answer's [refutation]). *)
  | Exact
      (** IEEE 754 as LLVM IR defines it: a value is a term of the
          floating-point sort of its format (binary32, binary64), every
          operation the theory's, rounding to nearest even (C's default
          environment, which no translated program changes), [fcmp] by the
          theory's comparisons and NaN tests. Bits appear only where a program
          reinterprets them ([bitcast], an integer access to a floating-point
          object or the converse, [memset]), as [forall b. of_bits b = x => ...]
          from a float and [of_bits] into one. Exact both ways, except that a
          NaN keeps no sign or payload, so a NO is answered MAYBE where a
          float's bits are read (one NaN's pattern is any NaN pattern), and that
          [frem], the libm calls and [llvm.minimum]/[llvm.maximum] keep the
          havoc reading. *)
[@@deriving yojson]

type data_model =
  | Auto  (** the module's own, read from its triple and DataLayout *)
  | ILP32
  | LP64  (** the task's; the module must have been compiled for it *)
[@@deriving yojson]

(* The optional LLVM passes run before the translation; the defaults are the
   ones the translation is written for. *)
type passes = {
  simplifycfg : bool; [@default false]
  licm : bool; [@default false]
  tail_call_elimination : bool; [@default true]
  inline : bool; [@default false]
      (** every call to a defined function is inlined, but a call to a
          function on a cycle of calls (recursion), which stays a call *)
  inline_keep_loops : bool; [@default false]
      (** with [inline], not in a concurrent program: a function with a loop
          that is never called inside a loop (of its caller, or of a function
          that calls its caller inside a loop) also stays a call.  Such a
          function runs its loop to an end and returns, and its call summary
          keeps the loop's predicate apart from the caller's state; inlined,
          the loop's predicate carries what the caller keeps live across the
          call (an alloca's region and its bounds after Ptr2ArrFC), which cost
          the [cstr*] tasks of AProVE_memory_alloca their answers.  A function
          called inside a loop is inlined still: there the summary would have
          to state a non-termination across the call (SV-COMP_Mixed's
          [eval]/[transmit]). *)
  inline_keep_all_loops : bool; [@default false]
      (** with [inline], not in a concurrent program: every function with a
          loop stays a call, called inside a loop or not (it implies
          [inline_keep_loops]), so only the loop-free functions are inlined.
          Athena's direct route asks this for a termination question: a
          loop-free function called inside a loop and kept as a call puts a
          call summary between the loop's iterations, across which a
          non-termination needs a recurrent set (a defined [fgetc] read until
          an end it never returns: NO once inlined, no answer kept); a
          function with a loop called inside a loop and inlined makes nested
          loops of the caller's state, where its summary had answered (a
          defined [read] or [ffs]: answered kept, no answer inlined) *)
  inline_keep_outside_loops : bool; [@default false]
      (** with [inline], not in a concurrent program: every function never
          called inside a loop (of its caller, or of a function called inside
          a loop) stays a call, loop-free or not, Ptr2Arr's helpers aside
          ([inline_keep] decides those).  Athena's direct route asks
          this for a termination question beside [inline_keep_all_loops], so
          that only the loop-free functions called inside a loop are inlined:
          a call made once before a loop returns a value its summary states
          apart from the loop, while inlined, the callee's arithmetic (a
          remainder and a wrapped negation bounding a [for] loop's counter)
          joined the loop's entry, where the solver had answered kept (YES in
          a second kept, no answer in 300 s inlined) *)
  inline_keep : string list; [@default []]
      (** with [inline]: a function whose name starts with one of these
          prefixes also stays a call (["p2a_check"]: Ptr2ArrFC's access
          checks, which inlined into a loop kept by [inline_keep_loops] put
          their branches in its predicate) *)
  inline_budget : int option; [@default Some 100000]
      (** with [inline], not in a concurrent program: [Some n] bounds the
          instructions inlining adds to the program's own. When inlining every
          call would add more than [n], the function whose copies cost the most
          (its copies but one times its inlined size) stays a call, and so on
          until the estimate is within [n]; a program within [n] is inlined as
          without a budget. A function called from many sites that call it in
          turn from many sites is otherwise copied the product of those counts
          times. Of the 828 termCOMP C tasks, one adds about 1,250,000 (43 times
          its own) and the next most about 11,000 *)
  inline_helpers : bool; [@default false]
      (** without [inline]: only the helper functions Ptr2Arr writes into the
          program ([p2a_*]: allocation, bounds checks, memcpy/memset) are
          inlined, so that a memory access is not a call with a universally
          quantified post-state in the problem; the program's own functions stay
          calls, so the loops a witness locates and the recursion check are as
          without it (see Passes.mark_helpers_always_inline) *)
  promote : bool; [@default false]
      (** after the allow-list check: a cell of a region array or a whole global
          that is the only one of its global a loop reads and writes is held in
          a register across the loop (see Hoist.promote) *)
  hoist : bool; [@default false]
      (** after the allow-list check: a read of a region array or a whole global
          that no instruction of a loop can write is moved before the loop (see
          Hoist) *)
  extra : string; [@default ""]
      (** after the passes and [localize_globals]: an LLVM pass pipeline in the
          new pass manager's syntax, run with every instruction that may carry
          UB kept alive across it, for trying a pass before it gets an option of
          its own; the allow-list check still judges its output *)
  localize_globals : bool; [@default false]
      (** after the passes: a scalar global only [main] uses, other than
          a region array, becomes a local of [main] held in SSA values (see
          Passes.localize_globals); after [inline], [main] and the recursive
          functions are the only ones left that use a global *)
}
[@@deriving yojson]

type concurrent_control =
  | Product  (** a predicate per reachable tuple of the threads' positions *)
  | Symbolic  (** one predicate, the positions among its arguments *)
  | Partial of {
      explicit_threads : int list; [@default [ 0 ]]
      explicit_owner : bool; [@default true]
      reachable_only : bool; [@default false]
      explicit_status : bool; [@default false]
    }
      (** a predicate per reachable tuple of the positions of the threads listed
          (0 is main, the others numbered in creation order; an index that names
          no thread of the program is ignored) and, with [explicit_owner], of
          the owner of the atomic region; the other threads' positions (and the
          owner otherwise) are arguments. Every thread listed and the owner
          explicit is [Product]; nothing listed and the owner an argument is
          [Symbolic]. With [reachable_only] a predicate holds only the
          transitions of the other threads from the positions they can be at
          under its tuple (a control-only reachability), instead of from every
          position they have. With [explicit_status] the tuple also holds, for
          each of the other threads, whether it is not yet created, running or
          finished: one that is not running has no position and no locals among
          the arguments, and a join on it is decided while translating *)
  | Auto of { product_tuple_budget : int [@default 5000] }
      (** for unreach-call, [Product] when the product has at most
          [product_tuple_budget] tuples, otherwise [Partial] with the main
          thread and the owner explicit, [reachable_only] and [explicit_status];
          every other obligation is [Product]. Why: on SV-COMP Concurrency (60
          s, with the reduction) the product loses only on large products, where
          the optimizer and memory run out, and the partial control loses only
          on small ones (37 to 4,022 tuples); choosing by this budget decided
          233 of 758 unreach-call tasks where the product decided 156 and the
          partial control 221, and 201 of 1,092 no-data-race tasks against 174
          and 190. The budget was chosen on those same tasks. *)
[@@deriving yojson]

type t = {
  ub_reading : ub_reading; [@default Stop_path]
  progress_rule : bool; [@default false]
      (** C11 6.8.5p6: an execution that stays inside one activation of an
          iteration statement clang marks [llvm.loop.mustprogress] (the module
          compiled without [-fno-finite-loops]) and performs no observable
          event from some point on diverges silently, which is undefined
          behaviour.  An observable event here is a call of an input, output,
          error, exit or synchronisation function, a volatile access, or
          leaving the outermost marked loop; a call of another function the
          program defines that inlining leaves inside a marked loop is refused,
          and so is any other external call there.  Read as [ub_reading] reads
          UB, where it changes a question: under [Literal_c] reach-error
          safety also asks that no such divergence is reachable (a least
          fixpoint per marked loop: every path from each head reaches an
          observable event); under [Stop_path] termination counts a silently
          diverging execution as ended (a greatest fixpoint per marked loop).
          Implies [passes.inline].  Off: such a loop is refused. *)
  ub_events : bool; [@default false]
      (** under [Literal_c], outside a progress-rule predicate: each guard
          against an undefined operation is written [g /\ rest] with the
          failure side an application of a labelled error event (a nullary
          predicate whose body is [false]) instead of [false] itself, the
          label naming the operation and its source line and column
          ([ub_<operation>_<line>_<column>], [0_0] where the instruction has
          no location).  The same problem up to those predicates, so the same
          verdicts; what it adds is that the certificate of a NO, from a
          backend that prints one and names the error event reached, says
          which undefined operation the violating run reached and where.
          Read only under [Literal_c] *)
  ub_only_errors : bool; [@default false]
      (** reach-error safety only: a call of [reach_error] (or another error
          function, a labelled error event included) is no violation, so that
          with [ub_events] under [Literal_c] the violations are exactly the
          guarded undefined operations reached, and the question is whether
          one is reachable.  Asked by Athena's three-valued driver after a
          UB-DEPENDENT answer, for a path that ends at one *)
  integers : Ast.IntegerReading.t; [@default Ast.IntegerReading.Mathematical]
      (** whether the program's integers are read as mathematical integers
          ([Mathematical], "Int mode", where [int_reading] says how a value
          that leaves its type's range is read) or as bit-vectors of their
          LLVM types' widths ([Bit_vector _], "BV mode"; every LLVM type
          states its width, so the default width is not read here; where every arithmetic
          result wraps and [int_reading] matters only as [Wrap_all], under
          which [nsw] is not read) *)
  int_reading : int_reading; [@default Mathematical]
  signed_overflow : signed_overflow; [@default Undefined]
      (** not with [Termcomp] (no range to leave) nor [Wrap_all] (signed
          arithmetic wraps) *)
  value_choice : value_choice; [@default Demonic]
      (** [Angelic] only with [Arbitrary_value] *)
  conditional_value : choice_encoding; [@default Split]
      (** [select], [zext]/[sext] of [i1], [llvm.abs] *)
  signedness_conversion : choice_encoding; [@default Split]
      (** [to_S]/[to_U]; split by default after measuring formula size: the
          conditional term printed smaller but made MuVal's optimizer fail on a
          conditional term with a formula condition *)
  wrap_reduction : wrap_reduction; [@default Remainder]
  split_limit : int option; [@default Some 16]
      (** [Some l]: once [l] [Split] choices have been made in the body being
          built, counting those made in each copy of a rest, a further choice
          binds the value instead, [forall v. (c /\ v = a \/ not c /\ v = b)
          => k(v)], building the rest [k] once rather than once per value.  A
          body then holds at most [l + 1] copies of a rest, where a run of [n]
          choices with no branch between them (a block storing [n]
          nondeterministic Booleans) would build [2^n].  [None]: no limit *)
  name_limit : int option; [@default Some 1000]
      (** [Some l]: an array component whose value, after a store, is a term of
          more than [l] nodes is named, [forall m. m = t => k(m)], so that what
          follows reads [m]: a load of [w] bytes repeats the array's term [w]
          times, and a sequence of loads and stores of such values in one body
          otherwise multiplies it at each step. [None]: never *)
  variable_length_copy : copy_encoding; [@default Lambda]
  bounds_conditions : bool; [@default true]
      (** on accesses to arrays other than Ptr2Arr's [memoryK] *)
  inline_acyclic_joins : bool; [@default false]
      (** give a join that lies on no cycle no predicate, building what follows
          it at each edge into it (as the T2 route's contraction of parallel
          edges into a choice ends up doing) *)
  inline_cyclic_joins : bool; [@default false]
      (** give a join that lies on a cycle but is not a cut point no predicate
          either; every cycle passes a cut point, so building what follows it
          still stops, but a path through the loop body is copied once per path
          between cut points *)
  cut_points : cut_selection; [@default Feedback_set]
  merge_occurrences : bool; [@default false]
      (** a predicate that occurs more than once in a predicate's body
          occurs there once: [forall v. (c1 /\ v = a1 \/ c2 /\ v = a2) => J(v)]
          for [(c1 => J(a1)) /\ (c2 => J(a2))], as the T2 route merges
          parallel edges into one choice; a solver that inlines [J] copies
          its body once instead of once per occurrence, which doubles a
          chain of n branches meeting again n times *)
  merge_above_ratio : float option; [@default None]
      (** [Some c], without [merge_occurrences]: every predicate the solver
          inlines has its occurrences in a body merged (as [merge_occurrences]
          with [merge_saving] 0), but only in a problem whose size, once the
          solver inlines the predicates that are not cut points, would exceed
          [c] times its size as built.  The joins of a chain of branches are
          then shared instead of copied into each branch, as the T2 route's
          choice transitions share their continuation; the other problems
          are left as built, which keeps merging off where it cost answers *)
  merge_conditional : bool; [@default true]
      (** when merging, occurrences whose conditions exclude each other (the
          arms of a branch) pass their arguments by conditional terms,
          [(\/_k c_k) => J(ite(c_1, a_1, ...))]; [false] gives them the
          quantified form [forall v. (\/_k c_k /\ v = a_k) => J(v)] too,
          as the T2 route shares a choice's continuation *)
  merge_cfg_exclusive : bool; [@default false]
      (** when merging, take the occurrences of a predicate in one body as
          excluding each other whenever no condition on the way to them holds
          a predicate: a body is one step of the program between cut points,
          and its occurrences of a join lie on different paths of that step's
          control flow, so at most one is reached in a state (a
          nondeterministic value bound above is fixed before the paths part).
          Such occurrences then pass their arguments by conditional terms
          under [merge_conditional], with no quantified variable for them;
          one whose conditions hold a predicate is left unmerged instead of
          taking the quantified form *)
  merge_min_size : int; [@default 0]
      (** when merging, a predicate's occurrences are merged only when its
          inlined size exceeds this many formula nodes, as the T2 route
          shares a choice only above [wp_share_choice_min_size] (256) *)
  merge_skip_lifted : bool; [@default false]
      (** when merging, a predicate whose occurrences lie under quantifiers
          (a nondeterministic value bound above an occurrence) is left
          unmerged, as the T2 route copies a choice whose continuation has
          a free nondet variable instead of sharing it *)
  merge_saving : int; [@default 10000]
      (** with [merge_occurrences], a predicate's occurrences in a body are
          merged only when that saves at least this many formula nodes once
          the solver inlines the predicates that are not cut points; 0
          merges every predicate the solver inlines *)
  global_liveness : bool; [@default true]
      (** pass a predicate only the globals the code from its point on may
          access, a callee's included, and a function's return summary only
          the globals the function and its callees may access (the others
          keep their values across the call); without it every predicate
          takes every global, and a function called from many places --
          the access checks a memory-safety rewriting inserts -- carries
          every region array of the program through every predicate and
          every return summary *)
  constant_terms_max : int option; [@default Some 64]
      (** a global the module declares [constant], with a fully known
          initialiser of at most this many nonzero elements, is read as the term
          of its initial value instead of as state, so it is not passed to every
          predicate; a larger one stays state. The term is a chain of stores,
          copied into the body of every predicate that reads the global at a
          variable index, and checking a correctness witness's invariant against
          such a body makes the SMT solver case-split on every element: a
          361-entry table of doubles read at a variable index made each of those
          checks time out, which withheld the invariants and cost half a minute,
          while the solving itself stayed fast. [None]: no limit *)
  drop_implied_guards : bool; [@default false]
      (** drop from a predicate's body every conjunct of an implication's
          premise that the enclosing premises imply on single-variable bounds
          (an overflow guard such as [n + 11 < 2^31] under the branch
          [n <= 100]); meaning-preserving *)
  every_point : bool; [@default false]
      (** emit every program point's predicate, without contraction, for
          checking *)
  data_model : data_model; [@default Auto]
  float_reading : float_reading; [@default Refuse]
  external_calls : external_calls; [@default External_refused]
  external_return : external_return; [@default Returns]
  nondet_range : nondet_range; [@default Type_range]
  declarations_ir : string option; [@default None]
      (** an LLVM IR file compiled from the same C program with optimisation
          on and every LLVM pass off ([-O1 -Xclang -disable-llvm-passes -g]),
          read only for the debug information clang then attaches to each
          declared-only function: its result's C type.  Under [Type_range] a
          declared-only function's result whose C type it names as a signed or
          an unsigned integer of the call's width is read in that type's
          range exactly; without it (or for a function it does not describe)
          the union of both ranges stands, an over-approximation.  Set by
          Athena, which compiles the C program; [None]: no such file *)
  assume_reading : assume_reading; [@default Assume_loops]
  passes : passes;
      [@default
        {
          simplifycfg = false;
          licm = false;
          tail_call_elimination = true;
          inline = false;
          inline_keep_loops = false;
          inline_keep_all_loops = false;
          inline_keep_outside_loops = false;
          inline_keep = [];
          inline_helpers = false;
          inline_budget = Some 100000;
          promote = false;
          hoist = false;
          extra = "";
          localize_globals = false;
        }]
  dump_ll : string option; [@default None]
      (** where to print the module after the passes, also when a step refuses
          it, for inspection *)
  witness : bool; [@default false]
      (** also record, for each loop head, where the loop stands in the C
          program and which C variable each predicate parameter holds, and print
          the invariants a solution gives the C program after the verdict *)
  concurrent_control : concurrent_control;
      [@default Auto { product_tuple_budget = 5000 }]
      (** how a program that creates threads holds the threads' control: the
          same interleavings either way *)
  solve_term_directly : bool; [@default false]
      (** also ask each thread's termination as one question, to check that it
          agrees with its two parts answered apart *)
  concurrent_reduction : bool; [@default true]
      (** in the product, for unreach-call and global deadlock: a step that
          commutes with every step the other threads may take meanwhile (an
          access to a global they touch only under a lock this thread holds, the
          release of a lock it is known to hold) joins the segment before it, so
          fewer tuples are built; the answers are the same *)
  concurrent_por : bool; [@default false]
      (** in the product, for unreach-call and global deadlock: partial-order
          reduction by persistent sets of one thread. At a tuple where some
          thread's next segment always completes, touches only globals no other
          thread able to run may write (or, for one it writes, touch) before it,
          and does not enter a loop head, only that thread's segment is built;
          fewer tuples are reached and the answers are the same *)
  symbolic_literal_domains : bool; [@default false]
      (** under the symbolic and the partial control, for unreach-call: give the
          body of [S] (of each partial-product predicate) the premise that every
          argument which only ever receives integer literals (the threads'
          positions, the atomic-region owner, a lock word written only with
          constants) holds one of those literals; the answers are the same, and
          a solver that keys a template on such arguments sees only the values
          that occur *)
}
[@@deriving yojson]

let default : t =
  match of_yojson (`Assoc []) with
  | Ok config -> config
  | Error message -> failwith ("LLVMFront.Config.default: " ^ message)

(* The float reading of [config] as the allow-list, the layout and the
   translation take it. *)
let floats config : Ir.floats =
  {
    held = config.float_reading <> Refuse;
    exact = config.float_reading = Exact;
  }

(* The combinations refused before anything is read: a reading of signed
   overflow other than [Undefined] where no signed operation can overflow
   ([Termcomp]) or where signed overflow is defined to wrap ([Wrap_all]). *)
let validate config =
  match Ast.IntegerReading.validate config.integers with
  | Error msg -> Error ("integers: " ^ msg)
  | Ok _ ->
  match (config.signed_overflow, config.int_reading) with
  | Undefined, _ when config.value_choice = Angelic ->
      Error
        "value_choice Angelic: a choice of value is made only under \
         signed_overflow Arbitrary_value"
  | Arbitrary_value, Termcomp ->
      Error
        "signed_overflow Arbitrary_value: the Termcomp reading has no range \
         for a signed result to leave"
  | Arbitrary_value, Wrap_all ->
      Error
        "signed_overflow Arbitrary_value: the Wrap_all reading defines signed \
         overflow to wrap"
  | (Undefined | Arbitrary_value), _ -> Ok config

(* [load ?overrides path]: the configuration of the JSON file [path], each
   member of [overrides] (a field name and its value in the file's own
   spelling) replacing the file's member of that name or added to it, then
   validated.  Contract: the result is what the file with those members
   written into it would read as; an error names the file. *)
let load ?(overrides = []) path =
  match Yojson.Safe.from_file path with
  | exception Yojson.Json_error message -> Error (path ^ ": " ^ message)
  | exception Sys_error message -> Error message
  | json -> (
      let json =
        match (json, overrides) with
        | _, [] -> json
        | `Assoc members, _ ->
            `Assoc
              (List.filter
                 (fun (name, _) -> not (List.mem_assoc name overrides))
                 members
              @ overrides)
        | other, _ -> other
      in
      match Result.bind (of_yojson json) validate with
      | Ok config -> Ok config
      | Error message -> Error (path ^ ": " ^ message))

(* The configuration whose JSON object is [members] alone, every other
   field at its default, validated: [load ~overrides] without a file. *)
let of_members members = Result.bind (of_yojson (`Assoc members)) validate
