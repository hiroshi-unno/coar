(* Configuration of Athena, the route from a C program to a verdict that
   rewrites the program on Frama-C (Ptr2ArrFC), compiles it to LLVM IR with
   clang 19, translates the IR -- to a labelled transition system (llvm2lts)
   or directly to muCLP (the LLVM frontend) -- and solves the result with
   MuVal, all inside this executable except clang.  It is a verification
   method of its own, not another reader of [-p cltl]/[-p cctl]'s input: the
   C frontend reads a program over unbounded integers straight to muCLP,
   while Athena reads it under C's fixed-width integers (or the reading
   [integers] names), so one file can get two correct, different answers. *)
open Core
open Common.Util

(* which translation of the LLVM IR *)
type route =
  | Llvm2lts
      (** to an LTS in the T2 format, read by CoAR's LTS frontend as
          [-p ltsterm]/[-p ltssafe] read it *)
  | Direct
      (** to muCLP, by the LLVM frontend of [-p llvmterm]/[-p llvmsafe]; the
          default *)
[@@deriving yojson]

(* How the program's integers are read.  Each is one of the competition
   scripts' categories; the rewriting and the translation each take their
   part of it. *)
type integers =
  | Mathematical
      (** as mathematical integers bounded by their type's range, without
          wrap-around (the category C) *)
  | Modulo
      (** as mathematical integers, each wrap-around made explicit by the
          rewriting (C_Mod) *)
  | Bit_vector  (** as bit-vectors of their width (C_BV) *)
  | Auto
      (** chosen per program by the rewriting: bit-vectors where a bitwise
          operation needs them, else mathematical integers with a reduction
          placed wherever its value analysis cannot show that a value stays in
          its type's range (C_Auto) *)
  | Unbounded
      (** as mathematical integers that are not bounded by their type's range,
          termCOMP's reading of C: no over- or underflow, a nondeterministic
          value one of its type's range ([nondet_range]), and the bit
          operations with a constant operand read in infinite two's
          complement *)
  | Wrap_unsigned
      (** as C reads them, the reading SV-COMP's verdicts follow: unsigned
          arithmetic and the narrowing and sign-changing conversions wrap, a
          signed overflow (undefined) stops the execution, a nondeterministic
          value is one of its type's, and the bit operations with a constant
          operand are read (llvm2lts's [int-wrap-unsigned]; the direct route's
          [llvmfront/wrap_unsigned.json]); the older spelling of [Wrapping] with
          [signed_overflow] [Undefined] *)
  | Wrapping
      (** as bounded integers with wrap-around, each value held as its unsigned
          representative and every arithmetic result reduced modulo 2^N, so that
          unsigned arithmetic and the narrowing and sign-changing conversions
          wrap; a nondeterministic value is one of its type's, and the bit
          operations with a constant operand are read. What a signed overflow
          does is [signed_overflow]'s (llvm2lts's [int-wrap-unsigned] and
          [int-wrap-all]; the direct route's [Wrap_unsigned] and [Wrap_all]) *)
  | Wrap_all
      (** the older spelling of [Wrapping] with [signed_overflow] [Wraps] *)
[@@deriving yojson]

(* What an operation whose signed result leaves its type's range yields
   (C leaves it undefined) *)
type signed_overflow =
  | Wraps
      (** the two's-complement value, as gcc and clang define it under -fwrapv:
          an answer is about the program built so *)
  | Undefined
      (** undefined behaviour, read as [undefined_behaviour] says: by default
          the execution stops, SV-COMP's reading (a program that traps there has
          the same terminating executions and the same reachable errors, so
          trapping needs no value of its own) *)
  | Arbitrary_value
      (** any value of the type, each to be covered: a YES holds for every
          implementation in which an overflowing operation yields some value of
          its type or ends the program; a NO may rest on such a choice. Both
          routes: the direct route's translation chooses it, llvm2lts's
          [--signed-overflow=arbitrary] on the other, and with [Modulo]
          integers the rewriting's [--wrap-integers=arbitrary] before either *)
[@@deriving yojson]

(* What an execution that reaches undefined behaviour means *)
type undefined_behaviour =
  | Path_stops  (** it is not considered: no violation, and it ends *)
  | Is_violation
      (** from there on anything may happen: a violation under a safety
          question, an execution that does not end under termination (the direct
          route only) *)
  | Three_valued
      (** both readings, each solved by a run of its own, combined into a
          verdict of three values (the direct route only; reach-error safety
          and termination only): [YES] when the property holds with undefined
          behaviour read as anything at all ([Is_violation] answers YES), so
          that it holds however the program is compiled; [NO] when it fails
          with undefined behaviour read as stopping the execution
          ([Path_stops] answers NO), so that it fails on an execution free of
          undefined behaviour and hence under every compilation;
          [UB-DEPENDENT] when [Is_violation] answers NO and [Path_stops] YES:
          it holds when every undefined operation traps and fails under some
          compilation that exploits one; [MAYBE] otherwise.  Exact for the
          undefined operations the translation guards, with the progress rule
          of C11 6.8.5p6 as [progress_rule] says (by default off: no loop is
          assumed to end, clang runs with [-fno-finite-loops]).  With
          [Arbitrary_value] overflow the verdict is about the implementations
          that yield some value of the type at an overflow: the run with
          undefined behaviour read as anything covers every value, and the
          run with it read as stopping chooses one, so that its NO covers
          every value *)
[@@deriving yojson]

(* The forward-progress rule of C11 6.8.5p6: an iteration statement whose
   controlling expression is not a constant expression, and which performs no
   input/output, volatile access, synchronisation or atomic operation, may be
   assumed to terminate *)
type progress_rule =
  | Off
      (** not read: clang runs with [-fno-finite-loops], so no loop may be
          assumed to end and a silently diverging loop is an ordinary infinite
          execution (SV-COMP's and termCOMP's reading) *)
  | Silent_divergence_is_ub
      (** reading (i) of the rule: an execution that stays inside such a
          statement for ever with no observable event is undefined behaviour,
          read as [undefined_behaviour] reads UB.  clang runs without
          [-fno-finite-loops] and the LLVM frontend reads the loops it marks
          [llvm.loop.mustprogress] (its [progress_rule]; calls of the program's
          own functions are inlined first, and a marked loop that still calls
          one is declined).  The direct route with [Is_violation] or
          [Three_valued] only *)
[@@deriving yojson]

(* What a question in an Int reading does when the translation refuses a
   bit operation only bit-vectors translate (an and/or/xor of two variables,
   a shift by a variable amount) *)
type bv_fallback =
  | No_fallback  (** it is declined *)
  | Bit_vector_fallback
      (** the program is rewritten and translated again with [Bit_vector]
          integers, from the rewriting on (whose regions differ), and the
          bit-vector problem is solved: a reading with the same verdicts, the
          values being the IR's two's-complement ones *)
[@@deriving yojson]

(* How long the rewriting's region arrays are *)
type regions =
  | Bounded  (** each of the rewriting's fixed length *)
  | Unbounded_regions
      (** of no length, as the translations read an array, so that no allocation
          can exhaust one (the rewriting's [--unbounded-regions]); not under
          [Bit_vector] integers, where an index wraps *)
[@@deriving yojson]

(* With [Unbounded_regions], what a region's allocation counter does once the
   cells allocated in all no longer fit in an int index *)
type allocation_counter =
  | Cycling
      (** it starts again from 1, so later blocks share indices with live
          ones: an execution that allocates without bound stays infinite, as
          a termination question needs, but one malloc(INT_MAX) in a byte
          region already makes the next block alias it *)
  | Stopping_but_termination
      (** for unreach-call and no-overflow the execution ends where a block
          does not fit (the rewriting's [--allocation-counter-stops]);
          termination keeps [Cycling], which it needs, and no-data-race keeps
          it until measured. The memory-safety and memory-cleanup modes stop
          whatever this says *)
[@@deriving yojson]

(* Whether a loop's reads of an array cell no transition of the loop writes
   are read once before the loop (llvm2lts's [--hoist]), so that proving
   termination needs no invariant about the array: the llvm2lts route only *)
type hoist = Not_hoisted | Hoisted [@@deriving yojson]

(* Which self calls llvm2lts's tail-call elimination turns into loops: the
   llvm2lts route only, and before inlining, so a recursion it leaves is
   declined *)
type tail_recursion =
  | Returned_as_is
      (** a call whose result is returned unchanged ([return f(x);]) *)
  | Accumulated
      (** also a call whose result is added to or multiplied by a value computed
          before the call and then returned ([return n + f(x);]), through an
          accumulator that computes the sum or product in the opposite order:
          the same answers when the integers are unbounded, so only with
          [Unbounded] (llvm2lts's [--tailcallelim-accumulator]) *)
[@@deriving yojson]

(* Whether the control-flow graph clang wrote is simplified before mem2reg
   (llvm2lts's [--simplifycfg], LLVM's simplifycfg without speculating a
   block): the llvm2lts route only.  Its use here is that the rewriting's
   single return point leaves an empty block between a [void] function's
   self call and its return, through which tail-call elimination does not
   look, so [f(x); return;] stays recursion and is declined *)
type control_flow =
  | As_compiled  (** as clang wrote it *)
  | Simplified
      (** empty blocks merged, branches folded; admitted only with [Unbounded]
          integers, the reading it was checked under *)
[@@deriving yojson]

(* How a call of a function the program declares and does not define (one
   of a library it is linked with) is read: llvm2lts's [--external-calls] on
   the llvm2lts route; on the direct route the LLVM frontend's
   [external_calls] of the same name, whatever the frontend's file says, the
   same reading of a function returning an integer or nothing (a
   declared-only variable is not read so there) *)
type external_calls =
  | External_refused  (** the program is declined *)
  | External_no_effect
      (** the default: the call changes nothing the program reads, its result an arbitrary
          value of its type ([nondet_range]), whether it returns being
          [external_return]'s, and a variable declared only has an arbitrary
          initial value (termCOMP's rules: a declared-only function is
          terminating, "ha[s] no side effects, and return[s] a
          non-deterministic value according to the function's return type").
          An assumption about the library: each function and variable read so
          is named on standard error before the answer, which holds only under
          it *)
  | External_havoc
      (** as [External_no_effect], and the call may also write every global
          object -- the program's global variables and the rewriting's region
          arrays, which after the rewriting hold every object a pointer can
          reach -- each getting arbitrary contents: what a library function
          that writes through its pointer arguments or to global state may do.
          A function returning a pointer is still declined.  The direct route
          only *)
[@@deriving yojson]

(* Whether a call read by [External_no_effect] or [External_havoc] returns *)
type external_return =
  | Returns  (** it returns (termCOMP's rules: "considered to be terminating") *)
  | May_not_return
      (** it may also never return (it diverges, or ends the program): a
          termination question fails wherever such a call is reachable *)
[@@deriving yojson]

(* The range of a value the program receives from outside -- a
   [__VERIFIER_nondet_T], an external function's result -- where the integers
   are [Unbounded] (every other reading bounds such a value by its type) *)
type nondet_range =
  | Type_range
      (** a value of its C type's range: termCOMP's rules ("a non-deterministic
          value according to the function's return type") and SV-COMP's ("an
          arbitrary value of the indicated type").  An external function's
          result, whose C signedness the IR does not give, is bounded by both
          ranges of its width, and a NO resting on it is answered MAYBE *)
  | Unconstrained
      (** any integer, whatever its type (the reading of the Athena artifact's
          mathematical-integer mode, and of Ultimate Automizer with "assume
          nondeterministic values are in range" off) *)
[@@deriving yojson]

(* What [__VERIFIER_assume(0)] does when the program declares
   [__VERIFIER_assume] without defining it; a program's own definition (as
   termCOMP's benchmarks give one) is always its meaning *)
type assume =
  | Assume_loops
      (** it loops forever, SV-COMP's rules ("If 'expression' is evaluated to
          '0', then the function loops forever"): under termination such an
          execution is a counterexample *)
  | Assume_exits
      (** it ends the execution as [exit(0)], the definition termCOMP's
          benchmark collection gives the function ("so that termination is
          only checked on traces where all assumptions hold") *)
[@@deriving yojson]

(* How the direct route writes a reduction into a type's range in Int mode
   (the LLVM frontend's [wrap_reduction]); the two mean the same *)
type direct_wrap_reduction =
  | Remainder  (** the remainder, everywhere *)
  | One_period
      (** where the translation's interval analysis places the reduced value
          within one period of the range, the identity or a choice between
          two linear terms (the value or it plus or minus 2^N); the
          remainder elsewhere *)
  | Unguarded_only
      (** in the wrapping reading with [Undefined] signed overflow, reduce
          only an [add], [sub] or [mul] that no [nsw] or [nuw] guard keeps in
          range (C's unsigned arithmetic), as [One_period] writes it, and
          hold every other value as the mathematical reading does (a guarded
          result lies in its range on every execution that continues); under
          any other reading, as [Remainder] (the frontend file's own form) *)
[@@deriving yojson]

(* How a reduction the rewriting places for [Modulo], [Wrapping] and
   [Unbounded]'s Int reading is written on the llvm2lts route (llvm2lts's
   [--wrap-form]); the two mean the same *)
type wrap_form =
  | Wrap_modulo  (** the remainder formula, everywhere *)
  | Wrap_cases
      (** the identity on a value already in its type's range (a constant, a
          reduction, a nondeterministic value of that type, a phi of those) or
          such a value plus or minus a constant that the branches taken to
          reach it keep in range (a counter tested [i < 6] before [i + 1]),
          one test against the range's bound for any other such value plus
          or minus a constant, and at most three cases for any other value
          whose bounds lie within one period of the range (a sum or
          difference of two such values, [0 - x], a reduction into the other
          signedness, which is also read through to the value it reduces);
          the remainder formula elsewhere *)
[@@deriving yojson]

(* How a [float] or [double] value is read: llvm2lts's [--floats] on the
   llvm2lts route; on the direct route [Floats_havoc] sets the LLVM frontend's
   [float_reading] to its [Havoc], the same reading, and [Floats_refused]
   leaves the frontend configuration's own *)
type floats =
  | Floats_refused  (** the program is declined *)
  | Floats_havoc
      (** an arbitrary value: every float operation, comparison of floats and
          conversion to an integer gives an arbitrary value of its type. This
          over-approximates the program, so a YES is an answer and a NO is
          answered MAYBE when the translation held a float. A float in memory is
          still declined *)
[@@deriving yojson]

(* What a termination question assumes of memory safety *)
type memory =
  | Unchecked  (** nothing: the rewriting's plain reading of each access *)
  | Assumed_safe
      (** an execution ends at its first memory-safety violation (the
          rewriting's [--assume-safety]): the verdict is about the executions
          that violate nothing *)
[@@deriving yojson]

(* What printf's %s of a string the program holds does in the rewritten program *)
type print_strings =
  | Read_strings
      (** reads the string up to its 0 and prints it, a character at a time (the
          rewriting's default) *)
  | Skip_outside_safety
      (** prints nothing, for the questions whose rewriting checks neither reads
          nor output (unreach-call, no-overflow, termination; the rewriting's
          [--skip-printed-strings]); the memory-safety, cleanup and data-race
          questions still read it. The reading loop is one a verifier goes round
          once per character *)
[@@deriving yojson]

(* Whether the program's heap allocations may fail *)
type allocation =
  | Never_fails
      (** every call of malloc, calloc and realloc returns a block (the
          rewriting's default) *)
  | May_fail
      (** each of them may also return a null pointer, a failed realloc leaving
          the old block as it was (the rewriting's [--allocation-may-fail]; C
          allows it, and SV-COMP's conventions assume it after SV-COMP 2026).
          alloca and variable-length arrays never fail *)
[@@deriving yojson]

(* Which functions a call through a function pointer may reach. *)
type indirect_calls =
  | Compatible_types
      (** a function whose type is compatible with the pointer's (C11
          6.7.6.3p15); a call of another one is undefined behaviour, and no
          execution that reaches it is considered (the rewriting's default) *)
  | Excess_arguments_dropped
      (** also a function with fewer parameters whose type agrees with the
          pointer's on them, called with the extra arguments dropped, as the
          common calling conventions do (the rewriting's
          [--drop-excess-arguments]).  lazy-cseq's sequentialised programs
          start threads written [void *t()] through a [void *( * )(void * )];
          under [Compatible_types] none of those threads runs *)
[@@deriving yojson]

(* How a memory-safety question checks valid-memtrack *)
type memtrack =
  | Not_checked  (** not at all: valid-deref and valid-free only *)
  | Halting  (** in the executions that end (the rewriting's default) *)
  | Nonterminating_too
      (** also where an execution never ends, as a G property requires *)
[@@deriving yojson]

(* How a memory-safety question's valid-memtrack check guesses its set of
   lost blocks *)
type memtrack_guess =
  | Whole_heap
      (** among every live heap block at once (the rewriting's default) *)
  | By_component
      (** within one strongly connected component of the heap regions' target
          graph at a time, scanning only what can point into it, a heap region
          no root can reach being checked by its block table alone (the
          rewriting's [--memtrack-narrow]) *)
[@@deriving yojson]

(* Which memory-safety violation a memory-safety question asks about.  An
   execution ends at its first violation of any of the three checks, so a NO
   under one check means some execution's first violation is of that check,
   which is the sub-property SV-COMP's FALSE names *)
type memsafety_target =
  | Any_check
      (** a violation of valid-deref, valid-free or valid-memtrack: a NO does
          not say which (the rewriting's [--violation-markers=reach-error]) *)
  | Valid_deref
  | Valid_free
  | Valid_memtrack
      (** that check's violation alone is the error, the other two ending the
          execution (the rewriting's [--violation-markers=split], its marker for
          the check taken as the error event) *)
  | Labelled
      (** a violation of any of the three, each a labelled error event of its
          own (the rewriting's [--violation-markers=split], each marker renamed
          [__coar_error_event_<check>]): the same question as [Any_check], and
          on the direct route a NO whose certificate has a path also says which
          check's error the path reaches. On the llvm2lts route, which has one
          error event, it is [Any_check] *)
[@@deriving yojson]

(* Which preprocessor the rewriting's Frama-C runs on a [.c] input (a [.i]
   one is not preprocessed) *)
type preprocessor =
  | Clang
      (** the [clang] below, so that clang is the only compiler the route runs
      *)
  | Gcc
      (** gcc, Frama-C's default, as the competition scripts' standalone
          rewriting runs it *)
[@@deriving yojson]

(* The solver of the problem the translation states: one of the backends
   that take both of its forms, an LTS (the llvm2lts route, as [-p ltsterm])
   and a muCLP (the direct route, as [-p llvmterm]), or the Printer, which
   prints the problem instead of solving it.  The type is the shared muCLP/LTS
   solver configuration, whose constructors are those of CoAR's solver
   configuration, so that a file of [config/solver/], which names its
   backend, is the nested file as it stands; another backend is refused when
   the configuration is read. *)
module Solver = FixpointSolver.Config

type t = {
  route : route; [@default Direct]
  integers : integers; [@default Wrapping]
      (** by default C's own reading: with [signed_overflow] absent (so
          [Undefined]), unsigned arithmetic and the narrowing and
          sign-changing conversions wrap and a signed overflow ends the
          execution, so a YES holds for every compiler.  The mathematical
          reading bounded by the type's range is no build's reading (an [nsw]
          signed operation is guarded while an unsigned one, which clang never
          flags [nuw], continues with a value outside its range), and [Wraps]
          reads only a [-fwrapv] build *)
  signed_overflow : signed_overflow option; [@default None]
      (** when absent, [Wraps] for [Wrap_all] and [Undefined] otherwise; refused
          where it means nothing or is not built ([reading]).  Absent rather
          than [Some Undefined] by default, since a stated value is refused
          with [Unbounded] integers and contradicts [Wrap_all] *)
  undefined_behaviour : undefined_behaviour; [@default Path_stops]
  progress_rule : progress_rule; [@default Off]
  solver : Solver.t ext_file;
      [@default ExtFile.Filename "./config/solver/muval_yesno.json"]
  llvmfront : string option; [@default None]
      (** the direct route: the LLVM frontend's configuration file; when absent,
          the one for the integers' reading ([./config/llvmfront/modulo.json]
          for [Modulo], [termcomp.json] for [Unbounded], [wrap_all.json] or
          [wrap_unsigned.json] for the wrapping readings, [llvmfront.json]
          otherwise); for a termination question, a file that does not
          inline gets the program's loop-free functions called inside a loop
          inlined (see Pipeline.termination_inlined_passes) *)
  witness : bool; [@default false]
      (** the direct route: also map each loop head to where its loop stands in
          the C program and which C variable each predicate parameter holds, and
          after a YES print, one line per loop head, the invariant the solution
          gives it (for a correctness witness), whatever the LLVM frontend's
          configuration says; under [Three_valued],
          the verdict is decided by the two runs as without [witness], and
          only after a UB-DEPENDENT answer is printed is the run reading
          undefined behaviour as anything started again, under
          [witness_solver], with each undefined operation's failure named as
          an error event: its certificate lines follow the verdict, so the path
          of the answer says which operation it reaches and where (a solver
          configuration that prints certificates is needed for any line) *)
  witness_solver : string option; [@default None]
      (** under [Three_valued] with [witness]: the solver configuration file of
          the run that writes a UB-DEPENDENT answer's certificate (a run of its
          own, started after the verdict is printed); when absent, [solver]'s.
          The verdict runs read [solver], so the verdict is the one without
          [witness] *)
  clang : string; [@default "clang-19"]
      (** clang 19, a path or a name looked up in PATH *)
  preprocessor : preprocessor; [@default Clang]
  framac_share : string option; [@default None]
      (** Frama-C's share directory (machine descriptions, headers), for a
          Frama-C that is no longer where it was installed, such as one carried
          in an archive; when absent, where it was installed *)
  regions : regions; [@default Bounded]
  allocation_counter : allocation_counter; [@default Cycling]
  hoist : hoist; [@default Not_hoisted]
  tail_recursion : tail_recursion; [@default Returned_as_is]
  control_flow : control_flow; [@default As_compiled]
  external_calls : external_calls; [@default External_no_effect]
  external_return : external_return; [@default Returns]
  nondet_range : nondet_range; [@default Type_range]
  assume : assume; [@default Assume_loops]
  floats : floats; [@default Floats_refused]
  wrap_form : wrap_form; [@default Wrap_cases]
      (** the two forms mean the same, and the field acts only on the
          llvm2lts route; on the FSE 2022 programs under [Modulo] with [Wraps]
          the case form let the solver answer more programs, since a reduction
          of a value already in range costs no remainder term, and on the
          programs whose translation it changes under [Auto] it answered as
          many.  It is not better on every program: one FSE 2022 program under
          [Modulo] was answered less often with it *)
  direct_wrap_reduction : direct_wrap_reduction; [@default Unguarded_only]
      (** the direct route's form of [wrap_form]: under the wrapping readings
          every [add], [sub], [mul] result and every load is reduced, and
          [Modulo] reduces the rewriting's wraps; passed to the LLVM frontend
          as [wrap_reduction] ([One_period_all], [Unguarded_only]) whatever
          its file says, except [Remainder], which leaves the file's own, and
          [Unguarded_only] outside the wrapping reading with [Undefined],
          where it too leaves the file's own.  [Unguarded_only] by default:
          the same meaning as reducing every value, with the problem as
          small as the mathematical reading's (on termination programs,
          nearly every answer the remainder everywhere lost came back, at
          the mathematical reading's median time) *)
  memory : memory; [@default Unchecked]
      (** [-p cterm]; the termination side of [-p ctermmemsafe] always assumes
          it *)
  allocation : allocation; [@default Never_fails]
  indirect_calls : indirect_calls; [@default Compatible_types]
  print_strings : print_strings; [@default Read_strings]
  memtrack : memtrack; [@default Halting]
      (** [-p cmemsafe] and the safety side of [-p ctermmemsafe] *)
  memtrack_guess : memtrack_guess; [@default Whole_heap]
      (** [-p cmemsafe] and the safety side of [-p ctermmemsafe], when
          valid-memtrack is checked *)
  memsafety_target : memsafety_target; [@default Any_check]
      (** [-p cmemsafe]: which check's violation is the error; the safety side
          of [-p ctermmemsafe] always asks [Any_check] *)
  overflow_lines : int list; [@default []]
      (** [-p cnooverflow]: when not empty, only the signed operations on these
          input lines are checked, and an overflow on another line ends the
          execution, so [NO] says an overflow on a listed line is reachable
          with none before it.  Used to find which of several operations a
          violation is at; [[]] checks every operation *)
  bv_fallback : bv_fallback; [@default No_fallback]
  clang_flags : string list; [@default []]
      (** further options for clang's compilation of the rewritten program, such
          as [-fbracket-depth=4096] for a program nesting blocks deeper than
          clang's default limit *)
  safety_wait_s : int option; [@default None]
      (** [-p ctermmemsafe]: seconds after this run starts past which a
          termination answer no longer waits for the safety side and is the
          answer; when absent it waits for that side to end *)
  eva_timeout_s : int; (* wallclock-ok: Eva has no work budget *) [@default 15]
      (** [Auto]: past this many seconds the rewriting's value analysis is given
          up, and the program is rewritten again without it (every reduction
          kept, the reading still chosen). On SV-COMP tasks whose analysis at
          level 5 had not finished in 60 s, 81% finish within 15 s at level 1
          and 90% within 60 s; on the others it takes under a second *)
  eva_precision : int; [@default 1]
      (** [Auto]: the precision level, 0 to 11, the rewriting's value analysis
          runs at (Frama-C's [-eva-precision]). Every level is sound: the
          analysis covers every execution, so a reduction is left out only where
          it cannot change a value. The levels are not ordered on every
          expression; a lower one is faster and usually keeps more reductions *)
  work_dir : string option; [@default None]
      (** where the intermediate files are written and left; when absent, a
          directory of this process's own, removed once the problem to solve has
          been read *)
}
[@@deriving yojson]

(* [reading cfg]: the representation and the reading of signed overflow
   [cfg] states, the older spellings [Wrap_unsigned] and [Wrap_all] read as
   [Wrapping] with [Undefined] and with [Wraps].  Contract: the
   representation returned is never [Wrap_unsigned] nor [Wrap_all]; the
   signed overflow is [None] exactly for [Unbounded], which has no range to
   leave.  Refused, with the reason:
   - any [signed_overflow] with [Unbounded];
   - a [signed_overflow] that contradicts an older spelling;
   - [Wraps] with [Auto] (the rewriting's choice of reading excludes its
     wrap-around of signed arithmetic, and neither of its choices,
     bit-vectors or reductions placed where a value may leave its range,
     is one representation to switch to).
   [Wraps] with [Mathematical] reads the integers as [Wrapping]: the
   mathematical reading has no wrap-around, so wrapping needs the reduction
   the wrapping representation makes ([wraps_mathematical] says when this
   happens, for the caller's note).
   - [Is_violation] and [Three_valued] on the llvm2lts route, which
     implements neither ([Arbitrary_value] it implements);
   - [progress_rule] [Silent_divergence_is_ub] other than on the direct
     route with [Is_violation] or [Three_valued].
   [Three_valued] with [Arbitrary_value] is accepted: its run with
   undefined behaviour read as stopping chooses the overflowing operation's
   value angelically (the LLVM frontend's [value_choice] [Angelic]), so that
   the dual whose validity is its NO covers every value. *)
let reading cfg =
  let open Or_error in
  let stated = cfg.signed_overflow in
  let name so =
    match so with
    | Wraps -> "Wraps"
    | Undefined -> "Undefined"
    | Arbitrary_value -> "Arbitrary_value"
  in
  (match (cfg.integers, stated) with
    | Unbounded, None -> return (Unbounded, None)
    | Unbounded, Some so ->
        error_string
          (sprintf
             "Athena: signed_overflow %s with integers Unbounded: unbounded \
              integers have no range to overflow"
             (name so))
    | Wrap_unsigned, (None | Some Undefined) -> return (Wrapping, Some Undefined)
    | Wrap_all, (None | Some Wraps) -> return (Wrapping, Some Wraps)
    | ((Wrap_unsigned | Wrap_all) as old), Some so ->
        error_string
          (sprintf
             "Athena: signed_overflow %s contradicts integers %s, which states \
              %s; write integers Wrapping"
             (name so)
             (match old with Wrap_all -> "Wrap_all" | _ -> "Wrap_unsigned")
             (match old with Wrap_all -> "Wraps" | _ -> "Undefined"))
    | Mathematical, Some Wraps -> return (Wrapping, Some Wraps)
    | Auto, Some Wraps ->
        error_string
          "Athena: signed_overflow Wraps with integers Auto: the rewriting's \
           choice of reading excludes its wrap-around of signed arithmetic; \
           use integers Modulo, Wrapping or Bit_vector"
    | ((Mathematical | Modulo | Bit_vector | Auto | Wrapping) as ints), so ->
        return (ints, Some (Option.value so ~default:Undefined)))
  >>= fun ((_, so) as result) ->
  match (cfg.route, so, cfg.undefined_behaviour) with
  | Llvm2lts, _, Is_violation ->
      error_string
        "Athena: undefined_behaviour Is_violation is implemented on the direct \
         route only (route Direct)"
  | Llvm2lts, _, Three_valued ->
      error_string
        "Athena: undefined_behaviour Three_valued is implemented on the direct \
         route only (route Direct)"
  | _ when (match (cfg.progress_rule, cfg.route, cfg.undefined_behaviour) with
            | Off, _, _ | Silent_divergence_is_ub, Direct, (Is_violation | Three_valued) -> false
            | Silent_divergence_is_ub, _, _ -> true) ->
      error_string
        "Athena: progress_rule Silent_divergence_is_ub is read on the direct \
         route with undefined_behaviour Is_violation or Three_valued only (with \
         Path_stops alone a run would read a silently diverging loop as ended \
         and answer a termination question for the trapping builds only)"
  | _ -> return result

(* Whether [reading cfg] switches the representation from [Mathematical]
   to [Wrapping] because signed overflow wraps. *)
let wraps_mathematical cfg =
  match (cfg.integers, cfg.signed_overflow) with
  | Mathematical, Some Wraps -> true
  | _ -> false

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  let open Or_error in
  (if cfg.eva_timeout_s > 0 then return ()
   else
     error_string
       (sprintf "eva_timeout_s must be positive (got %d)" cfg.eva_timeout_s))
  >>= fun () ->
  (if 0 <= cfg.eva_precision && cfg.eva_precision <= 11 then return ()
   else
     error_string
       (sprintf "eva_precision must be 0 to 11 (got %d)" cfg.eva_precision))
  >>= fun () ->
  reading cfg >>= fun _ ->
  (match (cfg.tail_recursion, cfg.route, cfg.integers) with
    | Returned_as_is, _, _ | Accumulated, Llvm2lts, Unbounded -> return ()
    | Accumulated, _, _ ->
        error_string
          "tail_recursion Accumulated is read on the Llvm2lts route with \
           Unbounded integers only")
  >>= fun () ->
  (match (cfg.control_flow, cfg.route, cfg.integers) with
    | As_compiled, _, _ | Simplified, Llvm2lts, Unbounded -> return ()
    | Simplified, _, _ ->
        error_string
          "control_flow Simplified is read on the Llvm2lts route with \
           Unbounded integers only")
  >>= fun () ->
  Solver.load_ext_file cfg.solver >>= fun solver -> Ok { cfg with solver }

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "Athena"
  let instantiate = instantiate_ext_files
end)
