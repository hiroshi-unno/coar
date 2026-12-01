(** The LTS translation of Athena's route: llvm2lts (lib/llvm2lts), which
    translates LLVM IR to a labelled transition system in the T2 format,
    linked into this executable.  A build of CoAR without LLVM 19's OCaml
    bindings has the stub (llvm2ltsEntry.none.ml): [available] is false and
    [translate] refuses. *)

val available : bool

(** how the IR's integers are read: as bit-vectors, as mathematical
    integers without bitwise operations, with bitwise operations in infinite
    two's complement, or as C reads them (every value its unsigned
    representative, unsigned arithmetic wrapping, a signed overflow stopping
    the execution: llvm2lts's int-wrap-unsigned), or so with signed
    arithmetic wrapping too (llvm2lts's int-wrap-all, gcc's -fwrapv) *)
type mode = Bv | Int | Int_bitwise | Int_wrap_unsigned | Int_wrap_all

type property = Unreach_call | Termination
type data_model = LP64 | ILP32

type answer =
  | T2 of {
      text : string;
      floats_held : bool;
      externals_widened : bool;
      assumptions : string list;
    }
      (** the translation, as the text of a T2 file; whether it held a
          float value ([floats_havoc]), and whether it bounded an external
          function's result by both ranges of its width (its C signedness
          not being known), either of which makes it over-approximate the
          program; and the assumptions it rests on, one line each
          ([external_no_effect]) *)
  | Failed of string
      (** the input is outside what the translation supports, is not a
          valid input, or the translation failed: an ordinary answer, MAYBE,
          with the reason *)

val translate :
  ?unbounded_nondet:bool ->
  ?nondet_any:bool ->
  ?assume_exits:bool ->
  ?external_may_not_return:bool ->
  ?signed_overflow_stops:bool ->
  ?signed_overflow_arbitrary:bool ->
  ?hoist:bool ->
  ?accumulator_recursion:bool ->
  ?simplifycfg:bool ->
  ?external_no_effect:bool ->
  ?floats_havoc:bool ->
  ?wrap_cases:bool ->
  data_model:data_model ->
  mode:mode ->
  property:property ->
  string ->
  answer Core.Or_error.t
(** [translate ~data_model ~mode ~property path] translates the [.ll] or
    [.bc] file [path], which must have been compiled for [data_model], with
    the standalone llvm2lts's defaults for every other choice but two:
    [unbounded_nondet] (default false) reads the integers as unbounded, a
    [__VERIFIER_nondet_T] still one of T's range, in an Int mode only
    (llvm2lts's [--unbounded-nondet]); with it [nondet_any] (default false)
    reads every nondeterministic value and external result as any integer
    ([--nondet-range=any]); [assume_exits] (default false) reads a
    declared-only [__VERIFIER_assume(0)] as ending the execution rather than
    looping ([--assume=exit]); [external_may_not_return] (default false) lets
    an external call also never return ([--external-return=may-not-return]); [signed_overflow_stops] (default false) reads a
    signed overflow in the Int mode as undefined behaviour that stops the
    execution, with bounded integers only ([--signed-overflow=stops]);
    [signed_overflow_arbitrary] (default false) reads it, in every mode but
    [Int_wrap_all] and with bounded integers, as yielding an arbitrary value
    of its type, a left shift clang's shift-base check rejects included
    ([--signed-overflow=arbitrary]); [hoist] (default false) reads a loop's reads of an
    array cell the loop never writes once before it ([--hoist=yes]);
    [accumulator_recursion] (default false) also turns [return n + f(x);]
    and [return n * f(x);] into loops, admitted with [unbounded_nondet] in
    an Int mode only ([--tailcallelim-accumulator=yes]); [simplifycfg]
    (default false) runs LLVM's simplifycfg, without speculation, before
    mem2reg ([--simplifycfg=yes]); [external_no_effect] (default false) reads
    a call of a function declared only as returning and changing nothing,
    and a variable declared only as having an arbitrary initial value
    ([--external-calls=no-effect]); [floats_havoc] (default false) reads
    every float value as arbitrary ([--floats=havoc]); [wrap_cases] (default
    false) writes the rewriting's reductions of values in range as the
    identity or one test ([--wrap-form=cases]). *)
