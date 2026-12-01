(* The whole translation of one input file: read and check the module, run
   the passes, check what is left against the allow-list, and translate
   main. *)

type options = {
  data_model : Reader.data_model option;  (** None: read from the module *)
  passes : Passes.options;
  mode : Lts.mode;
  property : Translate.property;
  unbounded_nondet : bool;
      (** in int and int-bitwise: integers are unbounded, a
          __VERIFIER_nondet_T still one of T's range when its name gives T
          (termCOMP's reading) *)
  nondet_any : bool;
      (** with [unbounded_nondet]: every __VERIFIER_nondet_T and external
          result is any integer, whatever its type *)
  assume_exits : bool;
      (** a declared-only __VERIFIER_assume(0) ends the execution rather
          than looping forever *)
  external_may_not_return : bool;
      (** with [external_no_effect]: such a call may also never return *)
  hoist : bool;
      (** move loop-invariant array reads out of their loops (Hoist) *)
  signed_overflow_stops : bool;
      (** in int and int-bitwise: a signed overflow (nsw, INT_MIN / -1, the
          absolute value of INT_MIN) is UB and stops the execution, as in bv
          and int-wrap-unsigned, rather than going on with the mathematical
          value *)
  signed_overflow_arbitrary : bool;
      (** in bv, int-wrap-unsigned and the bounded int and int-bitwise: a
          signed overflow (nsw, INT_MIN / -1 and INT_MIN % -1, the absolute
          value of INT_MIN) yields an arbitrary value of its type rather than
          stopping the execution, and a left shift clang's shift-base check
          rejects does too (Passes.havoc_rejected_shifts) *)
  wrap_cases : bool;
      (** in int and int-bitwise: Ptr2Arr's reductions of values already in
          range are the identity, of such a value plus or minus a constant a
          test against one bound, and of any other value whose bounds lie
          within one period of the range at most three cases by those bounds
          (Translate.wrap_route), rather than the remainder formula *)
  floats_havoc : bool;
      (** a [float] or [double] SSA value is held and arbitrary: every float
          operation, comparison of floats and conversion to an integer gives
          an arbitrary value of its type (Ir.floats_held).  The output then
          over-approximates the program: a YES holds of the program, a NO
          need not.  Floats in memory are still refused *)
  external_no_effect : bool;
      (** a call of a function the module declares only (and that is not
          modelled) returns and changes nothing, its result a fresh value
          (Scope.External), instead of being refused; the names read so
          are [assumed_externals] after [run] *)
  dump_ll : string option;
      (** where to print the module after the passes, also when a step
          rejects it *)
}

let default ~mode ~property =
  {
    data_model = None;
    passes = Passes.default;
    mode;
    property;
    unbounded_nondet = false;
    nondet_any = false;
    assume_exits = false;
    external_may_not_return = false;
    hoist = false;
    signed_overflow_stops = false;
    signed_overflow_arbitrary = false;
    wrap_cases = false;
    floats_havoc = false;
    external_no_effect = false;
    dump_ll = None;
  }

(* Converting the accumulator form computes the sum or product in the
   opposite order.  That gives the same answers exactly when the add or mul
   is read as a total, associative and commutative operation without a
   guard: in Int and Int Bitwise mode, where nsw is not read.  It is admitted
   only with the integers unbounded (termCOMP's reading of C), where that is
   also the C program's own arithmetic; in BV and Wrap_unsigned mode nsw is
   a guard, and reordering moves the point where it stops a path. *)
let check_accumulator options =
  if options.passes.Passes.accumulator_recursion then
    if not options.passes.tail_call_elimination then
      Some "the accumulator form needs tail-call elimination"
    else
      match options.mode with
      | Lts.Int (Plain | Bitwise) when options.unbounded_nondet -> None
      | _ ->
          Some
            "the accumulator form is admitted only with unbounded integers \
             (int or int-bitwise with unbounded nondeterministic values)"
  else None

(* --signed-overflow=stops is read in Int Plain and Bitwise with the
   integers bounded by their types: in BV and Wrap_unsigned mode signed
   overflow stops anyway, in Wrap_all it wraps, and unbounded integers have
   no range to leave. *)
let check_signed_overflow options =
  if options.signed_overflow_stops && options.signed_overflow_arbitrary then
    Some "a signed overflow cannot both stop the execution and yield a value"
  else if options.signed_overflow_stops then
    match options.mode with
    | Lts.Int (Plain | Bitwise) when not options.unbounded_nondet -> None
    | _ ->
        Some
          "--signed-overflow=stops is admitted only with --mode int or \
           int-bitwise and integers bounded by their types (without \
           --unbounded-nondet)"
  else if options.signed_overflow_arbitrary then
    (* an arbitrary value needs a range to draw it from and a breach to
       draw it at: int-wrap-all defines signed overflow as wrapping, and
       unbounded integers have no range *)
    match options.mode with
    | Lts.Int Wrap_all ->
        Some
          "--signed-overflow=arbitrary is not admitted with --mode \
           int-wrap-all, which defines signed overflow as wrapping"
    | Lts.Int (Plain | Bitwise) when options.unbounded_nondet ->
        Some
          "--signed-overflow=arbitrary is not admitted with \
           --unbounded-nondet: unbounded integers have no range to leave"
    | Lts.Bv | Lts.Int (Plain | Bitwise | Wrap_unsigned) -> None
  else None

let check_options options =
  match check_accumulator options with
  | Some _ as reason -> reason
  | None -> check_signed_overflow options

(* The external functions the last [run] read as returning without effect
   (options.external_no_effect), in the order first met: an answer about
   the output holds under that assumption about each of them. *)
let assumed_externals = Scope.assumed_externals

(* The variables the last [run] read as the library's, declared only and
   with an arbitrary initial value (options.external_no_effect) *)
let assumed_external_variables = Scope.assumed_external_variables

(* Whether the last [run] held a float value (options.floats_havoc): its
   output then over-approximates the program, and a NO of it is not one of
   the program *)
let floats_held_in_output = Ir.floats_seen

(* Whether the last [run] bounded an external function's result by the union
   of both ranges of its width (Ir.externals_widened): a NO of its output is
   then not one of the program either *)
let externals_widened_in_output = Ir.externals_widened

(* [report_fatal] reports a fatal LLVM error and ends the process (default:
   the standalone tool's report and exit code). *)
let rec run ?report_fatal options path =
  Scope.start_run ~external_no_effect:options.external_no_effect;
  Ir.start_run ~floats_held:options.floats_havoc;
  Fun.protect
    ~finally:(fun () ->
      Scope.finish_run ();
      Ir.finish_run ())
    (fun () -> run_checked ?report_fatal options path)

and run_checked ?report_fatal options path =
  match check_options options with
  | Some reason -> Error (Outcome.Input_error reason)
  | None ->
  Reader.install_fatal_error_handler ?report:report_fatal ();
  let ctx = Llvm.create_context () in
  let result =
    match Reader.read ?data_model:options.data_model ctx path with
    | exception Outcome.Stop failure -> Error failure
    | { llmodule; _ } ->
        let dump () =
          Option.iter (fun file -> Llvm.print_module file llmodule) options.dump_ll
        in
        let result =
          match
            if options.signed_overflow_arbitrary then Passes.havoc_rejected_shifts llmodule;
            Passes.run options.passes llmodule;
            Allowlist.check llmodule;
            let lts =
              Translate.translate ~mode:options.mode ~property:options.property
                ~unbounded_nondet:options.unbounded_nondet
                ~nondet_any:options.nondet_any ~assume_exits:options.assume_exits
                ~external_may_not_return:options.external_may_not_return
                ~signed_overflow_stops:options.signed_overflow_stops
                ~signed_overflow_arbitrary:options.signed_overflow_arbitrary
                ~wrap_cases:options.wrap_cases llmodule
            in
            if options.hoist then Hoist.run lts else lts
          with
          | lts -> Ok lts
          | exception Outcome.Stop failure -> Error failure
        in
        dump ();
        Llvm.dispose_module llmodule;
        result
  in
  Llvm.dispose_context ctx;
  result
