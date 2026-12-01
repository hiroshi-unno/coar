(* The standalone llvm2lts command.  Exit codes: 0 on success, then one per
   kind of failure (Outcome.exit_code); the failure's one-line reason goes to
   stderr. *)

open Llvm2lts

let usage = "usage: llvm2lts [options] INPUT.ll|INPUT.bc"

let () =
  let input = ref None in
  let data_model = ref None in
  let dump_ll = ref None in
  let mode = ref Lts.Bv in
  let property = ref Translate.Unreach_call in
  let unbounded_nondet = ref false in
  let nondet_any = ref false in
  let assume_exits = ref false in
  let external_may_not_return = ref false in
  let hoist = ref false in
  let external_no_effect = ref false in
  let floats_havoc = ref false in
  let wrap_cases = ref false in
  let signed_overflow_stops = ref false in
  let signed_overflow_arbitrary = ref false in
  let output = ref None in
  let passes = ref Passes.default in
  let switch name ~default what set =
    ( "--" ^ name,
      Arg.Symbol ([ "yes"; "no" ], fun v -> passes := set !passes (v = "yes")),
      Printf.sprintf " %s (default: %s)" what (if default then "yes" else "no")
    )
  in
  let spec =
    [
      switch "simplifycfg" ~default:false "run simplifycfg before mem2reg"
        (fun p b -> { p with simplifycfg = b });
      switch "licm" ~default:false "run licm after mem2reg" (fun p b ->
          { p with licm = b });
      switch "tailcallelim" ~default:true
        "turn `return f(x);` self recursion into loops" (fun p b ->
          { p with tail_call_elimination = b });
      switch "tailcallelim-accumulator" ~default:false
        "also turn `return n + f(x);` and `return n * f(x);` into loops \
         with an accumulator (only with --unbounded-nondet)" (fun p b ->
          { p with accumulator_recursion = b });
      switch "inline" ~default:true
        "check that no recursion is left and inline every call" (fun p b ->
          { p with inline = b });
      ( "--data-model",
        Arg.Symbol
          ( [ "ILP32"; "LP64" ],
            fun s ->
              data_model :=
                Some (if s = "ILP32" then Reader.ILP32 else Reader.LP64) ),
        " the task's data model; the input must have been compiled for it" );
      ( "--mode",
        Arg.Symbol
          ( [ "bv"; "int"; "int-bitwise"; "int-wrap-unsigned"; "int-wrap-all" ],
            fun m ->
              mode :=
                match m with
                | "int" -> Lts.Int Plain
                | "int-bitwise" -> Lts.Int Bitwise
                | "int-wrap-unsigned" -> Lts.Int Wrap_unsigned
                | "int-wrap-all" -> Lts.Int Wrap_all
                | _ -> Lts.Bv ),
        " integers as bit-vectors (bv, the default) or as mathematical \
         integers: without wrap-around or bit operations (int), with bit \
         operations in infinite two's complement (int-bitwise), wrapping \
         as unsigned with signed overflow assumed away (int-wrap-unsigned), \
         or wrapping as unsigned and as signed (int-wrap-all)" );
      ( "--property",
        Arg.Symbol
          ( [ "unreach-call"; "termination" ],
            fun p ->
              property :=
                if p = "termination" then Translate.Termination
                else Translate.Unreach_call ),
        " the property the output is for (default: unreach-call)" );
      ( "--hoist",
        Arg.Symbol ([ "yes"; "no" ], fun v -> hoist := v = "yes"),
        " read an array cell no transition of a loop writes once before the \
         loop, rather than in every iteration (default: no)" );
      ( "--external-calls",
        Arg.Symbol ([ "refuse"; "no-effect" ], fun v -> external_no_effect := v = "no-effect"),
        " a call of a function the input declares and does not define \
         (outside the modelled library functions): refused (refuse, the \
         default), or read as returning and changing nothing, its result \
         any value of its type (no-effect); each function read so is named \
         on stderr, since an answer holds only under that assumption" );
      ( "--signed-overflow",
        Arg.Symbol
          ( [ "continues"; "stops"; "arbitrary" ],
            fun v ->
              signed_overflow_stops := v = "stops";
              signed_overflow_arbitrary := v = "arbitrary" ),
        " what a signed overflow (an add, sub, mul or shl with nsw leaving \
         the signed range, INT_MIN / -1 and INT_MIN % -1, the absolute value \
         of INT_MIN) does.  With --mode int or int-bitwise: the execution \
         goes on with the mathematical value (continues, the default), or it \
         is undefined behaviour and the execution stops there (stops), as in \
         bv and int-wrap-unsigned.  In every mode but int-wrap-all and \
         --unbounded-nondet: it yields an arbitrary value of its type, each \
         choice an execution of its own (arbitrary): any vector in bv, any \
         representative in int-wrap-unsigned, any value of the signed range \
         in int and int-bitwise; so does a left shift that clang's \
         -fsanitize=shift-base -fsanitize-trap=shift-base check rejects, \
         which the input must have been compiled with for its shifts to be \
         read so.  A YES then holds for every implementation in which such \
         an operation yields some value of its type or ends the program; a \
         NO may rest on a chosen value.  stops and continues are not for an \
         input whose signed wrap-around the rewriting has made explicit \
         (Ptr2Arr's --wrap-integers=all)" );
      ( "--wrap-form",
        Arg.Symbol ([ "modulo"; "cases" ], fun v -> wrap_cases := v = "cases"),
        " with --mode int or int-bitwise, how a reduction of Ptr2Arr's \
         --wrap-integers into its type's range is written: the remainder \
         formula (modulo, the default), or the identity on a value already \
         in range (a constant, a reduction, a nondet of that type) and one \
         test against the bound for such a value plus or minus a constant \
         (cases).  The two mean the same" );
      ( "--floats",
        Arg.Symbol ([ "refuse"; "havoc" ], fun v -> floats_havoc := v = "havoc"),
        " a float or double value: refused (refuse, the default), or \
         arbitrary (havoc): every float operation, comparison of floats and \
         conversion to an integer gives an arbitrary value of its type.  The \
         output then over-approximates the program, so a NO (a reachable \
         error, a non-terminating execution) of it is not one of the program; \
         stderr says so.  Floats in memory are refused either way" );
      ( "--unbounded-nondet",
        Arg.Set unbounded_nondet,
        " with --mode int or int-bitwise: arithmetic is read on mathematical \
         integers (no result is brought into a type's range), while a \
         __VERIFIER_nondet_T still returns a value of T's range, and any \
         integer when the name does not give T, as termCOMP's C semantics \
         reads them" );
      ( "--nondet-range",
        Arg.Symbol ([ "type"; "any" ], fun v -> nondet_any := v = "any"),
        " with --unbounded-nondet: a __VERIFIER_nondet_T, and the result of \
         an external function read by --external-calls=no-effect, is a value \
         of its type's range (type, the default: termCOMP's and SV-COMP's \
         rules) or any integer whatever its type (any)" );
      ( "--assume",
        Arg.Symbol ([ "loop"; "exit" ], fun v -> assume_exits := v = "exit"),
        " what __VERIFIER_assume(0) does when the input declares \
         __VERIFIER_assume without defining it: loops forever (loop, the \
         default: SV-COMP's rules) or ends the execution as exit(0) does \
         (exit: termCOMP's definition).  An input's own definition is always \
         its meaning" );
      ( "--external-return",
        Arg.Symbol
          ([ "returns"; "may-not-return" ], fun v -> external_may_not_return := v = "may-not-return"),
        " with --external-calls=no-effect: a call of an external function \
         returns (returns, the default) or may also never return \
         (may-not-return), so that under termination such a call is a \
         non-terminating execution" );
      ( "-o",
        Arg.String (fun path -> output := Some path),
        "FILE write the T2 output to FILE (default: standard output)" );
      ( "--dump-ll",
        Arg.String (fun path -> dump_ll := Some path),
        "FILE write the module as llvm2lts last held it to FILE" );
    ]
  in
  let set_input path =
    match !input with
    | None -> input := Some path
    | Some _ -> raise (Arg.Bad "more than one input file")
  in
  (try Arg.parse_argv Sys.argv (Arg.align spec) set_input usage with
  | Arg.Bad message | Arg.Help message ->
      let help = String.starts_with ~prefix:"usage:" message in
      (if help then print_string else prerr_string) message;
      exit (if help then 0 else Outcome.exit_code (Input_error "")));
  let path =
    match !input with
    | Some path -> path
    | None ->
        prerr_endline usage;
        exit (Outcome.exit_code (Input_error ""))
  in
  (match (!unbounded_nondet, !mode) with
  | true, (Lts.Bv | Lts.Int (Wrap_unsigned | Wrap_all)) ->
      (* a wrapping mode holds every value as a representative in [0, 2^N),
         and a bit-vector has its width: neither has an unbounded value *)
      prerr_endline "--unbounded-nondet is used only with --mode int or int-bitwise";
      exit (Outcome.exit_code (Input_error ""))
  | _ -> ());
  let options =
    {
      Pipeline.data_model = !data_model;
      passes = !passes;
      mode = !mode;
      property = !property;
      unbounded_nondet = !unbounded_nondet;
      nondet_any = !nondet_any;
      assume_exits = !assume_exits;
      external_may_not_return = !external_may_not_return;
      hoist = !hoist;
      floats_havoc = !floats_havoc;
      wrap_cases = !wrap_cases;
      signed_overflow_stops = !signed_overflow_stops;
      signed_overflow_arbitrary = !signed_overflow_arbitrary;
      external_no_effect = !external_no_effect;
      dump_ll = !dump_ll;
    }
  in
  match Pipeline.run options path with
  | Ok lts -> (
      if Pipeline.floats_held_in_output () then
        prerr_endline
          "assumption: float values are read as arbitrary (--floats=havoc); a NO of the output is not one of the program";
      if Pipeline.externals_widened_in_output () then
        prerr_endline
          "assumption: an external function's result is read in the union of the signed and the unsigned range of its width; a NO of the output is not one of the program";
      List.iter
        (Printf.eprintf
           "assumption: the external function %s returns and changes nothing (--external-calls=no-effect)\n")
        (Pipeline.assumed_externals ());
      List.iter
        (Printf.eprintf
           "assumption: the external variable %s has an arbitrary initial value that only the program changes (--external-calls=no-effect)\n")
        (Pipeline.assumed_external_variables ());
      let text = Lts.to_t2 lts in
      match !output with
      | None -> print_string text
      | Some path -> Out_channel.with_open_text path (fun oc -> output_string oc text))
  | Error failure ->
      prerr_endline (Outcome.to_string failure);
      exit (Outcome.exit_code failure)
