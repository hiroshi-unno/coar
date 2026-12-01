(* The LTS translation with llvm2lts linked in (see llvm2ltsEntry.mli). *)

let available = true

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
  | Failed of string

(* llvm2lts's modules are named in full: this library has a [Pipeline] of
   its own, which an [open] would leave the build to confuse with
   llvm2lts's *)
let translate ?(unbounded_nondet = false) ?(nondet_any = false) ?(assume_exits = false)
    ?(external_may_not_return = false) ?(signed_overflow_stops = false)
    ?(signed_overflow_arbitrary = false) ?(hoist = false)
    ?(accumulator_recursion = false) ?(simplifycfg = false) ?(external_no_effect = false)
    ?(floats_havoc = false) ?(wrap_cases = false) ~data_model ~mode ~property path =
  let options =
    {
      (Llvm2lts.Pipeline.default
         ~mode:
           (match mode with
           | Bv -> Llvm2lts.Lts.Bv
           | Int -> Llvm2lts.Lts.Int Plain
           | Int_bitwise -> Llvm2lts.Lts.Int Bitwise
           | Int_wrap_unsigned -> Llvm2lts.Lts.Int Wrap_unsigned
           | Int_wrap_all -> Llvm2lts.Lts.Int Wrap_all)
         ~property:
           (match property with
           | Unreach_call -> Llvm2lts.Translate.Unreach_call
           | Termination -> Llvm2lts.Translate.Termination))
      with
      Llvm2lts.Pipeline.data_model =
        Some
          (match data_model with
          | LP64 -> Llvm2lts.Reader.LP64
          | ILP32 -> Llvm2lts.Reader.ILP32);
      unbounded_nondet;
      nondet_any;
      assume_exits;
      external_may_not_return;
      signed_overflow_stops;
      signed_overflow_arbitrary;
      hoist;
      external_no_effect;
      floats_havoc;
      wrap_cases;
      passes =
        {
          Llvm2lts.Passes.default with
          Llvm2lts.Passes.accumulator_recursion;
          simplifycfg;
        };
    }
  in
  (* The standalone llvm2lts stops with a status for any exception that
     escapes it, and the competition script reads that as MAYBE; in this
     process the same exception would end the whole run without an answer.
     A timeout or an interrupt still escapes. *)
  (* a fatal LLVM error is reported in CoAR's own form (one [error: ] line,
     status 1), not with the standalone tool's exit code *)
  let report_fatal failure =
    prerr_endline ("error: " ^ Llvm2lts.Outcome.to_string failure);
    Common.ProcessExit.exit 1
  in
  match Llvm2lts.Pipeline.run ~report_fatal options path with
  | Ok lts ->
      let assumptions =
        List.map
          (fun name ->
            if external_may_not_return then
              Printf.sprintf
                "the external function %s returns or never returns, and changes nothing \
                 (external_calls External_no_effect, external_return May_not_return)"
                name
            else
              Printf.sprintf
                "the external function %s returns and changes nothing (external_calls External_no_effect)"
                name)
          (Llvm2lts.Pipeline.assumed_externals ())
        @ List.map
            (Printf.sprintf
               "the external variable %s has an arbitrary initial value that only the program \
                changes (external_calls External_no_effect)")
            (Llvm2lts.Pipeline.assumed_external_variables ())
      in
      Ok
        (T2
           {
             text = Llvm2lts.Lts.to_t2 lts;
             floats_held = Llvm2lts.Pipeline.floats_held_in_output ();
             externals_widened = Llvm2lts.Pipeline.externals_widened_in_output ();
             assumptions;
           })
  | Error failure -> Ok (Failed (Llvm2lts.Outcome.to_string failure))
  | exception exn when not (Common.Timer.is_async exn) ->
      Ok (Failed ("INTERNAL_ERROR: " ^ Printexc.to_string exn))
