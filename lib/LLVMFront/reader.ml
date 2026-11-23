(* Reading the input, shared with the other LLVM frontend (LLVMBind.Reader);
   only the report of a fatal LLVM error is this frontend's own. *)

include LLVMBind.Reader

let install_fatal_error_handler () =
  install_fatal_error_handler (fun failure ->
      (* CoAR's own form for a failure it reports in words: one [error: ] line
         and status 1 (main.ml) *)
      prerr_endline ("error: " ^ Outcome.to_string failure);
      Common.ProcessExit.exit 1)

(* The parse runs under CoAR's timer: its clean-up must run even when the
   timeout fires during it. *)
let read ?data_model ctx path =
  read ~protect:Common.Timer.protect ?data_model ctx path
