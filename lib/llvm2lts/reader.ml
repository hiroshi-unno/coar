(* Reading the input, shared with the other LLVM frontend (LLVMBind.Reader);
   only the report of a fatal LLVM error is this frontend's own. *)

include LLVMBind.Reader

(* The standalone tool's report: the failure on standard error and its exit
   code.  Inside main.exe the caller passes its own [report] instead. *)
let tool_report failure =
  prerr_endline (Outcome.to_string failure);
  exit (Outcome.exit_code failure) (* c-exit-ok: the standalone tool links no Z3; main.exe passes its own report *)

let install_fatal_error_handler ?(report = tool_report) () =
  install_fatal_error_handler report

(* The standalone tool links no CoAR timer, so the parse's clean-up is the
   plain [Fun.protect]. *)
let read ?data_model ctx path = read ?data_model ctx path
