(* A diagnostic write interrupted by the process timer must release its
   serialization mutex.  Both censuses used to lock and unlock by hand, so an
   asynchronous exception raised by file or channel I/O left the mutex held
   forever.  The child process first blocks ArithShape's writer while it opens
   a FIFO and then blocks LambdaEqCensus while it fills an unread pipe.  A
   one-second timer interrupts each operation.  A second write must complete,
   proving that the lock was released on the exceptional path.  The
   lambda-equality replay's diagnostic fallback must also propagate that
   asynchronous exception rather than turn it into an error string.

   The parent re-executes this program because ArithShape reads its census
   path when its module is initialized, before this program's main expression.

     dune build test/census_write_timeout.exe &&
       ./_build/default/test/census_write_timeout.exe *)

open Core
open Ast

let timeout f =
  Common.Timer.enable_timeout 1 Fn.id ignore
    (fun () ->
      f ();
      `Returned)
    (fun _ r -> r)
    (fun _ -> function Common.Timer.Timeout -> `Timeout | exn_ -> raise exn_)

let check name condition =
  printf "%s: %s\n%!" name (if condition then "ok" else "FAIL");
  condition

let arith_shape_trial fifo =
  let phi = LogicOld.Formula.mk_true () in
  let interrupted =
    match
      timeout (fun () ->
          ArithShape.Census.write "test" "first" "start" "-" 0. phi)
    with
    | `Timeout -> true
    | `Returned -> false
  in
  let line = ref None in
  let reader =
    Caml_threads.Thread.create
      (fun () ->
        let ic = Stdlib.open_in fifo in
        line := Some (Stdlib.input_line ic);
        Stdlib.close_in ic)
      ()
  in
  ArithShape.Census.write "test" "second" "end" "valid" 0. phi;
  Caml_threads.Thread.join reader;
  interrupted
  && Option.value_map !line ~default:false
       ~f:(String.is_substring ~substring:"second")

let lambda_eq_trial () =
  let saved_stderr = Caml_unix.dup Caml_unix.stderr in
  let rd, wr = Caml_unix.pipe () in
  Caml_unix.dup2 wr Caml_unix.stderr;
  Caml_unix.close wr;
  let interrupted =
    Common.Timer.protect
      ~finally:(fun () ->
        Caml_unix.dup2 saved_stderr Caml_unix.stderr;
        Caml_unix.close saved_stderr;
        Caml_unix.close rd)
      (fun () ->
        match
          timeout (fun () ->
              Z3Smt.Z3interface.LambdaEqCensus.emit (String.make (1024 * 1024) 'x'))
        with
        | `Timeout -> true
        | `Returned -> false)
  in
  Z3Smt.Z3interface.LambdaEqCensus.emit "lambda census lock recovered";
  interrupted

let lambda_eq_replay_exception_trial () =
  let timeout_propagates =
    try
      ignore
        (Z3Smt.Z3interface.LambdaEqCensus.replay_failure_text Common.Timer.Timeout);
      false
    with
    | Common.Timer.Timeout -> true
    | exn_ -> raise exn_
  in
  let ordinary_is_reported =
    String.is_prefix
      (Z3Smt.Z3interface.LambdaEqCensus.replay_failure_text (Failure "replay failed"))
      ~prefix:" plain=error("
  in
  timeout_propagates && ordinary_is_reported

let child fifo =
  let arith_ok =
    check "ArithShape census releases its lock" (arith_shape_trial fifo)
  in
  let lambda_ok =
    check "Lambda-equality census releases its lock" (lambda_eq_trial ())
  in
  let replay_ok =
    check "Lambda-equality replay propagates asynchronous exceptions"
      (lambda_eq_replay_exception_trial ())
  in
  printf "3 census-write timeout checks, %d failures\n"
    (Bool.to_int (not arith_ok)
    + Bool.to_int (not lambda_ok)
    + Bool.to_int (not replay_ok));
  if not (arith_ok && lambda_ok && replay_ok) then exit 1

let parent () =
  let dir = Filename_unix.temp_dir "census_write_timeout" "" in
  let fifo = Filename.concat dir "arith.fifo" in
  Caml_unix.mkfifo fifo 0o600;
  Core_unix.putenv ~key:"COAR_NONLINEAR_GATE_CENSUS" ~data:fifo;
  let exe = (Sys.get_argv ()).(0) in
  let pid =
    Caml_unix.create_process exe [| exe; "--child"; fifo |] Caml_unix.stdin
      Caml_unix.stdout Caml_unix.stderr
  in
  let _, status = Caml_unix.waitpid [] pid in
  Caml_unix.unlink fifo;
  Caml_unix.rmdir dir;
  match status with Caml_unix.WEXITED n -> exit n | _ -> exit 2

let () =
  match Array.to_list (Sys.get_argv ()) with
  | [ _; "--child"; fifo ] -> child fifo
  | [ _ ] -> parent ()
  | _ -> exit 2
