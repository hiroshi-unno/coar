open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture f =
  let stem = Filename_unix.temp_file "diagnostic_output_channels" "" in
  let out_path = stem ^ ".out" in
  let err_path = stem ^ ".err" in
  Sys_unix.remove stem;
  Out_channel.flush stdout;
  Out_channel.flush stderr;
  let saved_out = Caml_unix.dup Caml_unix.stdout in
  let saved_err = Caml_unix.dup Caml_unix.stderr in
  let out_fd =
    Caml_unix.openfile out_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  let err_fd =
    Caml_unix.openfile err_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  Exn.protect
    ~f:(fun () ->
      Caml_unix.dup2 out_fd Caml_unix.stdout;
      Caml_unix.dup2 err_fd Caml_unix.stderr;
      f ())
    ~finally:(fun () ->
      Out_channel.flush stdout;
      Out_channel.flush stderr;
      Caml_unix.dup2 saved_out Caml_unix.stdout;
      Caml_unix.dup2 saved_err Caml_unix.stderr;
      List.iter [ saved_out; saved_err; out_fd; err_fd ] ~f:Caml_unix.close);
  let output = In_channel.read_all out_path in
  let error = In_channel.read_all err_path in
  Sys_unix.remove out_path;
  Sys_unix.remove err_path;
  (output, error)

let check_diagnostic name marker emit =
  let output, error = capture emit in
  check (name ^ " leaves stdout empty") (String.is_empty output);
  check
    (name ^ " is written to stderr")
    (String.is_substring error ~substring:marker)

let () =
  check_diagnostic "query-sort diagnostic" "[query-sort] id=- x : int"
    (fun () ->
      Z3Smt.Z3interface.report_query_sort ~id:None (Ident.Tvar "x") T_int.SInt);
  check_diagnostic "ill-sorted-example diagnostic" "[ill-sorted example] bad"
    (fun () -> PCSatCommon.VersionSpace.report_ill_sorted_example "bad");
  printf "diagnostic output channels: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
