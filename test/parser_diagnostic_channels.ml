open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture_stdout f =
  let path = Filename_unix.temp_file "parser_diagnostic_channels" ".out" in
  Out_channel.flush stdout;
  let saved = Caml_unix.dup Caml_unix.stdout in
  let fd =
    Caml_unix.openfile path [ Caml_unix.O_WRONLY; Caml_unix.O_TRUNC ] 0o600
  in
  let result =
    Exn.protect
      ~f:(fun () ->
        Caml_unix.dup2 fd Caml_unix.stdout;
        f ())
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Caml_unix.dup2 saved Caml_unix.stdout;
        Caml_unix.close saved;
        Caml_unix.close fd)
  in
  let output = In_channel.read_all path in
  Sys_unix.remove path;
  (result, output)

let check_reader name read =
  let result, output = capture_stdout read in
  check (name ^ " rejects malformed input") (Result.is_error result);
  check
    (name ^ " retains the diagnostic")
    (match result with
    | Error error ->
        String.is_substring
          (Error.to_string_hum error)
          ~substring:"syntax error"
    | Ok _ -> false);
  check (name ^ " leaves stdout empty") (String.is_empty output)

let silent _ = ()

let () =
  check_reader "muCLP program" (fun () ->
      MuCLP.Util.from_string ~print:silent "");
  check_reader "pGCL program" (fun () -> PGCL.Util.from_string ~print:silent "");
  check_reader "pGCL expression" (fun () ->
      PGCL.Util.expr_from_string ~print:silent "");
  check_reader "SGCL program" (fun () -> SGCL.Util.from_string ~print:silent "");
  check_reader "SGCL expression" (fun () ->
      SGCL.Util.expr_from_string ~print:silent "");
  printf "parser diagnostic channels: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
