open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture_parse text =
  let path = Filename_unix.temp_file "qfl_parse_diagnostics" ".out" in
  Out_channel.flush stdout;
  let saved = Caml_unix.dup Caml_unix.stdout in
  let fd =
    Caml_unix.openfile path [ Caml_unix.O_WRONLY; Caml_unix.O_TRUNC ] 0o600
  in
  let result =
    Exn.protect
      ~f:(fun () ->
        Caml_unix.dup2 fd Caml_unix.stdout;
        QFL.Util.from_string ~print:(fun _ -> ()) text)
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Caml_unix.dup2 saved Caml_unix.stdout;
        Caml_unix.close saved;
        Caml_unix.close fd)
  in
  let output = In_channel.read_all path in
  Sys_unix.remove path;
  (result, output)

let () =
  let result, output = capture_parse "" in
  check "malformed QFL is rejected" (Result.is_error result);
  check "diagnostic retained"
    (match result with
    | Error error -> String.is_substring (Error.to_string_hum error) ~substring:"syntax error"
    | Ok _ -> false);
  check "answer channel remains empty" (String.is_empty output);
  printf "QFL parse diagnostics: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
