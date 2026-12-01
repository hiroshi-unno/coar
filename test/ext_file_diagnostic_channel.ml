open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture f =
  let stem = Filename_unix.temp_file "ext_file_diagnostic_channel" "" in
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
  let result =
    Exn.protect
      ~f:(fun () ->
        Caml_unix.dup2 out_fd Caml_unix.stdout;
        Caml_unix.dup2 err_fd Caml_unix.stderr;
        try Ok (f ()) with exn -> Error exn)
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Out_channel.flush stderr;
        Caml_unix.dup2 saved_out Caml_unix.stdout;
        Caml_unix.dup2 saved_err Caml_unix.stderr;
        List.iter [ saved_out; saved_err; out_fd; err_fd ] ~f:Caml_unix.close)
  in
  let output = In_channel.read_all out_path in
  let error = In_channel.read_all err_path in
  Sys_unix.remove out_path;
  Sys_unix.remove err_path;
  (result, output, error)

let () =
  let result, output, error =
    capture (fun () ->
        Common.Util.ExtFile.unwrap_or_abort
          (Common.Util.ExtFile.Filename "nested.json"))
  in
  check "filename refusal propagates"
    (match result with Error (Assert_failure _) -> true | _ -> false);
  check "filename refusal leaves stdout empty" (String.is_empty output);
  check "filename refusal reports on stderr"
    (String.equal error "Filename nested.json cannot unwrap\n");
  let result, output, error =
    capture (fun () ->
        Common.Util.ExtFile.unwrap_or_abort (Common.Util.ExtFile.Instance 42))
  in
  check "instance unwraps" (match result with Ok 42 -> true | _ -> false);
  check "instance is silent"
    (String.is_empty output && String.is_empty error);
  printf "ExtFile diagnostic channel: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
