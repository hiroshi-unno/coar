open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let with_empty_input f =
  let path = Filename_unix.temp_file "homc_parse_exception" "" in
  Exn.protect
    ~f:(fun () -> In_channel.with_file path ~f)
    ~finally:(fun () -> Sys_unix.remove path)

let capture_stderr f =
  let path = Filename_unix.temp_file "homc_parse_exception" ".err" in
  Out_channel.flush stderr;
  let saved = Caml_unix.dup Caml_unix.stderr in
  let fd =
    Caml_unix.openfile path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  let result =
    Exn.protect
      ~f:(fun () ->
        Caml_unix.dup2 fd Caml_unix.stderr;
        try Ok (f ()) with exn -> Error exn)
      ~finally:(fun () ->
        Out_channel.flush stderr;
        Caml_unix.dup2 saved Caml_unix.stderr;
        Caml_unix.close saved;
        Caml_unix.close fd)
  in
  let error = In_channel.read_all path in
  Sys_unix.remove path;
  (result, error)

let parse_with exn name =
  with_empty_input (fun ic ->
      HOMC.Problem.parse_channel
        (fun token lexbuf ->
          ignore (token lexbuf);
          raise exn)
        ~name ic)

let () =
  let async_result, async_error =
    capture_stderr (fun () -> parse_with Sys_unix.Break "async-probe.hors")
  in
  check "break propagates"
    (match async_result with Error Sys_unix.Break -> true | _ -> false);
  check "break has no syntax-position diagnostic" (String.is_empty async_error);
  let ordinary_result, ordinary_error =
    capture_stderr (fun () ->
        parse_with (Failure "ordinary") "ordinary-probe.hors")
  in
  check "ordinary failure propagates"
    (match ordinary_result with
    | Error (Failure message) -> String.equal message "ordinary"
    | _ -> false);
  check "ordinary failure retains position diagnostic"
    (String.is_substring ordinary_error
       ~substring:"File \"ordinary-probe.hors\"");
  printf "HOMC parse exception boundary: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
