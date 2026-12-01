open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture_stderr f =
  let path = Filename_unix.temp_file "ocaml_frontend_parse_exception" ".err" in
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
  let diagnostic = In_channel.read_all path in
  Sys_unix.remove path;
  (result, diagnostic)

let frontends =
  [
    ("RCaml", RCaml.Cgen.parse_with_diagnostic);
    ("EffCaml", EffCaml.Cgen.parse_with_diagnostic);
  ]

let run frontend with_diagnostic =
  let lexbuf = Lexing.from_string "" in
  Lexing.set_filename lexbuf "ordinary.ml";
  lexbuf.lex_start_p <- lexbuf.lex_curr_p;
  let ordinary_result, ordinary_diagnostic =
    capture_stderr (fun () ->
        with_diagnostic lexbuf (fun () -> raise (Failure "ordinary")))
  in
  check
    (frontend ^ " ordinary identity")
    (match ordinary_result with
    | Error (Failure message) -> String.equal message "ordinary"
    | _ -> false);
  check
    (frontend ^ " ordinary diagnostic")
    (String.is_substring ordinary_diagnostic ~substring:"File \"ordinary.ml\"");
  List.iter
    [
      ("timeout", Common.Timer.Timeout);
      ("break", Sys_unix.Break);
      ("stack overflow", Stack_overflow);
      ("out of memory", Out_of_memory);
    ]
    ~f:(fun (name, exn) ->
      let lexbuf = Lexing.from_string "" in
      Lexing.set_filename lexbuf "async.ml";
      lexbuf.lex_start_p <- lexbuf.lex_curr_p;
      let result, diagnostic =
        capture_stderr (fun () -> with_diagnostic lexbuf (fun () -> raise exn))
      in
      check
        (frontend ^ " " ^ name ^ " identity")
        (match result with Error got -> phys_equal got exn | Ok _ -> false);
      check
        (frontend ^ " " ^ name ^ " no diagnostic")
        (String.is_empty diagnostic))

let () =
  List.iter frontends ~f:(fun (frontend, with_diagnostic) ->
      run frontend with_diagnostic);
  printf "OCaml frontend parse exceptions: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
