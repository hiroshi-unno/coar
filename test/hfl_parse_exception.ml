open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let injected exn _ = raise exn

let preserves name exn =
  let lexbuf = Lexing.from_string "" in
  match HFL.HflOfOCaml.parse_implementation_with (injected exn) lexbuf "injected.ml" with
  | _ -> check (name ^ " returned") false
  | exception got -> check (name ^ " identity") (phys_equal got exn)

let () =
  let lexbuf = Lexing.from_string "" in
  (match HFL.HflOfOCaml.parse_implementation_with (injected (Failure "ordinary")) lexbuf "bad.ml" with
  | _ -> check "ordinary failure returned" false
  | exception HFL.HflOfOCaml.Refused msg ->
      check "ordinary failure classified" (String.is_substring msg ~substring:"OCaml syntax error")
  | exception _ -> check "ordinary failure classification" false);
  preserves "timeout" Common.Timer.Timeout;
  preserves "break" Sys_unix.Break;
  preserves "out of memory" Out_of_memory;
  preserves "stack overflow" Stack_overflow;
  printf "hfl parse exceptions: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
