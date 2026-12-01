let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let preserves name exn =
  try
    ignore
      (LTS.T2Lexer.float_of_string_safe
         ~convert:(fun _ -> raise exn)
         "1.5");
    check name false
  with got -> check name (got == exn)

let () =
  check "valid rational"
    (Q.equal (LTS.T2Lexer.float_of_string_safe "1.5") (Q.make (Z.of_int 3) (Z.of_int 2)));
  (try
     ignore
       (LTS.T2Lexer.float_of_string_safe
          ~convert:(fun _ -> raise (Invalid_argument "bad digit"))
          "bad");
     check "malformed literal becomes SyntaxError" false
   with
  | LTS.T2Lexer.SyntaxError message ->
      check "malformed literal becomes SyntaxError"
        (String.equal message "Invalid float: bad")
  | _ -> check "malformed literal becomes SyntaxError" false);
  preserves "timeout identity" Common.Timer.Timeout;
  preserves "interrupt identity" Sys_unix.Break;
  preserves "stack overflow identity" Stack_overflow;
  preserves "out of memory identity" Out_of_memory;
  Printf.printf "T2 literal exceptions: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
