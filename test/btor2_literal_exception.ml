let failures = ref 0
let checks = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let same_exception name exn =
  try
    ignore
      (BTOR2.Parser.integer_literal ~convert:(fun _ -> raise exn) 7 "test" "0");
    check name false
  with got -> check name (got == exn)

let () =
  (try
     ignore
       (BTOR2.Parser.integer_literal
          ~convert:(fun _ -> raise (Invalid_argument "bad digit"))
          7 "decimal" "bad");
     check "malformed literal is rejected" false
   with
  | BTOR2.Parser.Parse_error (7, message) ->
      check "malformed literal is rejected"
        (String.equal message "invalid decimal constant \"bad\"")
  | _ -> check "malformed literal is rejected" false);
  let timeout = Common.Timer.Timeout in
  same_exception "timeout identity" timeout;
  let interrupt = Sys_unix.Break in
  same_exception "interrupt identity" interrupt;
  Printf.printf "btor2 literal exceptions: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
