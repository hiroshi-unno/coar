let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let () =
  let recoverable = Cvc5.Cvc5Validity.recoverable_failure in
  check "ordinary adapter failure is recoverable"
    (recoverable (Invalid_argument "bad cvc5 output"));
  check "timeout propagates" (not (recoverable Common.Timer.Timeout));
  check "interrupt propagates" (not (recoverable Sys_unix.Break));
  check "stack exhaustion propagates" (not (recoverable Stack_overflow));
  check "heap exhaustion propagates" (not (recoverable Out_of_memory));
  check "wrapped timeout propagates"
    (not (recoverable (Stdlib.Fun.Finally_raised Common.Timer.Timeout)));
  check "Base cleanup wrapper carrying heap exhaustion propagates"
    (not (recoverable (Base.Exn.Finally (Failure "body", Out_of_memory))));
  Printf.printf "cvc5 async exceptions: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
