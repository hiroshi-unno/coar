let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let () =
  let recoverable = Z3Smt.Z3interface.recoverable_scope_pop_failure in
  check "ordinary Z3 pop failure is recoverable"
    (recoverable (Invalid_argument "bad scope"));
  check "timeout propagates" (not (recoverable Common.Timer.Timeout));
  check "break propagates" (not (recoverable Sys_unix.Break));
  check "stack exhaustion propagates" (not (recoverable Stack_overflow));
  check "heap exhaustion propagates" (not (recoverable Out_of_memory));
  check "wrapped timeout propagates"
    (not (recoverable (Stdlib.Fun.Finally_raised Common.Timer.Timeout)));
  check "Base wrapper carrying heap exhaustion propagates"
    (not (recoverable (Base.Exn.Finally (Failure "body", Out_of_memory))));
  Printf.printf "z3 pop async exceptions: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
