let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let () =
  let is_interrupt = Common.Timer.is_interrupt in
  check "timeout is an interrupt" (is_interrupt Common.Timer.Timeout);
  check "break is an interrupt" (is_interrupt Sys_unix.Break);
  check "wrapped timeout is an interrupt"
    (is_interrupt (Stdlib.Fun.Finally_raised Common.Timer.Timeout));
  check "Base wrapper containing break is an interrupt"
    (is_interrupt (Base.Exn.Finally (Failure "body", Sys_unix.Break)));
  check "ordinary exception is not an interrupt"
    (not (is_interrupt (Invalid_argument "checker failure")));
  check "stack exhaustion remains a checker failure"
    (not (is_interrupt Stack_overflow));
  check "wrapped heap exhaustion remains a checker failure"
    (not (is_interrupt (Stdlib.Fun.Finally_raised Out_of_memory)));
  Printf.printf "timer interrupt wrappers: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
