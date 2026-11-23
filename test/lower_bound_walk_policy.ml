open Core

let failures = ref 0
let checks = ref 0

let check name expected actual =
  Int.incr checks;
  if Bool.equal expected actual then printf "ok: %s\n" name
  else (
    Int.incr failures;
    eprintf "FAILED: %s (expected %b, got %b)\n" name expected actual)

let current () = PCSP.Parser.lower_bound_linear_walk_enabled ()

let () =
  PCSP.Parser.lower_bound_linear_walk := false;
  check "fallback" false (current ());
  PCSP.Parser.with_lower_bound_linear_walk true (fun () ->
      check "outer scope" true (current ());
      let child = Domain.spawn (fun () -> current ()) in
      check "child inherits scope" true (Domain.join child);
      PCSP.Parser.with_lower_bound_linear_walk false (fun () ->
          check "nested override" false (current ()));
      check "nested restore" true (current ());
      PCSP.Parser.lower_bound_linear_walk := false;
      check "fallback mutation cannot change scope" true (current ()));
  check "outer restore" false (current ());
  (try PCSP.Parser.with_lower_bound_linear_walk true (fun () -> raise Exit)
   with Exit -> ());
  check "exception restore" false (current ());
  printf "lower-bound walk policy: %d checks, %d failures\n" !checks !failures;
  if !failures <> 0 then exit 1
