open Core

let failures = ref 0
let checks = ref 0

let check name expected actual =
  Int.incr checks;
  if Bool.equal expected actual then printf "ok: %s\n" name
  else (
    Int.incr failures;
    eprintf "FAILED: %s (expected %b, got %b)\n" name expected actual)

let current () =
  PCSatCommon.SeqInstantiation.relational_pointwise_candidates_enabled ()

let () =
  let module S = PCSatCommon.SeqInstantiation in
  S.relational_pointwise_candidates := false;
  check "fallback" false (current ());
  S.set_relational_pointwise_candidates true;
  check "domain setting" true (current ());
  let child = Domain.spawn (fun () -> current ()) in
  check "child inherits setting" true (Domain.join child);
  S.with_relational_pointwise_candidates false (fun () ->
      check "nested override" false (current ());
      S.relational_pointwise_candidates := true;
      check "fallback mutation cannot change scope" false (current ()));
  check "nested restore" true (current ());
  (try S.with_relational_pointwise_candidates false (fun () -> raise Exit)
   with Exit -> ());
  check "exception restore" true (current ());
  printf "relational-pointwise policy: %d checks, %d failures\n" !checks
    !failures;
  if !failures <> 0 then exit 1
