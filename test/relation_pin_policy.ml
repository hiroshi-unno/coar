open Core

let failures = ref 0
let checks = ref 0

let check name expected actual =
  Int.incr checks;
  if Bool.equal expected actual then printf "ok: %s\n" name
  else (
    Int.incr failures;
    eprintf "FAILED: %s (expected %b, got %b)\n" name expected actual)

let current () = PCSatCommon.RelationPin.current_policy ()

let () =
  let module R = PCSatCommon.RelationPin in
  R.functional_witnesses := false;
  R.fixed_length_binders := true;
  let fallback = current () in
  check "fallback functional witnesses" false fallback.functional_witnesses;
  check "fallback fixed-length binders" true fallback.fixed_length_binders;
  R.set_policy ~functional_witnesses:true ~fixed_length_binders:false;
  let configured = current () in
  check "configured functional witnesses" true configured.functional_witnesses;
  check "configured fixed-length binders" false configured.fixed_length_binders;
  let child = Domain.spawn current in
  let inherited = Domain.join child in
  check "child inherits functional witnesses" true
    inherited.functional_witnesses;
  check "child inherits fixed-length binders" false
    inherited.fixed_length_binders;
  R.with_policy ~functional_witnesses:false ~fixed_length_binders:true (fun () ->
      let nested = current () in
      check "nested functional witnesses" false nested.functional_witnesses;
      check "nested fixed-length binders" true nested.fixed_length_binders;
      R.functional_witnesses := false;
      R.fixed_length_binders := false;
      check "fallback mutation cannot change scope" true
        (current ()).fixed_length_binders);
  check "nested restore" false (current ()).fixed_length_binders;
  (try
     R.with_policy ~functional_witnesses:false ~fixed_length_binders:true
       (fun () -> raise Exit)
   with Exit -> ());
  check "exception restore" true (current ()).functional_witnesses;
  printf "relation-pin policy: %d checks, %d failures\n" !checks !failures;
  if !failures <> 0 then exit 1
