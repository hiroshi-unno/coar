open Core
module ZI = Z3Smt.Z3interface

let ok = ref 0
let violations = ref 0

let report name pass =
  if pass then incr ok else incr violations;
  printf "%s %s\n%!" (if pass then "ok  " else "FAIL") name

let equal_policy (a : ZI.words_policy) (b : ZI.words_policy) =
  Bool.equal a.interface b.interface
  && Bool.equal a.seq_as_arrays b.seq_as_arrays

let off : ZI.words_policy = { interface = false; seq_as_arrays = false }
let on : ZI.words_policy = { interface = true; seq_as_arrays = true }

let () =
  ZI.set_words_interface false;
  ZI.set_words_seq_as_arrays false;
  Exn.protect
    ~finally:(fun () ->
      ZI.set_words_interface false;
      ZI.set_words_seq_as_arrays false)
    ~f:(fun () ->
      report "legacy fallback is off" (equal_policy off (ZI.words_policy ()));
      let outer, child, inner, restored =
        ZI.with_words_policy on (fun () ->
            let outer = ZI.words_policy () in
            let child = Domain.spawn ZI.words_policy |> Domain.join in
            let inner = ZI.with_words_policy off ZI.words_policy in
            (outer, child, inner, ZI.words_policy ()))
      in
      report "outer owns both fields" (equal_policy on outer);
      report "child inherits both fields" (equal_policy on child);
      report "nested off owns both fields" (equal_policy off inner);
      report "nested scope restores outer" (equal_policy on restored);
      (try ZI.with_words_policy on (fun () -> raise Exit) with Exit -> ());
      report "exception restores fallback" (equal_policy off (ZI.words_policy ()));
      report "legacy setters cannot perturb a scope"
        (ZI.with_words_policy on (fun () ->
             ZI.set_words_interface false;
             ZI.set_words_seq_as_arrays false;
             equal_policy on (ZI.words_policy ()))));
  printf "%d ok, %d violations\n" !ok !violations;
  exit (if !violations = 0 then 0 else 1)
