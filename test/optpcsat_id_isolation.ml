open Core

module O = OptPCSat.OptimalityChecker

let ready = Atomic.make 0

let wait_until_ready () =
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done

let worker id =
  O.set_id (Some id);
  Atomic.incr ready;
  wait_until_ready ();
  O.current_id ()

let () =
  O.set_id (Some 7);
  let d1 = Domain.spawn (fun () -> worker 11) in
  let d2 = Domain.spawn (fun () -> worker 29) in
  let r1 = Domain.join d1 in
  let r2 = Domain.join d2 in
  let parent = O.current_id () in
  if not (Option.equal Int.equal r1 (Some 11)) then
    failwithf "first domain read %s" (Option.value_map r1 ~default:"None" ~f:Int.to_string) ();
  if not (Option.equal Int.equal r2 (Some 29)) then
    failwithf "second domain read %s" (Option.value_map r2 ~default:"None" ~f:Int.to_string) ();
  if not (Option.equal Int.equal parent (Some 7)) then
    failwithf "parent domain read %s" (Option.value_map parent ~default:"None" ~f:Int.to_string) ();
  print_endline "3 OptPCSat id-isolation checks, 0 violations"
