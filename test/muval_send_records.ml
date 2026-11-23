open Core

module R = MuVal.Solver.SendRecords

let ready = Atomic.make 0

let wait_until_ready () =
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done

let worker id count =
  R.reset ();
  R.set (Some id) 0;
  for _ = 1 to count do
    R.incr (Some id)
  done;
  Atomic.incr ready;
  wait_until_ready ();
  R.find (Some id)

let () =
  R.reset ();
  R.set (Some 7) 3;
  let d1 = Domain.spawn (fun () -> worker 1 11) in
  let d2 = Domain.spawn (fun () -> worker 2 29) in
  let r1 = Domain.join d1 in
  let r2 = Domain.join d2 in
  let parent = R.find (Some 7) in
  if not (Option.equal Int.equal r1 (Some 11)) then failwith "first solve's count leaked";
  if not (Option.equal Int.equal r2 (Some 29)) then failwith "second solve's count leaked";
  if not (Option.equal Int.equal parent (Some 3)) then failwith "parent solve's count changed";
  print_endline "3 MuVal send-record checks, 0 violations"
