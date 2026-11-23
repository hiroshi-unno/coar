open Core

module P = Printer.Smtlib2

let ready = Atomic.make 0

let worker reason =
  P.set_last_dq_mismatch reason;
  Atomic.incr ready;
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done;
  P.get_last_dq_mismatch ()

let () =
  P.set_last_dq_mismatch "parent";
  let left = Domain.spawn (fun () -> worker "left") in
  let right = Domain.spawn (fun () -> worker "right") in
  if not (String.equal (Domain.join left) "left") then
    failwith "left printer lost its refusal reason";
  if not (String.equal (Domain.join right) "right") then
    failwith "right printer lost its refusal reason";
  if not (String.equal (P.get_last_dq_mismatch ()) "parent") then
    failwith "child printer changed the parent reason";
  printf "3 DQ-printer reason checks, 0 violations\n"
