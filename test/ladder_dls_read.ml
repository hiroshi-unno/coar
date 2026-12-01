(* The zero-unknown law-pin boundary must read the direction installed in the
   current domain, rather than the process fallback.  Two synchronized domains
   hold opposing overrides while the parent fallback remains [Both]. *)

open Core
module L = PCSatCommon.NoUnknownLadder

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    eprintf "FAIL %s\n%!" name)

let () =
  L.read := L.Both;
  check "parent reads pins" (L.pins_read_here ());
  let ready = Atomic.make 0 in
  let release = Atomic.make false in
  let run direction expected =
    Domain.spawn (fun () ->
        L.with_read direction (fun () ->
            Atomic.incr ready;
            while not (Atomic.get release) do
              Domain.cpu_relax ()
            done;
            Bool.equal (L.pins_read_here ()) expected))
  in
  let proof = run L.Proof_only false in
  let refutation = run L.Refutation_only true in
  while Atomic.get ready <> 2 do
    Domain.cpu_relax ()
  done;
  Atomic.set release true;
  check "proof-only domain skips pins" (Domain.join proof);
  check "refutation-only domain reads pins" (Domain.join refutation);
  check "parent fallback is unchanged" (L.pins_read_here ());
  printf "ladder DLS read: %d checks, %d failures\n%!" !ok !bad;
  if !bad <> 0 then exit 1
