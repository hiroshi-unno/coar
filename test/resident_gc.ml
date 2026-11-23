(* The forced collection the template synthesizer asks for before a new native
   context ([Z3interface.full_major_if_resident_grew]) is made exactly when the
   native part of the resident set (the resident set less the OCaml major heap,
   [Z3interface.native_mb]) has grown by the threshold since the last one: the
   rule on given readings, then the live process -- a first call collects, a
   call right after it does not, a call after the OCaml heap alone has grown by
   more than the threshold does not either, and a call after native memory has
   grown by more than the threshold does. *)
open Core
module Z = Z3Smt.Z3interface

let failures = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr failures;
    printf "FAIL %s\n%!" name)

let () =
  let due = Z.full_major_due_by_resident ~threshold_mb:128 in
  check "no low reading" (due ~low_mb:(-1) ~now_mb:100);
  check "no current reading" (due ~low_mb:100 ~now_mb:(-1));
  check "no growth" (not (due ~low_mb:100 ~now_mb:100));
  check "growth below threshold" (not (due ~low_mb:100 ~now_mb:227));
  check "growth at threshold" (due ~low_mb:100 ~now_mb:228);
  check "shrinkage" (not (due ~low_mb:300 ~now_mb:100));
  check "threshold 0 always due"
    (Z.full_major_due_by_resident ~threshold_mb:0 ~low_mb:100 ~now_mb:100);
  (if Z.rss_mb () < 0 then
     printf "resident set unreadable: live checks skipped\n"
   else
     let count () = Atomic.get Z.resident_full_majors in
     let c0 = count () in
     Z.full_major_if_resident_grew ();
     check "first call collects" (count () = c0 + 1);
     Z.full_major_if_resident_grew ();
     Z.full_major_if_resident_grew ();
     check "calls without growth do not collect" (count () = c0 + 1);
     let mb = Z.resident_growth_mb + 64 in
     (* OCaml heap growth well past the threshold, every page touched: the
        resident set grows by as much, the native part does not ([Gc.minor]
        brings the sampled heap statistics up to date, as the running
        program's own minor collections do) *)
     let rss0 = Z.rss_mb () in
     let b = Bytes.create (mb * 1_048_576) in
     Bytes.fill b ~pos:0 ~len:(Bytes.length b) 'x';
     Gc.minor ();
     check "the OCaml heap growth is resident" (Z.rss_mb () - rss0 >= mb - 8);
     Z.full_major_if_resident_grew ();
     check "OCaml heap growth alone does not collect" (count () = c0 + 1);
     (* native growth well past the threshold: a C-allocated buffer, every
        page touched, outside the OCaml heap like a Z3 context's memory *)
     let n =
       Stdlib.Bigarray.Array1.create Stdlib.Bigarray.char
         Stdlib.Bigarray.c_layout (mb * 1_048_576)
     in
     Stdlib.Bigarray.Array1.fill n 'x';
     Z.full_major_if_resident_grew ();
     check "native growth past the threshold collects" (count () = c0 + 2);
     ignore (Sys.opaque_identity b : Bytes.t);
     ignore (Sys.opaque_identity n : (char, _, _) Stdlib.Bigarray.Array1.t));
  printf "resident_gc: %d ok, %d failed\n" !oks !failures;
  exit (if !failures = 0 then 0 else 1)
