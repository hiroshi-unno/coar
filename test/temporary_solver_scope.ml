open Core
module L = PCSatCommon.NoUnknownLadder
module S = PCSatCommon.ShapeProof
module F = PCSatCommon.FnAssume
module T = PCSatCommon.TruePrecondition

let ok = ref 0

let check name cond =
  if not cond then failwith ("temporary solver scope: " ^ name);
  Int.incr ok

let equal_read a b = Stdlib.( = ) a b

let overlap parent child =
  let ready = Atomic.make false in
  let release = Atomic.make false in
  let domain =
    Domain.spawn (fun () ->
        child ();
        Atomic.set ready true;
        while not (Atomic.get release) do
          Domain.cpu_relax ()
        done;
        child ())
  in
  while not (Atomic.get ready) do
    Domain.cpu_relax ()
  done;
  parent ();
  Atomic.set release true;
  Domain.join domain

let isolated_status name get set =
  set `Answered;
  let ready = Atomic.make false in
  let release = Atomic.make false in
  let domain =
    Domain.spawn (fun () ->
        check (name ^ " inherited") (Stdlib.( = ) (get ()) `Answered);
        set `Discarded;
        Atomic.set ready true;
        while not (Atomic.get release) do
          Domain.cpu_relax ()
        done;
        check (name ^ " child retained") (Stdlib.( = ) (get ()) `Discarded))
  in
  while not (Atomic.get ready) do
    Domain.cpu_relax ()
  done;
  check (name ^ " parent isolated") (Stdlib.( = ) (get ()) `Answered);
  Atomic.set release true;
  Domain.join domain;
  check (name ^ " parent retained") (Stdlib.( = ) (get ()) `Answered);
  set `Not_tried;
  check (name ^ " reset") (Stdlib.( = ) (get ()) `Not_tried)

let () =
  L.read := L.Both;
  L.with_read L.Proof_only (fun () ->
      overlap
        (fun () ->
          check "parent read" (equal_read (L.read_here ()) L.Proof_only))
        (fun () ->
          L.with_read L.Refutation_only (fun () ->
              check "child read" (equal_read (L.read_here ()) L.Refutation_only))));
  check "read restored" (equal_read (L.read_here ()) L.Both);
  L.with_early_only (fun () ->
      check "early-only set" (L.early_only_here ());
      check "early-only read" (equal_read (L.read_here ()) L.Refutation_only));
  check "early-only restored" (not (L.early_only_here ()));
  L.with_refute_first (fun () ->
      overlap
        (fun () -> check "parent refute-first" (L.refute_first_here ()))
        (fun () -> check "inherited refute-first" (L.refute_first_here ())));
  check "refute-first restored" (not (L.refute_first_here ()));
  S.with_refutation_only (fun () ->
      overlap
        (fun () -> check "parent shape" (S.refutation_only_here ()))
        (fun () -> check "inherited shape" (S.refutation_only_here ())));
  check "shape restored" (not (S.refutation_only_here ()));
  F.with_assumed [ "parent" ] (fun () ->
      overlap
        (fun () ->
          check "parent assumption retained"
            (F.mem "parent" && not (F.mem "child")))
        (fun () ->
          F.with_assumed [ "child" ] (fun () ->
              check "child assumption isolated"
                (F.mem "child" && not (F.mem "parent")))));
  check "assumption restored" (not (F.active ()));
  (try L.with_read L.Proof_only (fun () -> raise Exit) with Exit -> ());
  check "exception restored" (equal_read (L.read_here ()) L.Both);
  isolated_status "true-precondition status" T.last_probe_here T.set_last_probe;
  isolated_status "lower-bound status" T.last_lower_bound_probe_here
    T.set_last_lower_bound_probe;
  printf "temporary solver scope: %d/%d\n" !ok !ok
