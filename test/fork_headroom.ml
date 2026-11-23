(* Does [Common.ForkGuard]'s fork-cost test (behind the coordinator's
 * [unknown_free_clauses.prove_first]'s [in_process_when_large]) keep its
 * contract?
 *
 * - [fork_fits ~heap_bytes ~headroom]: true with no limit, true exactly when
 *   the heap fits the headroom otherwise (equal included);
 * - [cgroup_headroom_bytes ()]: equal to the least [memory.max -
 *   memory.current] (cgroup v2) or [memory.limit_in_bytes -
 *   memory.usage_in_bytes] (cgroup v1) over the cgroups of this process,
 *   recomputed here by walking the cgroup directory upwards with
 *   [Filename.dirname] (the reader builds its prefixes downwards), allowing
 *   for the memory this test itself allocates between the two reads; [None]
 *   exactly when no cgroup on the path has a numeric limit (v1: one at most
 *   [MemTotal]);
 * - [major_heap_bytes ()]: grows by at least most of 64 MB kept live.
 * The shared budget, with the readings replaced by fixed figures
 * ([Common.ForkGuard.readings]: headroom, heap, peak heap, which pids are
 * alive, what each holds):
 * - one copy: [fits] holds exactly when the heap plus the growth estimate is
 *   within the headroom; [peak_excess_bytes] is [top_heap - heap], never
 *   negative;
 * - several copies: each live reservation adds what it does not yet hold
 *   (all of it when its holding cannot be read), a dead copy's is dropped,
 *   and a reservation held in full adds nothing;
 * - the forking primitives: with a budget that cannot fit,
 *   [ForkedQuery.run_forked] answers [`Not_forked] without running the
 *   question anywhere and [ParallelRace.start] answers [`Not_started], each
 *   counted in [refused]; with no limit a copy is forked, reserved while it
 *   lives and dropped once it is reaped; [ForkedQuery.race] forks a second
 *   question only beside a first that fits, and asks one that does not fit
 *   after the first copy is gone, with the same value.
 * Run it inside a capped scope (for example
 * [run_capped.sh -m 2000M 60 ./_build/default/test/fork_headroom.exe], a memory-capping wrapper)
 * to exercise a numeric limit; outside one the limit checks report [None].
 *
 *   dune build test/fork_headroom.exe && ./_build/default/test/fork_headroom.exe *)

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let read path =
  match open_in path with
  | ic ->
      let l = try Some (input_line ic) with End_of_file -> None in
      close_in_noerr ic;
      l
  | exception Sys_error _ -> None

(* the same quantity, walking from the leaf to the root.  cgroup v2 (the line
   "0::PATH"): [memory.max - memory.current] under /sys/fs/cgroup.  cgroup v1
   (a line "N:CONTROLLERS:PATH" whose controllers include [memory]): the
   EC2 hosts cap a run in a v1 memory group, and the reader takes
   [memory.limit_in_bytes - memory.usage_in_bytes] there as well, so the walk
   does too, under the conventional mount point /sys/fs/cgroup/memory (the
   reader finds the mount through /proc/self/mountinfo instead), a limit
   above [MemTotal] counting as none, as v1 writes "unlimited" as a huge
   number.  Without the v1 walk a v1-capped run read [Some] from the reader
   and [None] here and failed although the reader was right. *)
let lines path =
  match open_in path with
  | ic ->
      let rec go acc =
        match input_line ic with
        | l -> go (l :: acc)
        | exception End_of_file -> List.rev acc
      in
      let r = go [] in
      close_in_noerr ic;
      r
  | exception Sys_error _ -> []

let mem_total_bytes () =
  List.find_map
    (fun l ->
      match String.split_on_char ' ' l |> List.filter (( <> ) "") with
      | [ "MemTotal:"; kb; "kB" ] -> Option.map (fun k -> k * 1024) (int_of_string_opt kb)
      | _ -> None)
    (lines "/proc/meminfo")

let walk_up ~base ~limit_file ~usage_file ~is_limit rel =
  let rec go dir best =
    if dir = "/" || dir = "" || dir = "." then best
    else
      let full = base ^ dir in
      let best =
        match (read (full ^ "/" ^ limit_file), read (full ^ "/" ^ usage_file)) with
        | Some mx, Some cur -> (
            match (int_of_string_opt mx, int_of_string_opt cur) with
            | Some mx, Some cur when is_limit mx ->
                let h = max 0 (mx - cur) in
                Some (match best with Some b -> min b h | None -> h)
            | _ -> best)
        | _ -> best
      in
      go (Filename.dirname dir) best
  in
  go rel None

let headroom_upwards () =
  let ls = lines "/proc/self/cgroup" in
  let v2 =
    match List.find_opt (fun l -> String.length l > 3 && String.sub l 0 3 = "0::") ls with
    | Some l ->
        walk_up ~base:"/sys/fs/cgroup" ~limit_file:"memory.max"
          ~usage_file:"memory.current" ~is_limit:(fun _ -> true)
          (String.sub l 3 (String.length l - 3))
    | None -> None
  in
  let v1 =
    match
      List.find_map
        (fun l ->
          match String.split_on_char ':' l with
          | _ :: ctrls :: (_ :: _ as rest)
            when List.mem "memory" (String.split_on_char ',' ctrls) ->
              Some (String.concat ":" rest)
          | _ -> None)
        ls
    with
    | Some rel ->
        let is_limit =
          match mem_total_bytes () with Some t -> fun mx -> mx <= t | None -> fun _ -> true
        in
        walk_up ~base:"/sys/fs/cgroup/memory" ~limit_file:"memory.limit_in_bytes"
          ~usage_file:"memory.usage_in_bytes" ~is_limit rel
    | None -> None
  in
  match (v2, v1) with
  | Some a, Some b -> Some (min a b)
  | (Some _ as h), None | None, (Some _ as h) -> h
  | None, None -> None

(* the shared budget, from injected readings *)
let budget_checks () =
  let open Common.ForkGuard in
  let mb = 1_000_000 in
  let alive_set = ref [] and held = ref [] in
  let fake ~headroom ~heap ~top =
    readings :=
      {
        headroom = (fun () -> headroom);
        heap = (fun () -> heap);
        top_heap = (fun () -> top);
        alive = (fun pid -> List.mem pid !alive_set);
        charged = (fun pid -> List.assoc_opt pid !held);
      }
  in
  let clear () =
    Atomic.set reservations [];
    alive_set := [];
    held := []
  in
  (* one copy *)
  clear ();
  fake ~headroom:(Some (1000 * mb)) ~heap:(400 * mb) ~top:(900 * mb);
  check "one copy: heap within headroom fits" (fits ());
  check "one copy: peak excess is top - heap"
    (peak_excess_bytes () = 500 * mb);
  check "one copy: heap + growth 600 fits" (fits ~growth:(600 * mb) ());
  check "one copy: heap + growth 601 does not fit"
    (not (fits ~growth:(601 * mb) ()));
  check "one copy: heap + peak excess fits (900 <= 1000)"
    (fits ~growth:(peak_excess_bytes ()) ());
  fake ~headroom:(Some (1000 * mb)) ~heap:(400 * mb) ~top:(100 * mb);
  check "peak excess never negative" (peak_excess_bytes () = 0);
  fake ~headroom:None ~heap:max_int ~top:max_int;
  check "no limit: fits whatever the need" (fits ~growth:max_int ());
  (* several copies *)
  clear ();
  fake ~headroom:(Some (1000 * mb)) ~heap:(400 * mb) ~top:(400 * mb);
  alive_set := [ 101; 102 ];
  reserve 101 (400 * mb);
  check "one live copy holding nothing: pending is its reservation"
    (pending_bytes () = 400 * mb);
  check "second copy beside it fits (800 <= 1000)" (fits ());
  reserve 102 (400 * mb);
  check "third copy beside two does not fit (1200 > 1000)" (not (fits ()));
  held := [ (101, 300 * mb) ];
  check "a copy's holding is subtracted (100 + 400 pending)"
    (pending_bytes () = 500 * mb);
  check "third copy fits once the first holds 300 (900 <= 1000)" (fits ());
  held := [ (101, 500 * mb) ];
  check "a copy holding more than its reservation adds nothing"
    (pending_bytes () = 400 * mb);
  held := [];
  alive_set := [ 102 ];
  check "a dead copy's reservation is dropped"
    (pending_bytes () = 400 * mb
    && List.map fst (Atomic.get reservations) = [ 102 ]);
  check "unreadable holding counts the whole reservation"
    (pending_bytes () = 400 * mb);
  (* growth beside copies *)
  fake ~headroom:(Some (1000 * mb)) ~heap:(400 * mb) ~top:(600 * mb);
  check "growth beside a live copy: 400 + 200 + 400 = 1000 fits"
    (fits ~growth:(peak_excess_bytes ()) ());
  fake ~headroom:(Some (1000 * mb)) ~heap:(400 * mb) ~top:(601 * mb);
  check "growth beside a live copy: 1001 does not fit"
    (not (fits ~growth:(peak_excess_bytes ()) ()));
  (* the forking primitives, with real forks *)
  clear ();
  readings := { real_readings with headroom = (fun () -> Some 0) };
  let r0 = Atomic.get refused in
  let marker = Filename.temp_file "fork_headroom" ".marker" in
  Sys.remove marker;
  let touched () = Sys.file_exists marker in
  (match
     PCSatCommon.ForkedQuery.run_forked ~ms:5000 (fun () ->
         close_out (open_out marker);
         1)
   with
  | `Not_forked -> check "refused question ran nowhere" (not (touched ()))
  | _ -> check "no headroom: run_forked is Not_forked" false);
  check "refused question counted" (Atomic.get refused = r0 + 1);
  (match PCSatCommon.ParallelRace.start (fun () -> Some 1) with
  | `Not_started -> ()
  | `Racing t ->
      PCSatCommon.ParallelRace.finish t;
      check "no headroom: race is Not_started" false
  | `Won _ -> exit 0);
  check "refused race counted" (Atomic.get refused = r0 + 2);
  readings := { real_readings with headroom = (fun () -> None) };
  (match PCSatCommon.ForkedQuery.run_forked ~ms:5000 (fun () -> 7) with
  | `Value 7 -> ()
  | _ -> check "no limit: run_forked answers" false);
  check "a reaped question's reservation is dropped" (pending_bytes () = 0);
  (* race: heap 100 and headroom 150 admit one copy at a time *)
  readings :=
    {
      real_readings with
      headroom = (fun () -> Some 150);
      heap = (fun () -> 100);
      charged = (fun _ -> Some 0);
    };
  let v =
    PCSatCommon.ForkedQuery.race ~ms:10000
      ~decisive:(fun v -> v >= 0)
      [
        (fun () ->
          Unix.sleepf 0.3;
          -1);
        (* the reservations this copy inherited: none once the first is gone *)
        (fun () -> List.length (Atomic.get reservations));
      ]
  in
  check "race: the question that did not fit is asked after the first"
    (v = Some 0);
  readings := real_readings;
  clear ()

let () =
  let open Common.ForkGuard in
  check "no limit: fits" (fork_fits ~heap_bytes:max_int ~headroom:None);
  check "equal: fits" (fork_fits ~heap_bytes:100 ~headroom:(Some 100));
  check "below: fits" (fork_fits ~heap_bytes:99 ~headroom:(Some 100));
  check "above: does not fit" (not (fork_fits ~heap_bytes:101 ~headroom:(Some 100)));
  check "zero headroom" (not (fork_fits ~heap_bytes:1 ~headroom:(Some 0)));
  let a = cgroup_headroom_bytes () in
  let b = headroom_upwards () in
  (match (a, b) with
  | None, None -> Printf.printf "no numeric memory limit on this cgroup path\n"
  | Some x, Some y ->
      Printf.printf "headroom %d MB (recomputed %d MB)\n" (x / 1_000_000)
        (y / 1_000_000);
      (* page cache and this process move [memory.current] between the reads *)
      check "headroom agrees with the upward walk" (abs (x - y) < 64_000_000)
  | _ -> check "headroom: both None or both Some" false);
  let h0 = major_heap_bytes () in
  let keep = Array.init 64 (fun _ -> Bytes.make 1_000_000 'x') in
  let keep2 = Array.init 1_000_000 (fun i -> (i, i)) in
  let h1 = major_heap_bytes () in
  Printf.printf "major heap %d MB -> %d MB\n" (h0 / 1_000_000) (h1 / 1_000_000);
  check "heap grows with live data" (h1 - h0 >= 16_000_000);
  ignore (Sys.opaque_identity (keep, keep2));
  budget_checks ();
  Printf.printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then print_endline "OK" else exit 1
