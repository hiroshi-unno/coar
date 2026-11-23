(* Races started inside the raced computation of another race's copy
 * ([ParallelRace.start] called within [f] of an outer [start]).  When the
 * nested copy answers first, the copy hands itself over to it, and the nested
 * copy runs the rest of [f] in the copy's place: it must then announce the
 * outer copy's answer to the outer process and be given the run.  What is
 * held, with fake computations (no solver):
 *
 *   control, the outer computation gives up: the nested copy wins and [f]
 *          then returns [None]; the outer process is told the copy found
 *          nothing, keeps its own answer, and no child is left;
 *   the outer process wins: [finish] of the outer race while the nested copy
 *          is still at work kills the copy, and the nested copy dies with it
 *          within a second; no child is left;
 *   one level: the nested copy wins and [f] returns its value; the run is
 *          handed to that nested copy, which continues from the outer
 *          [start] with the value both levels computed;
 *   two levels: the same through a race nested in a nested race;
 *   two levels, two claims on: the same with [two_claims].
 *
 * The scenarios a copy wins come one after another, each continuing in the
 * copy that won the previous one: the last winner prints the tally, and the
 * exit status the shell sees is that copy's.  A watchdog outside the process
 * tree prints a failure and kills the run when no winner has finished within
 * 90 s (a winner that waits for a grant no thread of its own reads hangs
 * there with the run's only answer).
 *
 *   dune build test/race_nested.exe && ./_build/default/test/race_nested.exe *)

open Core
module R = PCSatCommon.ParallelRace

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let delay = Caml_threads.Thread.delay
let me () = Pid.to_int (Core_unix.getpid ())

let children () =
  let dir = sprintf "/proc/%d/task" (me ()) in
  Sys_unix.ls_dir dir
  |> List.concat_map ~f:(fun tid ->
      try
        In_channel.read_all (sprintf "%s/%s/children" dir tid)
        |> String.split ~on:' '
        |> List.filter ~f:(Fn.non String.is_empty)
      with _ -> [])

let no_children () =
  let rec go n =
    if List.is_empty (children ()) then true
    else if n = 0 then false
    else (
      delay 0.1;
      go (n - 1))
  in
  go 30

(* a process that no longer runs: absent, or a zombie awaiting its reaper *)
let gone pid =
  match In_channel.read_all (sprintf "/proc/%d/stat" pid) with
  | exception _ -> true
  | stat -> (
      match String.rsplit2 stat ~on:')' with
      | Some (_, rest) -> String.is_prefix (String.strip rest) ~prefix:"Z"
      | None -> false)

let gone_within s pid =
  let rec go n = gone pid || (n > 0 && (delay 0.05; go (n - 1))) in
  go (Float.to_int (s /. 0.05))

(* the process side of a race: busy, parked at a safe point once a copy has
   the run, for at most [s] seconds *)
let busy t s =
  for _ = 1 to Float.to_int (s /. 0.05) do
    R.park_if_lost t;
    delay 0.05
  done

(* [nested ~depth ~at ~give_up ~pidfile ()]: the raced computation at
   nesting [depth].  At depth 0 it writes its pid to [pidfile] and answers
   [Some 1] after [at] s.  At depth n it races depth n-1 in a copy of its own;
   when that copy wins, it answers [Some (10 * v + 1)] from the value [v] the
   copy computed ([None] with [give_up], at depth 1 only), so a winner at the
   top holds 11 for one level of nesting and 111 for two; its own side of the
   race is busy for 30 s and then gives up. *)
let rec nested ~depth ~at ~give_up ~pidfile () =
  if depth = 0 then (
    Out_channel.write_all pidfile ~data:(Int.to_string (me ()));
    delay at;
    Some 1)
  else
    match R.start (nested ~depth:(depth - 1) ~at ~give_up ~pidfile) with
    | `Won v -> if give_up && depth = 1 then None else Some ((10 * v) + 1)
    | `Not_started -> None
    | `Racing t ->
        busy t 30.;
        R.finish t;
        None

let pidfile () = Filename_unix.temp_file "race_nested" ".pid"

let read_pid file =
  try Int.of_string_opt (String.strip (In_channel.read_all file)) with _ -> None

(* the watchdog: a process outside this one's tree (so that the checks of no
   child left do not see it), which kills [run] unless [done_file] exists
   within [s] seconds *)
let watchdog ~done_file s =
  let run = Core_unix.getpid () in
  Stdlib.flush_all ();
  match Core_unix.fork () with
  | `In_the_parent pid -> ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t)
  | `In_the_child -> (
      match Core_unix.fork () with
      | `In_the_parent _ -> Core_unix.exit_immediately 0
      | `In_the_child ->
          let deadline = Core_unix.gettimeofday () +. s in
          while
            (not (Sys_unix.file_exists_exn done_file))
            && Float.(Core_unix.gettimeofday () < deadline)
          do
            Core_unix.sleep 1
          done;
          if not (Sys_unix.file_exists_exn done_file) then (
            printf
              "FAIL watchdog: no winner finished within %.0f s (a nested \
               copy's winner waits for a grant nobody reads)\n%!"
              s;
            (try Signal_unix.send_i Signal.kill (`Pid run) with _ -> ()));
          Core_unix.exit_immediately 0)

let () =
  let done_file = Filename_unix.temp_file "race_nested" ".done" in
  Sys_unix.remove done_file;
  watchdog ~done_file 90.;
  let top = me () in
  (* ---- control: the nested copy wins, the outer computation gives up ---- *)
  (let pf = pidfile () in
   match R.start (nested ~depth:1 ~at:0.2 ~give_up:true ~pidfile:pf) with
   | `Won _ | `Not_started -> check "control: the outer race runs" false
   | `Racing t ->
       let deadline = Core_unix.gettimeofday () +. 10. in
       while
         (match Atomic.get t.R.state with R.Racing -> true | _ -> false)
         && Float.(Core_unix.gettimeofday () < deadline)
       do
         delay 0.05
       done;
       check "control: the outer copy said it found nothing"
         (match Atomic.get t.R.state with R.Copy_done -> true | _ -> false);
       R.finish t;
       check "control: the process keeps its own answer" (me () = top);
       check "control: no child left" (no_children ()));
  (* ---- the outer process wins while the nested copy is at work ---- *)
  (let pf = pidfile () in
   match R.start (nested ~depth:1 ~at:30. ~give_up:false ~pidfile:pf) with
   | `Won _ | `Not_started -> check "outer process wins: the outer race runs" false
   | `Racing t ->
       let deadline = Core_unix.gettimeofday () +. 10. in
       while
         Option.is_none (read_pid pf)
         && Float.(Core_unix.gettimeofday () < deadline)
       do
         delay 0.05
       done;
       let inner = read_pid pf in
       check "outer process wins: the nested copy started" (Option.is_some inner);
       R.finish t;
       check "outer process wins: the process keeps its own answer" (me () = top);
       check "outer process wins: the nested copy dies with the copy"
         (match inner with Some p -> gone_within 2. p | None -> false);
       check "outer process wins: no child left" (no_children ()));
  (* ---- one level, two levels, two levels with two claims ---- *)
  let level ~label ~depth ~expect =
    let before = me () in
    let pf = pidfile () in
    match R.start (nested ~depth ~at:0.2 ~give_up:false ~pidfile:pf) with
    | `Not_started -> check (label ^ ": the outer race runs") false
    | `Racing t ->
        busy t 30.;
        R.finish t;
        check (label ^ ": the nested copy's answer reaches the run") false
    | `Won v ->
        check
          (sprintf "%s: the nested winner is handed the run (value %d, want %d)"
             label v expect)
          (v = expect && me () <> before
          && Option.equal Int.equal (Some (me ())) (read_pid pf))
  in
  level ~label:"one level" ~depth:1 ~expect:11;
  level ~label:"two levels" ~depth:2 ~expect:111;
  R.two_claims := true;
  level ~label:"two levels, two claims" ~depth:2 ~expect:111;
  Out_channel.write_all done_file ~data:"";
  printf "race_nested: %d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
