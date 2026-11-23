(* Does a raced copy that is killed without a chance to report leave where it
   was?  With COAR_PHASE_OPEN_DIR set, a process whose phase account is on
   writes [<dir>/open.<pid>] once a second, and so does a raced copy of it
   ([Common.PhaseTime.track_in_copy]), whose account stays off.  Checked here:
   - a copy forked through [around_fork] that opens two nested phases and is
     then killed with SIGKILL (as a race's loser, a dead parent or a memory cap
     kills it) has left a snapshot naming both phases, nested, as a racing
     copy, with its parent's pid;
   - the process's own snapshot exists and names the phase it has open;
   - a phase in the tracked copy returns what its body returns;
   - mutation: a copy that does not call [track_in_copy] leaves no file.
   The test sets the variable and runs itself again, since the directory is
   read once at start-up.

   Build and run from the repository root with
     dune build test/phase_open_snapshot.exe && ./_build/default/test/phase_open_snapshot.exe *)

module P = Common.PhaseTime

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    Printf.printf "FAIL %s\n%!" label)

let read_file f =
  try
    let ic = open_in f in
    let n = in_channel_length ic in
    let s = really_input_string ic n in
    close_in ic;
    Some s
  with Sys_error _ -> None

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

(* as [ParallelRace] forks: [around_fork] around the fork itself, the copy's
   work after it returns *)
let fork_copy ~track =
  match P.around_fork Unix.fork with
      | 0 ->
          if track then P.track_in_copy ();
          let v =
            P.with_phase "outer" (fun () ->
                P.with_phase "inner" (fun () ->
                    Unix.sleepf 30.;
                    42))
          in
          exit v
      | pid -> pid

let () =
  match Sys.getenv_opt "COAR_PHASE_OPEN_DIR" with
  | None ->
      let dir = Filename.temp_dir "phase_open" "" in
      Unix.putenv "COAR_PHASE_OPEN_DIR" dir;
      Unix.execv Sys.executable_name [| Sys.executable_name |]
  | Some dir ->
      P.enable ();
      P.with_phase "main-phase" (fun () ->
          (* the value of a tracked phase *)
          let pid = fork_copy ~track:true in
          let untracked = fork_copy ~track:false in
          Unix.sleepf 2.5;
          Unix.kill pid Sys.sigkill;
          Unix.kill untracked Sys.sigkill;
          ignore (Unix.waitpid [] pid);
          ignore (Unix.waitpid [] untracked);
          let me = Unix.getpid () in
          (match read_file (Filename.concat dir (Printf.sprintf "open.%d" pid)) with
          | None -> expect "the killed copy left a snapshot" false
          | Some s ->
              expect "the killed copy left a snapshot" true;
              expect "it is a racing copy" (contains s "kind=copy-racing");
              expect "with its parent" (contains s (Printf.sprintf "ppid=%d" me));
              expect "it names the outer phase" (contains s "open main-phase/outer ");
              expect "and the inner one, nested"
                (contains s "open main-phase/outer/inner "));
          expect "an untracked copy leaves no file"
            (not
               (Sys.file_exists
                  (Filename.concat dir (Printf.sprintf "open.%d" untracked))));
          match read_file (Filename.concat dir (Printf.sprintf "open.%d" me)) with
          | None -> expect "the process left a snapshot" false
          | Some s ->
              expect "the process left a snapshot" true;
              expect "it is the process" (contains s "kind=process");
              expect "it names its open phase" (contains s "open main-phase "));
      (* a tracked phase returns its body's value: a copy that exits with it *)
      let pid =
        match P.around_fork Unix.fork with
        | 0 ->
            P.track_in_copy ();
            exit (P.with_phase "value" (fun () -> 42))
        | pid -> pid
      in
      (match Unix.waitpid [] pid with
      | _, Unix.WEXITED 42 -> expect "a tracked phase returns its body's value" true
      | _ -> expect "a tracked phase returns its body's value" false);
      Printf.printf "phase_open_snapshot: %d passed, %d failed\n%!" !ok !bad;
      Unix._exit (if !bad > 0 then 1 else 0)
