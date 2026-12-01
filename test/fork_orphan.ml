(* Does a forked copy die with the process that forked it, whatever kills
 * that process?
 *
 * A run of the solver stopped by a wall-clock limit (`timeout -s TERM`) or a
 * memory cap (SIGKILL) while a forked copy is asking a question must not leave
 * the copy running: the copy asks with no timer, so it would run as long as
 * the question takes.  Each case below starts this executable as a separate
 * "run" process, which forks a copy that never returns and writes the copy's
 * pid to a file; the test kills the run and then checks that the copy is gone
 * (no such process, or a zombie awaiting its reaper) within one second.
 * Cases:
 *   - [ForkedQuery.run], the run killed by SIGTERM (default action);
 *   - the same with the phase-time account on (its SIGTERM report path);
 *   - [ForkedQuery.run], the run killed by SIGKILL;
 *   - [ParallelRace.start] whose copy asks a forked question, the run killed
 *     by SIGKILL and by SIGTERM: the copy and its question both gone.
 * Without the parent-death request in [Common.ForkGuard.fork] the first and
 * third cases fail (the other three are covered by the SIGTERM report's kill
 * and by the race copy's own watcher).
 *
 *   dune build test/fork_orphan.exe && ./_build/default/test/fork_orphan.exe *)

open Core
open PCSatCommon

let write_pid file =
  let tmp = file ^ ".tmp" in
  Out_channel.write_all tmp ~data:(Int.to_string (Pid.to_int (Core_unix.getpid ())));
  Core_unix.rename ~src:tmp ~dst:file

let rec sleep_forever () =
  Core_unix.sleep 1;
  sleep_forever ()

(* the "run" process: forks a copy that never returns, then waits *)
let run_mode args =
  match args with
  | [ "forked"; file; phase ] ->
      if String.equal phase "1" then Common.PhaseTime.enable ();
      ignore
        (ForkedQuery.run ~ms:600_000 (fun () ->
             write_pid file;
             sleep_forever ())
          : unit option);
      exit 0
  | [ "race"; file_copy; file_q ] -> (
      match
        ParallelRace.start (fun () ->
            write_pid file_copy;
            ForkedQuery.run ~ms:600_000 (fun () ->
                write_pid file_q;
                sleep_forever ()))
      with
      | `Won () | `Not_started -> exit 2
      | `Racing _ -> sleep_forever ())
  | _ -> exit 3

let alive pid =
  match In_channel.read_all (sprintf "/proc/%d/stat" pid) with
  | exception _ -> (
      try
        Caml_unix.kill pid 0;
        true
      with _ -> false)
  | s -> (
      (* the state follows the parenthesised command name *)
      match String.rindex s ')' with
      | Some i when i + 2 < String.length s ->
          not (Char.equal s.[i + 2] 'Z' || Char.equal s.[i + 2] 'X')
      | _ -> true)

let rec wait_for_file file n =
  if n <= 0 then None
  else
    match In_channel.read_all file with
    | s -> Some (Int.of_string (String.strip s))
    | exception _ ->
        Caml_unix.sleepf 0.05;
        wait_for_file file (n - 1)

let rec gone_within pids t =
  if List.for_all pids ~f:(fun p -> not (alive p)) then true
  else if Float.(t <= 0.) then false
  else (
    Caml_unix.sleepf 0.02;
    gone_within pids (t -. 0.02))

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n%!" name)

let dir = Filename_unix.temp_dir "fork_orphan" ""

let case name ~signal ~files ~args =
  let files = List.map files ~f:(fun f -> Filename.concat dir (name ^ f)) in
  let pid =
    Core_unix.fork_exec ~prog:Sys_unix.executable_name
      ~argv:(Sys_unix.executable_name :: "run" :: args files)
      ()
  in
  match List.map files ~f:(fun f -> wait_for_file f 200) |> Option.all with
  | None ->
      check (name ^ ": the copies started") false;
      Signal_unix.send_i Signal.kill (`Pid pid);
      ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t)
  | Some pids ->
      check (name ^ ": the copies are running") (List.for_all pids ~f:alive);
      Signal_unix.send_i signal (`Pid pid);
      ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
      check (name ^ ": no copy left within 1 s") (gone_within pids 1.0);
      (* never leave one behind, whatever the verdict *)
      List.iter pids ~f:(fun p ->
          try Signal_unix.send_i Signal.kill (`Pid (Pid.of_int p)) with _ -> ())

let () =
  match Array.to_list (Sys.get_argv ()) with
  | _ :: "run" :: args -> run_mode args
  | _ ->
      Common.ForkGuard.ignore_unix_error (fun () ->
          raise (Caml_unix.Unix_error (Caml_unix.ESRCH, "kill", "test")));
      check "kill cleanup ignores a Unix error" true;
      List.iter [ Sys_unix.Break; Common.Timer.Timeout ] ~f:(fun exn ->
          check "kill cleanup preserves a process-control exception"
            (match Common.ForkGuard.ignore_unix_error (fun () -> raise exn) with
            | exception caught -> phys_equal caught exn
            | () -> false));
      let forked phase = function
        | [ f ] -> [ "forked"; f; phase ]
        | _ -> assert false
      in
      let race = function
        | [ c; q ] -> [ "race"; c; q ]
        | _ -> assert false
      in
      case "forked-term" ~signal:Signal.term ~files:[ "q" ] ~args:(forked "0");
      case "forked-term-phase" ~signal:Signal.term ~files:[ "q" ]
        ~args:(forked "1");
      case "forked-kill" ~signal:Signal.kill ~files:[ "q" ] ~args:(forked "0");
      case "race-kill" ~signal:Signal.kill ~files:[ "c"; "q" ] ~args:race;
      case "race-term" ~signal:Signal.term ~files:[ "c"; "q" ] ~args:race;
      printf "fork_orphan: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
