(* A raced probe copy lowered in scheduling priority ([probes.copy_nice] of the
 * PCSat configuration; [ParallelRace.start ~nice], [ParallelRace.lower_priority]).
 * What is held:
 *
 *   default: the shipped solver configuration leaves the field at 0;
 *   copy:    a copy started with [~nice:k] runs at the process's niceness plus
 *            [k] (at most 19), and so does every process the copy forks (its
 *            forked questions); [k <= 0] leaves the copy at the process's
 *            niceness, never more urgent;
 *   process: the process's own niceness is the same before and after every
 *            race, and no child is left once the race is finished.
 *
 * The copy reports through a file, since a copy that finds nothing ends
 * silently.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/probe_copy_nice.exe && ./_build/default/test/probe_copy_nice.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let niceness () = Core_unix.nice 0

(* the children of this process that still exist, zombies included *)
let children () =
  let dir = sprintf "/proc/%d/task" (Pid.to_int (Core_unix.getpid ())) in
  Sys_unix.ls_dir dir
  |> List.concat_map ~f:(fun tid ->
      try
        In_channel.read_all (sprintf "%s/%s/children" dir tid)
        |> String.split ~on:' '
        |> List.filter ~f:(Fn.non String.is_empty)
      with _ -> [])

(* in the copy: its own niceness and its forked child's, written to [file] as
   "copy child"; then [None], so the copy ends silently *)
let report_to file () =
  let mine = niceness () in
  let child =
    match Core_unix.fork () with
    | `In_the_child ->
        Out_channel.write_all (file ^ ".child") ~data:(Int.to_string (niceness ()));
        Core_unix.exit_immediately 0
    | `In_the_parent pid ->
        ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
        In_channel.read_all (file ^ ".child")
  in
  Out_channel.write_all (file ^ ".tmp") ~data:(sprintf "%d %s" mine child);
  Core_unix.rename ~src:(file ^ ".tmp") ~dst:file;
  None

let race_with ~nice =
  let file = Filename_unix.temp_file "probe_copy_nice" ".txt" in
  Core_unix.unlink file;
  let before = niceness () in
  (match PCSatCommon.ParallelRace.start ~nice (report_to file) with
  | `Won () -> failwith "a copy that returned None won"
  | `Not_started -> failwith "the race did not start"
  | `Racing race ->
      let rec wait n =
        if Sys_unix.file_exists_exn file then ()
        else if n = 0 then failwith "the copy did not report"
        else (
          Caml_threads.Thread.delay 0.05;
          wait (n - 1))
      in
      wait 200;
      PCSatCommon.ParallelRace.finish race);
  let reported = In_channel.read_all file in
  List.iter [ file; file ^ ".child" ] ~f:(fun f ->
      try Core_unix.unlink f with _ -> ());
  let copy, child =
    match String.split reported ~on:' ' with
    | [ a; b ] -> (Int.of_string a, Int.of_string b)
    | _ -> failwith ("unreadable report: " ^ reported)
  in
  (before, copy, child, niceness ())

let () =
  (match Yojson.Safe.from_file "config/solver/pcsat.json" with
  | `List [ `String _; json ] -> (
      match PCSat.Config.of_yojson json with
      | Ok cfg -> check "default: probes.copy_nice is 0" (cfg.probes.copy_nice = 0)
      | Error e -> check ("default: the configuration reads (" ^ e ^ ")") false)
  | _ -> check "default: the configuration is a [name, config] pair" false
  | exception exn -> check ("default: " ^ Exn.to_string exn) false);
  let base = niceness () in
  List.iter [ 0; 5; 19; -3; 40 ] ~f:(fun k ->
      let before, copy, child, after = race_with ~nice:k in
      let expected = Int.min 19 (base + Int.max 0 k) in
      check
        (sprintf "copy: nice %d runs the copy at %d (got %d)" k expected copy)
        (copy = expected);
      check
        (sprintf "copy: nice %d runs the copy's forked child at %d (got %d)" k
           expected child)
        (child = expected);
      check
        (sprintf "process: nice %d leaves the process at %d (got %d, %d)" k
           base before after)
        (before = base && after = base));
  check "process: no child is left" (List.is_empty (children ()));
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
