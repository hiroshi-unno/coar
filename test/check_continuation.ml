(* Does MuStrat's continued strategy check (continue_check_in_copy) keep its
   contract, and does no forked copy outlive the run?

   Checked here, in this order:
   - the field, and [check_in_copy_only], are off in MuStrat's shipped
     configuration;
   - the schedule's arithmetic ([MuStrat.CheckContinuation]): [rung_budget]
     is the least power-of-two multiple of the initial budget that is at
     least the elapsed time (against an independent reference over a grid of
     budgets and times), never below the initial budget, and stops without
     overflow; [hold_ms] and [wait_ms] are never negative, are 0 once the
     point has passed, and are the remaining milliseconds before it;
   - end to end, with [main.exe]: on a game whose checks the default decides
     within its first budget the verdict with the field is the verdict
     without it, and every check is decided by the process; with the first
     budget lowered to 1 s (so the timeout path is taken), the game is
     still answered with the same verdict, the census shows a check whose
     in-process ask timed out while its copy went on, and after the run
     exits no process started by it is left;
   - the same two runs under [check_in_copy_only] (each check asked by the
     copy alone): the default's verdict, every decided check decided by a
     copy and none asked by the process, the timeout path reached by the
     process's wait at the 1 s budget, and nothing of either run left.

   Build and run from the repository root (configuration files are read by
   relative path; [_build/default/main.exe] must be built) with
     dune build main.exe test/check_continuation.exe \
       && ./_build/default/test/check_continuation.exe *)

open Core

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then (
    incr ok;
    printf "ok   %s\n%!" label)
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let delay = Caml_threads.Thread.delay
let now () = Core_unix.gettimeofday ()

(* the processes whose command line mentions [tag], other than this one *)
let tagged tag =
  let me = Pid.to_int (Core_unix.getpid ()) in
  Sys_unix.ls_dir "/proc"
  |> List.filter_map ~f:(fun d ->
         match Int.of_string_opt d with
         | Some pid when pid <> me -> (
             try
               let cmd = In_channel.read_all (sprintf "/proc/%d/cmdline" pid) in
               if String.is_substring cmd ~substring:tag then Some pid else None
             with _ -> None)
         | _ -> None)

let none_tagged ~within tag =
  let deadline = now () +. within in
  let rec go () =
    if List.is_empty (tagged tag) then true
    else if Float.(now () > deadline) then false
    else (
      delay 0.05;
      go ())
  in
  go ()

let spawn_main ~cfg ~input ~out =
  let fd =
    Core_unix.openfile out ~mode:[ O_WRONLY; O_CREAT; O_TRUNC ] ~perm:0o644
  in
  let pid =
    Core_unix.fork_exec ~prog:"./_build/default/main.exe"
      ~argv:[ "main.exe"; "-c"; cfg; "-p"; "muclp"; input ]
      ~env:(`Extend [ ("COAR_MUSTRAT_REASK_CENSUS", "1") ])
      ~preexec_fn:(fun () ->
        Core_unix.dup2 ~src:fd ~dst:Core_unix.stdout ();
        Core_unix.dup2 ~src:fd ~dst:Core_unix.stderr ())
      ()
  in
  Core_unix.close fd;
  pid

let verdict_of out =
  In_channel.read_lines out
  |> List.find ~f:(fun l ->
         List.exists [ "valid"; "invalid"; "unknown" ] ~f:(fun v ->
             String.is_prefix l ~prefix:v))
  |> Option.map ~f:(fun l -> List.hd_exn (String.split l ~on:','))

let count_with out sub =
  In_channel.read_lines out
  |> List.count ~f:(fun l ->
         String.is_prefix l ~prefix:"mustrat-continue:"
         && String.is_substring l ~substring:sub)

(* the reference schedule: the rungs initial, 2 initial, ... listed until
   one reaches [elapsed] *)
let reference_rung ~initial ~elapsed =
  let initial = Int.max 1 initial in
  let rec go k =
    let b = initial * Int.pow 2 k in
    if Float.(of_int b >= elapsed) then b else go (k + 1)
  in
  go 0

let () =
  (match Yojson.Safe.from_file "./config/solver/mustrat.json" with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg ->
          expect "shipped: the continued check is on"
            cfg.continue_check_in_copy;
          expect "shipped: the check asked in the copy only is off"
            (not cfg.check_in_copy_only)
      | Error msg -> expect ("shipped configuration loads: " ^ msg) false)
  | _ -> expect "shipped configuration is a pair" false);
  let module C = MuStrat.CheckContinuation in
  (* rung_budget against the reference *)
  let mismatches = ref 0 and cases = ref 0 in
  List.iter [ 0; 1; 2; 3; 5; 8; 13; 16; 100 ] ~f:(fun initial ->
      List.iter
        [ 0.; 0.5; 1.; 1.001; 7.9; 8.; 8.001; 12.; 16.; 16.5; 31.; 64.;
          100.; 1000.; 12345.6 ]
        ~f:(fun elapsed ->
          incr cases;
          let r = C.rung_budget ~initial ~elapsed in
          if r <> reference_rung ~initial ~elapsed || r < Int.max 1 initial
          then incr mismatches));
  expect
    (sprintf "rung_budget: the reference rung on %d cases" !cases)
    (!mismatches = 0);
  expect "rung_budget: an elapsed time past every rung stops without overflow"
    (C.rung_budget ~initial:8 ~elapsed:Float.infinity > 0);
  expect "hold_ms: the remaining time before the budget"
    (C.hold_ms ~budget:8 ~elapsed:5.5 = 2500);
  expect "hold_ms: 0 once the budget has passed"
    (C.hold_ms ~budget:8 ~elapsed:9. = 0 && C.hold_ms ~budget:8 ~elapsed:8. = 0);
  expect "wait_ms: the remaining time before the rung's budget"
    (C.wait_ms ~budget:16 ~elapsed:10.25 = 5750);
  expect "wait_ms: 0 once the copy has run the rung's budget"
    (C.wait_ms ~budget:16 ~elapsed:20. = 0);
  expect "wait_ms and hold_ms: never negative"
    (List.for_all [ -5.; 0.; 3.; 1e12 ] ~f:(fun e ->
         C.wait_ms ~budget:4 ~elapsed:e >= 0 && C.hold_ms ~budget:4 ~elapsed:e >= 0));
  (* end to end, on two games of the POPL 2024 artifact: that corpus is fetched
     (script/fetch_benchmarks.sh popl2024) rather than tracked, so a tree
     without it skips this part and says so *)
  let quick = "benchmarks/muCLP/popl2024/neider-box.hes"
  and edge = "benchmarks/muCLP/popl2024/bloem-elevator-simple-3.hes" in
  if not (Sys_unix.file_exists_exn quick && Sys_unix.file_exists_exn edge) then (
    printf "skip end to end (%s or %s absent: script/fetch_benchmarks.sh popl2024)\n"
      quick edge;
    printf "check_continuation: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let dir = Filename_unix.temp_dir "check_continuation_tag" "" in
  let write_cfg name fields =
    (* the ground split asked before the solver ([split_ground_goals_first],
       on by default) decides every check of the quick game without asking the
       solver, and the field under test acts only on a check the solver is
       asked; so every configuration here turns the split off, on both sides
       of each comparison.  For the same reason the muCLP-level ground-query
       solve ([ground_query_solve], on by default), which decides the quick
       game's closed reachable set before the strategy loop starts, is off *)
    let pinned =
      [
        ("split_ground_goals_first", `Bool false);
        ("ground_query_solve", `List [ `String "No_ground_solve" ]);
      ]
    in
    let fields =
      pinned
      @ List.filter fields ~f:(fun (k, _) ->
            not (List.Assoc.mem pinned ~equal:String.equal k))
    in
    let file = Filename.concat dir name in
    (match Yojson.Safe.from_file "./config/solver/mustrat.json" with
    | `List [ `String n; `Assoc kvs ] ->
        Yojson.Safe.to_file file
          (`List
            [
              `String n;
              `Assoc
                (List.filter kvs ~f:(fun (k, _) ->
                     not (List.Assoc.mem fields ~equal:String.equal k))
                @ fields);
            ])
    | _ -> failwith "mustrat.json");
    file
  in
  let run ~cfg ~input ~secs =
    let out = Filename.concat dir (Filename.basename cfg ^ ".out") in
    let pid = spawn_main ~cfg ~input ~out in
    let deadline = now () +. secs in
    let rec wait () =
      match Core_unix.wait_nohang (`Pid pid) with
      | Some _ -> true
      | None ->
          if Float.(now () > deadline) then (
            Signal_unix.send_i Signal.kill (`Pid pid);
            ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
            false)
          else (
            delay 0.05;
            wait ())
    in
    let finished = wait () in
    (finished, out)
  in
  let on = write_cfg "on.json" [ ("continue_check_in_copy", `Bool true) ]
  and off = write_cfg "off.json" [ ("continue_check_in_copy", `Bool false) ] in
  let fin_off, out_off = run ~cfg:off ~input:quick ~secs:60. in
  let fin_on, out_on = run ~cfg:on ~input:quick ~secs:60. in
  expect "quick game: both runs finish" (fin_off && fin_on);
  expect
    (sprintf "quick game: the verdict on is the verdict off (%s)"
       (Option.value (verdict_of out_on) ~default:"none"))
    (Option.is_some (verdict_of out_off)
    && Option.equal String.equal (verdict_of out_on) (verdict_of out_off));
  expect
    (sprintf "quick game: every check decided by the process (%d)"
       (count_with out_on "process decided"))
    (count_with out_on "process decided" > 0
    && count_with out_on "copy win" + count_with out_on "copy counter-play" = 0);
  expect "quick game: nothing of the run is left after its exit"
    (none_tagged ~within:1. dir);
  (* the timeout path, reached by a first budget of 1 s *)
  let low =
    write_cfg "low_on.json"
      [ ("continue_check_in_copy", `Bool true); ("chc_initial_timeout", `Int 1) ]
  in
  let fin, out = run ~cfg:low ~input:edge ~secs:150. in
  expect
    (sprintf "first budget 1 s: the run answers valid (%s)"
       (Option.value (verdict_of out) ~default:"none"))
    (fin && Option.equal String.equal (verdict_of out) (Some "valid"));
  expect
    (sprintf "first budget 1 s: an in-process ask timed out with its copy going on (%d)"
       (count_with out "the copy goes on"))
    (count_with out "the copy goes on" > 0);
  expect "first budget 1 s: nothing of the run is left after its exit"
    (none_tagged ~within:1. dir);
  (* [check_in_copy_only]: the process asks nothing, every decided check is
     the copy's, the verdict is the default's, and the timeout path is taken
     at the first budget by waiting, not by an ask of the process's own *)
  let only = write_cfg "only.json" [ ("check_in_copy_only", `Bool true) ] in
  let fin_only, out_only = run ~cfg:only ~input:quick ~secs:60. in
  expect
    (sprintf "copy only, quick game: the verdict is the default's (%s)"
       (Option.value (verdict_of out_only) ~default:"none"))
    (fin_only
    && Option.equal String.equal (verdict_of out_only) (verdict_of out_off));
  expect
    (sprintf
       "copy only, quick game: every check decided by a copy (%d), none by \
        the process"
       (count_with out_only "copy win" + count_with out_only "copy counter-play"))
    (count_with out_only "copy win" + count_with out_only "copy counter-play"
     > 0
    && count_with out_only "process decided" = 0
    && count_with out_only "process timeout" = 0);
  expect "copy only, quick game: nothing of the run is left after its exit"
    (none_tagged ~within:1. dir);
  let low_only =
    write_cfg "low_only.json"
      [ ("check_in_copy_only", `Bool true); ("chc_initial_timeout", `Int 1) ]
  in
  let fin, out = run ~cfg:low_only ~input:edge ~secs:150. in
  expect
    (sprintf "copy only, first budget 1 s: the run answers valid (%s)"
       (Option.value (verdict_of out) ~default:"none"))
    (fin && Option.equal String.equal (verdict_of out) (Some "valid"));
  expect
    (sprintf
       "copy only, first budget 1 s: a wait ran out with its copy going on \
        (%d), and no ask of the process's own (%d)"
       (count_with out "wait timeout")
       (count_with out "process decided" + count_with out "process timeout"))
    (count_with out "wait timeout" > 0
    && count_with out "process decided" + count_with out "process timeout" = 0);
  expect "copy only, first budget 1 s: nothing of the run is left after its exit"
    (none_tagged ~within:1. dir);
  printf "check_continuation: %d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
