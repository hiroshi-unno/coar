(* Does MuStrat's raced plain-Spacer check (race_check_plain_spacer) keep
   its contract, and does no forked copy outlive the process?

   Checked here, in this order (the last check continues in a copy):
   - the field, and race_check_plain_spacer_after_first_rung, are off in
     MuStrat's shipped configuration;
   - the rule choosing the raced checks under the second field
     ([MuStrat.Solver.RaceRung]) against its definition: only budgets above
     the initial one, monotone, a racing-from-the-first-budget mutant told
     apart;
   - [ParallelRace.wait_settled]: it returns as soon as a raced copy has
     said it found nothing, and returns at its bound when the copy is still
     at work; [finish] after either kills and reaps the copy, so no child is
     left;
   - the process deciding first: [finish] right after the process's own
     answer kills a copy still at work within a moment, no child left;
   - end to end, with [main.exe] and a configuration that turns the field
     on: on a game the plain Spacer usually decides first, the run's
     verdict is the one the default gives and comes from the side that
     decided first (a census line says which); after the run exits no
     process started by it is left; under the rung field alone, a game
     whose checks decide at their first budget forks nothing and answers
     as without it, and on a game whose first check runs out of a 1 s
     budget that check is not raced and a later one is; a forked
     copy's Spacer stops at its budget (Z3's own timer still fires in a
     copy forked after the process used it); and a run killed (SIGKILL)
     while a race is in flight leaves no process behind within 1 s;
   - the copy deciding while the process waits after its own timeout: the
     copy asks the plain Spacer of a satisfiable CHC, the process's check
     is a stub that times out at once, and the copy is handed the run --
     [finish] never returns in the process, the copy continues with the
     win and prints the tally under its own process id.

   Build and run from the repository root (configuration files are read
   by relative path; [_build/default/main.exe] must be built) with
     dune build main.exe test/race_plain.exe && ./_build/default/test/race_plain.exe *)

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

let no_children () =
  let rec go n =
    if List.is_empty (children ()) then true
    else if n = 0 then false
    else (
      delay 0.1;
      go (n - 1))
  in
  go 20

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

let fixture text =
  let file = Filename_unix.temp_file "race_plain" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* the query not derivable: a win of a check *)
let win_chc () =
  fixture
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (declare-fun Q (Int) Bool)\n\
     (assert (P 0))\n\
     (assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))\n\
     (assert (forall ((x Int)) (=> (P x) (Q x))))\n\
     (assert (forall ((x Int)) (=> (Q x) (>= x 0))))\n\
     (check-sat)\n"

let spacer_file file =
  match Yojson.Safe.from_file file with
  | `List [ `String _; obj ] -> (
      match SPACER.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (SPACER.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith (file ^ ": not a [name, config] pair")

(* run [main.exe] with the MuStrat configuration [cfg] on [input], its
   output into [out]; the pid *)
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

let lines_with out prefix =
  In_channel.read_lines out
  |> List.filter ~f:(fun l -> String.is_prefix l ~prefix)

let () =
  (* the shipped configuration *)
  (match Yojson.Safe.from_file "./config/solver/mustrat.json" with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg ->
          expect "shipped: the race is off" (not cfg.race_check_plain_spacer);
          expect "shipped: the race after the first rung is off"
            (not cfg.race_check_plain_spacer_after_first_rung)
      | Error msg -> expect ("shipped configuration loads: " ^ msg) false)
  | _ -> expect "shipped configuration is a pair" false);
  (* [RaceRung.races] against its definition, written out case by case:
     every rung under the first flag; under the second alone, exactly the
     budgets above the initial one; nothing with both off; monotone in the
     budget.  A mutant racing from the initial budget on ([>=]) is told
     apart. *)
  let module RR = MuStrat.Solver.RaceRung in
  let reference ~every ~after ~initial ~budget =
    if every then true else if after then budget > initial else false
  in
  let mutant ~every ~after ~initial ~budget =
    every || (after && budget >= initial)
  in
  let cases = ref 0 and agree = ref 0 and mutant_differs = ref false in
  let monotone = ref true in
  List.iter [ false; true ] ~f:(fun every ->
      List.iter [ false; true ] ~f:(fun after ->
          List.iter [ 1; 4; 8 ] ~f:(fun initial ->
              (* the budgets a side reaches: the initial one, doubled *)
              let budgets = List.init 6 ~f:(fun k -> initial lsl k) in
              let prev = ref false in
              List.iter budgets ~f:(fun budget ->
                  incr cases;
                  let got =
                    RR.races ~every_rung:every ~after_first_rung:after
                      ~initial ~budget
                  in
                  if Bool.equal got (reference ~every ~after ~initial ~budget)
                  then incr agree;
                  if
                    not
                      (Bool.equal got (mutant ~every ~after ~initial ~budget))
                  then mutant_differs := true;
                  if !prev && not got then monotone := false;
                  prev := got))));
  expect
    (sprintf "rung rule: agrees with its definition (%d/%d)" !agree !cases)
    (!agree = !cases);
  expect "rung rule: the first budget is never raced under the rung flag alone"
    (not
       (RR.races ~every_rung:false ~after_first_rung:true ~initial:8 ~budget:8));
  expect "rung rule: the second rung is raced under the rung flag alone"
    (RR.races ~every_rung:false ~after_first_rung:true ~initial:8 ~budget:16);
  expect "rung rule: monotone in the budget" !monotone;
  expect "rung rule: a racing-from-the-first-budget mutant is told apart"
    !mutant_differs;
  let module R = PCSatCommon.ParallelRace in
  let racing f =
    match R.start f with
    | `Racing t -> t
    | `Won _ -> Core_unix.exit_immediately 0 (* a copy that should not win *)
    | `Not_started -> failwith "no race started"
  in
  (* a copy that found nothing: [wait_settled] returns early *)
  let t = racing (fun () -> None) in
  let t0 = now () in
  R.wait_settled t ~ms:10000;
  let dt = now () -. t0 in
  R.finish t;
  expect (sprintf "wait_settled: a copy with nothing ends the wait (%.2fs)" dt)
    Float.(dt < 3.);
  expect "wait_settled: no child left after a copy with nothing" (no_children ());
  (* a copy still at work: the wait stops at its bound, finish kills it *)
  let t = racing (fun () -> delay 30.; None) in
  let t0 = now () in
  R.wait_settled t ~ms:300;
  let dt = now () -. t0 in
  let t1 = now () in
  R.finish t;
  let dk = now () -. t1 in
  expect (sprintf "wait_settled: stops at its bound (%.2fs)" dt)
    Float.(dt >= 0.29 && dt < 2.);
  expect (sprintf "finish: kills a copy at work at once (%.2fs)" dk)
    Float.(dk < 2.);
  expect "finish: no child left after killing a copy at work" (no_children ());
  (* the timer's alarm reaches the main thread while a race's watcher runs:
     a copy at work keeps the process's watcher thread waking every 50 ms *)
  let t = racing (fun () -> delay 18.; None) in
  let caught = ref 0 in
  for _ = 1 to 5 do
    let t0 = now () in
    (* the main thread inside a Z3 check (which releases the runtime lock and
       does not return early on a signal), as during a strategy check: a
       nonlinear question Z3 does not decide within its 3 s budget *)
    let spin () =
      let ctx = Z3.mk_context [ ("timeout", "3000") ] in
      let iv n = Z3.Arithmetic.Integer.mk_const_s ctx n in
      let x = iv "x" and y = iv "y" and z = iv "z" in
      let cube v = Z3.Arithmetic.mk_mul ctx [ v; v; v ] in
      let pos v = Z3.Arithmetic.mk_gt ctx v (Z3.Arithmetic.Integer.mk_numeral_i ctx 0) in
      let solver = Z3.Solver.mk_solver ctx None in
      Z3.Solver.add solver
        [ pos x; pos y; pos z;
          Z3.Boolean.mk_eq ctx (Z3.Arithmetic.mk_add ctx [ cube x; cube y ]) (cube z) ];
      ignore (Z3.Solver.check solver [] : Z3.Solver.status);
      (* a pending alarm is handled at the next safe point *)
      for _ = 1 to 1000 do
        ignore (Sys.opaque_identity (List.init 10 ~f:Fn.id) : int list)
      done;
      `Spun
    in
    match
      Common.Timer.enable_timeout 1 Fn.id ignore spin
        (fun _ r -> r)
        (fun _ e -> match e with Common.Timer.Timeout -> `Timeout | e -> raise e)
    with
    | `Timeout when Float.(now () -. t0 < 6.) -> incr caught
    | _ -> ()
  done;
  (* a live watcher reads the copy's word (at 18 s) and ends the wait; a
     watcher the alarm had ended would leave it to its bound *)
  let waited = now () in
  R.wait_settled t ~ms:30000;
  let still_watched = Float.(now () -. waited < 20.) in
  R.finish t;
  expect
    (sprintf "timer: the alarm interrupts the main thread beside a watcher (%d/5)"
       !caught)
    (!caught = 5);
  expect "timer: the watcher thread survives the alarms" still_watched;
  expect "timer: no child left" (no_children ());
  (* the process deciding first: the copy would answer later *)
  let t = racing (fun () -> delay 30.; Some ()) in
  delay 0.2;
  let t1 = now () in
  R.finish t;
  expect
    (sprintf "process first: the copy is killed (%.2fs)" (now () -. t1))
    Float.(now () -. t1 < 2.);
  expect "process first: no child left" (no_children ());
  (* end to end, on two games of the POPL 2024 artifact: that corpus is fetched
     (script/fetch_benchmarks.sh popl2024) rather than tracked, so a tree
     without it skips this part and says so *)
  let quick = "benchmarks/muCLP/popl2024/neider-box.hes"
  and slow = "benchmarks/muCLP/popl2024/cinderella-20.hes" in
  if not (Sys_unix.file_exists_exn quick && Sys_unix.file_exists_exn slow) then
    printf "skip end to end (%s or %s absent: script/fetch_benchmarks.sh popl2024)\n"
      quick slow
  else begin
    let dir = Filename_unix.temp_dir "race_plain_tag" "" in
    let write_fields name fields =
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
    let write_cfg name ~race =
      write_fields name [ ("race_check_plain_spacer", `Bool race) ]
    in
    let on = write_cfg "on.json" ~race:true
    and off = write_cfg "off.json" ~race:false
    and rung =
      write_fields "rung.json"
        [ ("race_check_plain_spacer_after_first_rung", `Bool true) ]
    and rung1 =
      (* a first budget of 1 s, so that a check runs out of it at once *)
      write_fields "rung1.json"
        [
          ("race_check_plain_spacer_after_first_rung", `Bool true);
          ("chc_initial_timeout", `Int 1);
        ]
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
    let fin_off, out_off = run ~cfg:off ~input:quick ~secs:60. in
    let fin_on, out_on = run ~cfg:on ~input:quick ~secs:60. in
    expect "end to end: both runs finish" (fin_off && fin_on);
    expect
      (sprintf "end to end: the verdict on is the verdict off (%s)"
         (Option.value (verdict_of out_on) ~default:"none"))
      (Option.is_some (verdict_of out_off)
      && Option.equal String.equal (verdict_of out_on) (verdict_of out_off));
    (* which side decides first depends on the machine's load (the plain
       Spacer usually decides this game first); either way the check was
       raced and one side's answer made the run *)
    let copy_won = lines_with out_on "mustrat-race-plain: copy win"
    and process_won = lines_with out_on "mustrat-race-plain: process win" in
    expect
      (sprintf "end to end: the check was raced and one side decided it (copy %d, process %d)"
         (List.length copy_won) (List.length process_won))
      (not (List.is_empty copy_won && List.is_empty process_won));
    expect "end to end: nothing of the run is left after its exit"
      (none_tagged ~within:1. dir);
    (* the race after the first rung: a game whose checks all decide at their
       first budget forks nothing and answers as without the field *)
    let fin_rung, out_rung = run ~cfg:rung ~input:quick ~secs:60. in
    let started = lines_with out_rung "mustrat-race-plain: process"
    and copies = lines_with out_rung "mustrat-race-plain: copy"
    and first = lines_with out_rung "mustrat-race-plain: first-rung" in
    expect
      (sprintf
         "rung, decided at the first budget: same verdict (%s), no race \
          (%d first-rung checks, %d raced, %d copy lines)"
         (Option.value (verdict_of out_rung) ~default:"none")
         (List.length first) (List.length started) (List.length copies))
      (fin_rung
      && Option.equal String.equal (verdict_of out_rung) (verdict_of out_off)
      && (not (List.is_empty first))
      && List.is_empty started && List.is_empty copies);
    (* a game whose first check runs out of a 1 s budget: that check is not
       raced, a later one (at 2 s or more) is *)
    let out = Filename.concat dir "rung1.out" in
    let pid = spawn_main ~cfg:rung1 ~input:slow ~out in
    let deadline = now () +. 40. in
    let rec until_raced () =
      if
        (not (List.is_empty (lines_with out "mustrat-race-plain: process")))
        || Float.(now () > deadline)
      then ()
      else (
        delay 0.1;
        until_raced ())
    in
    until_raced ();
    Signal_unix.send_i Signal.kill (`Pid pid);
    ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
    let budget_of l =
      List.find_map (String.split l ~on:' ') ~f:(fun w ->
          Option.bind (String.chop_prefix w ~prefix:"budget=") ~f:Int.of_string_opt)
    in
    let race_lines =
      lines_with out "mustrat-race-plain: process"
      @ lines_with out "mustrat-race-plain: copy"
    and first = lines_with out "mustrat-race-plain: first-rung" in
    expect
      (sprintf
         "rung, a check out of its first budget: first-rung checks at 1 s \
          only (%d), a later check raced at a larger budget (%s)"
         (List.length first)
         (String.concat ~sep:"; " race_lines))
      ((not (List.is_empty first))
      && List.for_all first ~f:(fun l -> Option.equal Int.equal (budget_of l) (Some 1))
      && (not (List.is_empty race_lines))
      && List.for_all race_lines ~f:(fun l ->
             match budget_of l with Some b -> b > 1 | None -> false));
    expect "rung: nothing of the killed run is left within 1 s"
      (none_tagged ~within:1. dir);
    (* a run killed while a race is in flight *)
    let out = Filename.concat dir "killed.out" in
    let pid = spawn_main ~cfg:on ~input:slow ~out in
    let deadline = now () +. 40. in
    let rec until_first_race_over () =
      if
        (not (List.is_empty (lines_with out "mustrat-race-plain: process")))
        || Float.(now () > deadline)
      then ()
      else (
        delay 0.1;
        until_first_race_over ())
    in
    until_first_race_over ();
    (* a copy's Spacer stops at its budget *)
    let copy_none = lines_with out "mustrat-race-plain: copy none" in
    expect
      (sprintf "a forked copy's Spacer stops at its budget (%s)"
         (String.concat ~sep:"; " copy_none))
      (List.exists copy_none ~f:(fun l ->
           match String.split l ~on:' ' with
           | [ _; _; _; secs; budget ] -> (
               match
                 ( Float.of_string_opt (String.chop_suffix_exn secs ~suffix:"s"),
                   Option.bind (String.chop_prefix budget ~prefix:"budget=")
                     ~f:Float.of_string_opt )
               with
               | Some s, Some b -> Float.(s <= b +. 3.)
               | _ -> false)
           | _ -> false));
    (* wait for the next race to be in flight: the run and its copy *)
    let deadline = now () +. 30. in
    let rec in_flight () =
      let n = List.length (tagged dir) in
      if n >= 2 || Float.(now () > deadline) then n
      else (
        delay 0.05;
        in_flight ())
    in
    let racing_now = in_flight () in
    Signal_unix.send_i Signal.kill (`Pid pid);
    ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
    expect
      (sprintf "a run killed mid-race leaves nothing within 1 s (%d processes before)"
         racing_now)
      (racing_now >= 2 && none_tagged ~within:1. dir)
  end;
  (* last: the copy decides while the process waits after its timeout *)
  let module P = SPACER.Solver.Make (struct
    let config = spacer_file "./config/solver/spacer_cex.json"
  end) in
  let chc = win_chc () in
  (* the process has used Z3's timer before the fork *)
  expect "process: the plain Spacer wins the satisfiable CHC"
    (match P.solve ~timeout:(Some 20) chc with
    | Ok (PCSP.Problem.Sat _) -> true
    | _ -> false);
  let me = Core_unix.getpid () in
  match
    R.start (fun () ->
        MuStrat.ReaskInline.answer (fun () ->
            Or_error.map (P.solve ~timeout:(Some 20) chc) ~f:(fun s -> (s, -1))))
  with
  | `Won res ->
      expect "copy: handed the run under its own process id"
        (not (Pid.equal me (Core_unix.getpid ())));
      expect "copy: continues with the win"
        (match res with PCSP.Problem.Sat _, _ -> true | _ -> false);
      printf "%d ok, %d failed\n%!" !ok !bad;
      exit (if !bad = 0 then 0 else 1)
  | `Not_started ->
      expect "copy wins: a race started" false;
      printf "%d ok, %d failed\n%!" !ok !bad;
      exit 1
  | `Racing t ->
      (* the process's own check: a timeout at once *)
      R.wait_settled t ~ms:30000;
      R.finish t;
      expect "process: finish returned although the copy decided" false;
      printf "%d ok, %d failed\n%!" !ok !bad;
      exit 1
