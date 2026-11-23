(* Does the phase-time account (Common.PhaseTime) keep its contract?

   Each case runs in a child process (this executable re-run with an argument),
   its stderr read back by the parent:
   - off: the switch off, phases entered, normal exit -- nothing is printed;
   - exit: the switch on, nested phases and stages, normal exit -- one report,
     reason=exit, every phase present, the top-level phases summing to no more
     than the wall clock, and a parent at least as long as its children;
   - term: the switch on, the child inside a phase that does not return (a
     long blocking call, as a solver call that does not come back to OCaml),
     killed by SIGTERM -- a report with reason=sigterm printed within a second
     of the signal, the open phase charged and marked open, exit status 143,
     and the top-level sum again no more than the wall clock; the same
     report and status when the account's SIGTERM handler was re-installed
     after [enable] (as a solver arming its own handler and putting the old
     one back does); with COAR_PHASE_WATCH_C set, the C watcher's known
     limitation instead: the child dies by SIGTERM with no report.
   - race: a computation raced in a forked copy ([ParallelRace]) that answers
     while the process is busy, so that the copy takes over the run -- with
     the switch on, the copy's own phases (the raced computation, from the
     fork, and the phases it enters after taking over) are reported with the
     label phase-time-copy before the process's report, at the copy's exit
     and, when SIGTERM reaches the process during the copy's continuation, as
     an open phase within a second or two; with the switch off nothing is
     printed in either form.
   - the report's header carries [signal=], when the termination signal's
     handler ran, and the account's clock ([now]) advances with a sleep.
   Prints one line per case and a tally; exits non-zero on a failure. *)

(* [n] forked queries through [ForkedQuery.run]; each must come back with its
   value, as it does without the account *)
let forks n =
  let ok = ref 0 in
  for i = 1 to n do
    match PCSatCommon.ForkedQuery.run ~ms:5000 (fun () -> i * i) with
    | Some v when v = i * i -> incr ok
    | _ -> ()
  done;
  Printf.eprintf "forks: %d of %d\n%!" !ok n

(* the race cases: the process works in phase "loop" until the copy, which
   answers after phase "raced", takes over and runs phase "after" (and, in
   [race-term], the phase "stuck" that does not return) *)
let race mode =
  let open Common.PhaseTime in
  let on = mode <> "race-off" in
  if on then enable ();
  let busy secs =
    let t = Common.PhaseTime.now () in
    while Common.PhaseTime.now () -. t < secs do
      ()
    done
  in
  with_phase "before" (fun () -> busy 0.05);
  match
    with_phase "fork" (fun () ->
        PCSatCommon.ParallelRace.start
          ~report:(fun () -> report ~reason:"copy-answered")
          (fun () ->
            busy 0.2;
            z3 (fun () -> busy 0.05);
            Some ()))
  with
  | `Won () ->
      with_phase "after" (fun () -> busy 0.1);
      if mode = "race-term" then
        with_phase "stuck" (fun () ->
            prerr_endline "ready";
            Unix.sleepf 30.);
      exit 0
  | `Racing _ ->
      with_phase "loop" (fun () -> Unix.sleepf 30.);
      exit 3
  | `Not_started ->
      prerr_endline "not started";
      exit 4

let child mode =
  let open Common.PhaseTime in
  if String.length mode > 5 && String.sub mode 0 5 = "race-" then race mode;
  if mode = "hooks-once" then (
    enable ();
    at_report (fun () -> prerr_endline "hook: once");
    report ~reason:"hooks";
    report ~reason:"again";
    exit 0);
  if mode = "hooks-failure" then (
    enable ();
    at_report (fun () -> prerr_endline "hook: a");
    at_report (fun () -> failwith "ordinary hook failure");
    at_report (fun () -> prerr_endline "hook: b");
    report ~reason:"hooks";
    exit 0);
  if mode = "hooks-timeout" then (
    enable ();
    at_report (fun () -> raise Common.Timer.Timeout);
    (try
       report ~reason:"hooks";
       prerr_endline "hook: timeout swallowed";
       exit 2
     with Common.Timer.Timeout -> prerr_endline "hook: timeout propagated");
    exit 0);
  if mode = "fork-off" then (
    forks 20;
    exit 0);
  if mode = "fork-on" then (
    enable ();
    forks 20;
    with_phase "stuck" (fun () ->
        prerr_endline "ready";
        Unix.sleepf 30.);
    exit 0);
  if mode <> "off" then enable ();
  let busy secs =
    let t = Common.PhaseTime.now () in
    while Common.PhaseTime.now () -. t < secs do
      ()
    done
  in
  with_phase "a" (fun () ->
      busy 0.05;
      with_phase "b" (fun () -> busy 0.05);
      let next, finish = stages () in
      next "s1";
      busy 0.02;
      next "s2";
      busy 0.02;
      finish ());
  (* an exception through a phase still closes it *)
  (try with_phase "c" (fun () -> busy 0.01; failwith "x") with Failure _ -> ());
  z3 (fun () -> busy 0.01);
  if mode = "term-displaced" then
    (* a solver that arms its own SIGTERM handler and puts the old one back,
       as the HorSat2 wrapper does: the account's handler is installed anew
       at the system level, over a C handler if one was installed *)
    Sys.set_signal Sys.sigterm (Sys.signal Sys.sigterm Sys.Signal_default);
  if mode = "term" || mode = "term-displaced" then
    with_phase "stuck" (fun () ->
        prerr_endline "ready";
        Unix.sleepf 30.);
  exit 0

let read_all fd =
  let b = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let rec go () =
    match Unix.read fd chunk 0 4096 with
    | 0 -> ()
    | n ->
        Buffer.add_subbytes b chunk 0 n;
        go ()
  in
  go ();
  Buffer.contents b

let run mode ~kill_after =
  let r, w = Unix.pipe () in
  let pid =
    Unix.create_process Sys.executable_name
      [| Sys.executable_name; "--child"; mode |]
      Unix.stdin Unix.stdout w
  in
  Unix.close w;
  let before = Buffer.create 256 in
  let killed_at =
    match kill_after with
    | None -> None
    | Some secs ->
        (* wait for the child to be inside the phase that does not return,
           keeping the lines it printed before *)
        let ic = Unix.in_channel_of_descr r in
        let rec wait () =
          let l = input_line ic in
          if l <> "ready" then (
            Buffer.add_string before (l ^ "\n");
            wait ())
        in
        wait ();
        Unix.sleepf secs;
        Unix.kill pid Sys.sigterm;
        Some (Common.PhaseTime.now ())
  in
  let out = Buffer.contents before ^ read_all r in
  let finished = Common.PhaseTime.now () in
  let _, st = Unix.waitpid [] pid in
  (out, st, Option.map (fun t -> finished -. t) killed_at)

let lines_of out =
  List.filter
    (fun l -> String.length l > 11 && String.sub l 0 11 = "phase-time:")
    (String.split_on_char '\n' out)

(* "phase-time: <path> <secs> <count>[ open=k]" *)
let rows out =
  List.filter_map
    (fun l ->
      match String.split_on_char ' ' l with
      | _ :: path :: secs :: _ when not (String.contains path '=') ->
          Some (path, float_of_string secs, l)
      | _ -> None)
    (lines_of out)

let header_field out key =
  match lines_of out with
  | h :: _ ->
      List.find_map
        (fun kv ->
          match String.split_on_char '=' kv with
          | [ k; v ] when k = key -> Some v
          | _ -> None)
        (String.split_on_char ' ' h)
  | [] -> None

let failures = ref 0
let cases = ref 0

let check name ok detail =
  incr cases;
  if not ok then incr failures;
  Printf.printf "%s %s%s\n" (if ok then "ok  " else "FAIL") name
    (if ok then "" else ": " ^ detail)

let sum_ok out =
  let wall = Option.map float_of_string (header_field out "wall") in
  let top =
    List.fold_left
      (fun acc (p, t, _) -> if String.contains p '/' then acc else acc +. t)
      0. (rows out)
  in
  match wall with
  | Some w -> (top <= w +. 1e-6, Printf.sprintf "top %.3f wall %.3f" top w)
  | None -> (false, "no wall field")

let () =
  match Array.to_list Sys.argv with
  | [ _; "--child"; mode ] -> child mode
  | _ ->
      (* the account's clock advances with a relative sleep, as the
         monotonic clock does *)
      let a = Common.PhaseTime.now () in
      Unix.sleepf 0.2;
      let d = Common.PhaseTime.now () -. a in
      check "clock: now advances by a 0.2 s sleep" (d >= 0.19 && d < 1.0)
        (Printf.sprintf "%.3f" d);
      let out, st, _ = run "off" ~kill_after:None in
      check "off: nothing printed"
        (lines_of out = [] && st = Unix.WEXITED 0)
        out;
      let occurrences marker out =
        List.length (List.filter (( = ) marker) (String.split_on_char '\n' out))
      in
      let before_header marker out =
        let rec go = function
          | [] -> false
          | line :: rest ->
              if line = marker then true
              else if
                String.length line >= 11 && String.sub line 0 11 = "phase-time:"
              then false
              else go rest
        in
        go (String.split_on_char '\n' out)
      in
      let headers out =
        List.filter
          (fun line -> String.starts_with ~prefix:"phase-time: reason=" line)
          (String.split_on_char '\n' out)
      in
      let out, st, _ = run "hooks-once" ~kill_after:None in
      check "hooks: repeated reports invoke the hook once before the header"
        (st = Unix.WEXITED 0
        && occurrences "hook: once" out = 1
        && before_header "hook: once" out
        && List.length (headers out) = 1)
        out;
      let out, st, _ = run "hooks-failure" ~kill_after:None in
      check
        "hooks: an ordinary failure leaves other hooks and the report intact"
        (st = Unix.WEXITED 0
        && List.for_all
             (fun marker ->
               occurrences marker out = 1 && before_header marker out)
             [ "hook: a"; "hook: b" ]
        && List.length (headers out) = 1)
        out;
      let out, st, _ = run "hooks-timeout" ~kill_after:None in
      check "hooks: a timeout propagates to the report's caller"
        (st = Unix.WEXITED 0
        && occurrences "hook: timeout propagated" out = 1
        && occurrences "hook: timeout swallowed" out = 0
        && headers out = [])
        out;
      let out, st, _ = run "exit" ~kill_after:None in
      check "exit: one report, reason=exit"
        (header_field out "reason" = Some "exit" && st = Unix.WEXITED 0)
        out;
      let have p = List.exists (fun (q, _, _) -> q = p) (rows out) in
      check "exit: every phase reported"
        (List.for_all have [ "a"; "a/b"; "a/s1"; "a/s2"; "c"; "z3" ])
        out;
      let ok, d = sum_ok out in
      check "exit: top-level phases sum to at most the wall clock" ok d;
      let t p =
        List.fold_left (fun acc (q, t, _) -> if q = p then t else acc) 0. (rows out)
      in
      check "exit: a parent covers its children"
        (t "a" +. 1e-6 >= t "a/b" +. t "a/s1" +. t "a/s2")
        out;
      check "exit: z3 total and count in the header"
        (header_field out "z3-checks" = Some "1")
        out;
      let out, st, delay = run "term" ~kill_after:(Some 0.3) in
      check "term: report printed, reason=sigterm, status 143"
        (header_field out "reason" = Some "sigterm" && st = Unix.WEXITED 143)
        out;
      check "term: the header says when the handler ran (signal=), within a \
             second before the report"
        (match
           ( Option.map float_of_string (header_field out "signal"),
             Option.map float_of_string (header_field out "wall") )
         with
        | Some sg, Some w -> sg <= w && w -. sg < 1.0
        | _ -> false)
        out;
      check "term: printed within a second of the signal"
        (match delay with Some d -> d < 1.0 | None -> false)
        (Printf.sprintf "%s" (match delay with Some d -> string_of_float d | None -> "-"));
      check "term: the phase that did not return is charged and open"
        (List.exists
           (fun (p, t, l) ->
             p = "stuck" && t >= 0.25
             &&
             let n = String.length l in
             n > 6 && String.sub l (n - 6) 6 = "open=1")
           (rows out))
        out;
      let ok, d = sum_ok out in
      check "term: top-level phases sum to at most the wall clock" ok d;
      (* With COAR_PHASE_WATCH_C the C handler reads as the default action
         to OCaml, so putting "the old handler" back leaves SIGTERM at its
         default: the child dies by the signal with no report.  That is the
         option's known limitation, pinned here so a change to it is seen. *)
      let c_watch = Option.is_some (Sys.getenv_opt "COAR_PHASE_WATCH_C") in
      let out, st, delay = run "term-displaced" ~kill_after:(Some 0.3) in
      if c_watch then
        check "term after the handler was re-installed (C watcher): the known \
               limitation, killed by SIGTERM with no report"
          (st = Unix.WSIGNALED Sys.sigterm && header_field out "reason" = None)
          out
      else
        check "term after the handler was re-installed: report, reason=sigterm, \
               status 143, within a second"
          (header_field out "reason" = Some "sigterm"
          && st = Unix.WEXITED 143
          && match delay with Some d -> d < 1.0 | None -> false)
          out;
      let has s out =
        List.exists (fun l -> l = s) (String.split_on_char '\n' out)
      in
      let out_off, _, _ = run "fork-off" ~kill_after:None in
      check "fork, off: every forked query answers" (has "forks: 20 of 20" out_off)
        out_off;
      let out_on, st, delay = run "fork-on" ~kill_after:(Some 0.3) in
      check "fork, on: every forked query answers, as with the report off"
        (has "forks: 20 of 20" out_on)
        out_on;
      check "fork, on: the watcher still reports a SIGTERM after the forks"
        (header_field out_on "reason" = Some "sigterm"
        && st = Unix.WEXITED 143
        && match delay with Some d -> d < 1.0 | None -> false)
        out_on;
      check "fork, on: no forked child printed a report"
        (List.length
           (List.filter
              (fun l -> String.length l > 19 && String.sub l 0 19 = "phase-time: reason=")
              (String.split_on_char '\n' out_on))
        = 1)
        out_on;
      (* a copy that takes over the run *)
      let prefixed p l =
        let n = String.length p in
        String.length l > n && String.sub l 0 n = p
      in
      let copy_lines out =
        List.filter (prefixed "phase-time-copy:") (String.split_on_char '\n' out)
      in
      let copy_rows out =
        List.filter_map
          (fun l ->
            match String.split_on_char ' ' l with
            | _ :: path :: secs :: _ when not (String.contains path '=') ->
                Some (path, float_of_string secs, l)
            | _ -> None)
          (copy_lines out)
      in
      let copy_field out key =
        match copy_lines out with
        | h :: _ ->
            List.find_map
              (fun kv ->
                match String.split_on_char '=' kv with
                | [ k; v ] when k = key -> Some v
                | _ -> None)
              (String.split_on_char ' ' h)
        | [] -> None
      in
      (* every report line is whole, and the copy's report comes first *)
      let ordered out =
        let ls =
          List.filter
            (fun l -> prefixed "phase-time:" l || prefixed "phase-time-copy:" l)
            (String.split_on_char '\n' out)
        in
        let rec go seen_parent = function
          | [] -> true
          | l :: rest ->
              if prefixed "phase-time-copy:" l then (not seen_parent) && go false rest
              else go true rest
        in
        go false ls
        && List.for_all
             (fun l ->
               List.length (String.split_on_char ':' l) = 2
               && (String.contains l '=' || List.length (String.split_on_char ' ' l) >= 4))
             ls
      in
      let out, st, _ = run "race-exit" ~kill_after:None in
      let crow p = List.find_opt (fun (q, _, _) -> q = p) (copy_rows out) in
      check "race, exit: the copy reports, reason=exit, before the process"
        (copy_field out "reason" = Some "exit"
        && header_field out "reason" = Some "copy-answered"
        && ordered out && st = Unix.WEXITED 0)
        out;
      check "race, exit: the copy's report has the raced phase, its solver time and what came after"
        (match (crow "fork", crow "fork/z3", crow "after") with
        | Some (_, f, _), Some (_, z, _), Some (_, a, _) ->
            f >= 0.2 && z >= 0.04 && a >= 0.09
        | _ -> false)
        out;
      check "race, exit: the copy's report leaves out what the process accounted before the fork"
        (crow "before" = None && crow "loop" = None
        && match copy_field out "from" with
           | Some f -> float_of_string f >= 0.05
           | None -> false)
        out;
      let ok, d =
        let wall = Option.map float_of_string (copy_field out "wall") in
        let top =
          List.fold_left
            (fun acc (p, t, _) -> if String.contains p '/' then acc else acc +. t)
            0. (copy_rows out)
        in
        match wall with
        | Some w -> (top <= w +. 1e-6, Printf.sprintf "top %.3f wall %.3f" top w)
        | None -> (false, "no wall field")
      in
      check "race, exit: the copy's top-level phases sum to at most its wall clock" ok d;
      let out, st, delay = run "race-term" ~kill_after:(Some 0.3) in
      check "race, term: the copy reports, reason=sigterm, then the process, status 143"
        (copy_field out "reason" = Some "sigterm"
        && header_field out "reason" = Some "sigterm"
        && ordered out && st = Unix.WEXITED 143)
        out;
      check "race, term: both reports within two seconds of the signal"
        (match delay with Some d -> d < 2.0 | None -> false)
        (match delay with Some d -> string_of_float d | None -> "-");
      check "race, term: the copy's phase that did not return is charged and open"
        (List.exists
           (fun (p, t, l) ->
             p = "stuck" && t >= 0.25
             &&
             let n = String.length l in
             n > 6 && String.sub l (n - 6) 6 = "open=1")
           (copy_rows out)
        && crow "after" <> None)
        out;
      let out, st, _ = run "race-off" ~kill_after:None in
      check "race, off: nothing printed"
        (List.for_all
           (fun l -> not (prefixed "phase-time" l))
           (String.split_on_char '\n' out)
        && st = Unix.WEXITED 0)
        out;
      Printf.printf "phase_time: %d of %d passed\n" (!cases - !failures) !cases;
      exit (if !failures = 0 then 0 else 1)
