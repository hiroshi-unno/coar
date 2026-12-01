(* The two claims of [ParallelRace] ([races.two_claims] of the PCSat
 * configuration): the right to take over the computation and the right to
 * print the verdict, given apart.  Copies here are fakes: a "continuing" copy
 * answers with a point to continue from ([final] false, as the Houdini copy's
 * failed fixed point with its counterexamples), then computes for a while and
 * asks for the verdict where the solver prints one
 * ([Common.ForkGuard.before_verdict]); a "final" copy answers with a verdict.
 * Each copy given the right to print appends a line to a marker file, as the
 * solver would print its verdict.  What is held:
 *
 *   on, the process answers: both copies still busy, the process finishes its
 *          races; no copy prints and no child is left;
 *   on, a final copy after a continuing one: the continuing copy takes the
 *          computation over first; the final copy, answering while it
 *          computes, is given the verdict and prints, once; the continuing
 *          copy is killed and never prints;
 *   on, the continuing copy asks first: it is given the verdict and prints,
 *          once; the final copy answering later never prints;
 *   off: a final copy after a continuing one never prints; the continuing
 *          copy prints once (the old lock-out, unchanged).
 *
 * The scenarios a copy wins come one after another, each continuing in the
 * copy that won the previous one: the last winner prints the tally, and the
 * exit status the shell sees is that copy's.
 *
 *   dune build test/race_two_claims.exe && ./_build/default/test/race_two_claims.exe *)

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

let delay = Caml_threads.Thread.delay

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
  go 30

(* a process that no longer runs: absent, or a zombie awaiting its reaper *)
let gone pid =
  match In_channel.read_all (sprintf "/proc/%d/stat" pid) with
  | exception _ -> true
  | stat -> (
      match String.rsplit2 stat ~on:')' with
      | Some (_, rest) -> String.is_prefix (String.strip rest) ~prefix:"Z"
      | None -> false)

let append file line =
  Out_channel.with_file file ~append:true ~f:(fun oc ->
      Out_channel.output_string oc (line ^ "\n"))

let lines file =
  try In_channel.read_lines file |> List.filter ~f:(Fn.non String.is_empty)
  with _ -> []

let me () = Pid.to_int (Core_unix.getpid ())

(* the race's answer: a point to continue from, or a verdict *)
type answer = Continue | Final

let final = function Continue -> false | Final -> true

(* one scenario.  [cont_at] and [final_at]: when each copy answers (s after
   its fork); [cont_works]: how long the continuing copy computes before it
   asks for the verdict.  Returns, in the copy that printed (the run from
   then on), its label; in the process, [None] once both races are finished
   by the process itself. *)
let scenario ~marks ~cont_at ~cont_works ~final_at ~process_busy =
  let answer_at v s () =
    delay s;
    Some v
  in
  let print label =
    (* as the solver: ask for the right to print, then print *)
    Common.ForkGuard.before_verdict ();
    append marks (sprintf "%s %d" label (me ()));
    Some label
  in
  match
    PCSatCommon.ParallelRace.start ~final (answer_at Continue cont_at)
  with
  | `Not_started -> None
  | `Won Continue ->
      append marks (sprintf "started-continue %d" (me ()));
      (* the continuation: computes, then reaches its verdict *)
      delay cont_works;
      print "continue"
  | `Won Final -> None
  | `Racing a -> (
      match PCSatCommon.ParallelRace.start ~final (answer_at Final final_at) with
      | `Not_started -> None
      | `Won Final ->
          let r = print "final" in
          (* as the solver does on the way out: the enclosing race (the
             continuing copy's, a sibling's) is finished *)
          PCSatCommon.ParallelRace.finish a;
          r
      | `Won Continue -> None
      | `Racing b ->
          (* busy, as the loop is; parked at a safe point after a hand-over *)
          let steps = Float.to_int (process_busy /. 0.05) in
          for _ = 1 to steps do
            PCSatCommon.ParallelRace.park_if_handed ();
            delay 0.05
          done;
          PCSatCommon.ParallelRace.finish b;
          PCSatCommon.ParallelRace.finish a;
          ignore (print "process" : string option);
          None)

let fresh () = Filename_unix.temp_file "race_two_claims" ".marks"

let labels file =
  List.filter_map (lines file) ~f:(fun l ->
      match String.lsplit2 l ~on:' ' with
      | Some (lab, _) when not (String.is_prefix lab ~prefix:"started") ->
          Some lab
      | _ -> None)

let started_pid file =
  List.find_map (lines file) ~f:(fun l ->
      match String.lsplit2 l ~on:' ' with
      | Some ("started-continue", p) -> Int.of_string_opt p
      | _ -> None)

let () =
  List.iter [ Sys_unix.Break; Common.Timer.Timeout ] ~f:(fun exn ->
      check "verdict claim preserves a process-control exception"
        (match
           PCSatCommon.ParallelRace.with_claim_lock (fun () -> raise exn)
         with
        | exception caught -> phys_equal caught exn
        | _ -> false);
      check "verdict claim reacquires after a process-control exception"
        (PCSatCommon.ParallelRace.with_claim_lock (fun () -> true)));
  PCSatCommon.ParallelRace.two_claims := true;
  (* ---- on, the process answers ---- *)
  let marks = fresh () in
  (match
     scenario ~marks ~cont_at:3. ~cont_works:0. ~final_at:3. ~process_busy:0.2
   with
  | Some _ -> check "on, process first: no copy prints" false
  | None ->
      check
        (sprintf "on, process first: the process printed alone (%s)"
           (String.concat ~sep:"," (labels marks)))
        (List.equal String.equal (labels marks) [ "process" ]);
      check "on, process first: no child left" (no_children ()));
  (* ---- on, a final copy after a continuing one: the final copy prints ---- *)
  let marks = fresh () in
  let first = me () in
  (match
     scenario ~marks ~cont_at:0.3 ~cont_works:3. ~final_at:1.2 ~process_busy:30.
   with
  | None -> check "on, final after continuing: a copy prints" false
  | Some label ->
      (* past the time the continuing copy would have printed *)
      delay 3.5;
      check
        (sprintf
           "on, final after continuing: the final copy printed, once (%s, by \
            %s)"
           (String.concat ~sep:"," (labels marks))
           label)
        (List.equal String.equal (labels marks) [ "final" ]
        && String.equal label "final" && me () <> first);
      check "on, final after continuing: the continuing copy took over first"
        (Option.is_some (started_pid marks));
      check "on, final after continuing: the continuing copy is gone"
        (match started_pid marks with Some p -> gone p | None -> false);
      check "on, final after continuing: no child left" (no_children ()));
  (* ---- on, the continuing copy asks first: it prints ---- *)
  let marks = fresh () in
  let before = me () in
  (match
     scenario ~marks ~cont_at:0.3 ~cont_works:0.5 ~final_at:2. ~process_busy:30.
   with
  | None -> check "on, continuing asks first: a copy prints" false
  | Some label ->
      (* past the time the final copy answers *)
      delay 2.5;
      check
        (sprintf
           "on, continuing asks first: the continuing copy printed, once (%s, \
            by %s)"
           (String.concat ~sep:"," (labels marks))
           label)
        (List.equal String.equal (labels marks) [ "continue" ]
        && String.equal label "continue" && me () <> before));
  (* ---- off: the continuing copy locks the final one out ---- *)
  PCSatCommon.ParallelRace.two_claims := false;
  let marks = fresh () in
  let before = me () in
  (match
     scenario ~marks ~cont_at:0.3 ~cont_works:3. ~final_at:1.2 ~process_busy:30.
   with
  | None -> check "off: a copy prints" false
  | Some label ->
      delay 0.5;
      check
        (sprintf "off: the continuing copy printed, once, the final one never (%s, by %s)"
           (String.concat ~sep:"," (labels marks))
           label)
        (List.equal String.equal (labels marks) [ "continue" ]
        && String.equal label "continue" && me () <> before));
  printf "race_two_claims: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
