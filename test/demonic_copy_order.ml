(* The order in which a timed-out MuStrat strategy check is handled, and how a
   restricted copy's answer is read ([MuStrat.Solver.TimeoutPath]).

   Checked on a stub of the steps (no solver is asked):
   - every mode tries the ground split first and the re-asks next; the copies
     come last unless [Read_before_copy_blind], and then directly before the
     copy-blind re-check;
   - a step that decides ends the path: the steps after it are not asked, a
     copy's win goes to [win] (the ordinary check's win rules) and never to
     [last] or to a verdict of its own;
   - a copy-blind re-check that decides nothing continues with the steps after
     it ([next]), so in the late order the copies are still reached;
   - a copy's answer is read as a win only when wins are read, and a
     counter-play is a play under every mode; any other answer is nothing;
   - the configuration's spelling of the three modes reads back.
   Two mutants (the copies before the ground split; a win read under
   [Not_read]) are run through the same checks and must be caught.

   Build and run with
     dune build test/demonic_copy_order.exe && ./_build/default/test/demonic_copy_order.exe *)
open Core
module TP = MuStrat.Solver.TimeoutPath
module C = MuStrat.Config

let ok = ref 0
let bad = ref 0

(* set while a mutant runs, whose violations are expected *)
let quiet = ref false

let fail what =
  incr bad;
  if not !quiet then print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  if not !quiet then print_endline ("ok    " ^ what)

let modes = C.[ Not_read; Read_after_copy_blind; Read_before_copy_blind ]

let name_of_mode m =
  match m with
  | C.Not_read -> "Not_read"
  | Read_after_copy_blind -> "Read_after_copy_blind"
  | Read_before_copy_blind -> "Read_before_copy_blind"

let show_steps l = String.concat ~sep:"," (List.map l ~f:TP.show_step)

(* the path run on a stub: [decide step] is what the step does; returns the
   steps asked in order and how the path ended *)
let run_stub ~order ~decide =
  let asked = ref [] in
  let ended =
    TP.run order
      ~ask:(fun step ~next ->
        asked := step :: !asked;
        match decide step with
        | `Next -> `Next
        | `Win -> `Win
        | `Decide -> `Done "decided"
        | `Continue_later ->
            (* the copy-blind re-check deciding nothing: it continues with
               the rest of the path itself *)
            `Done (next ()))
      ~win:(fun () -> "win")
      ~last:(fun () -> "last")
  in
  (List.rev !asked, ended)

(* the order checks, for an [order] function (the code's or a mutant) *)
let check_orders ~label order =
  let errors = ref [] in
  let err s = errors := s :: !errors in
  List.iter modes ~f:(fun m ->
      let o = order m in
      let asked, ended = run_stub ~order:o ~decide:(fun _ -> `Next) in
      if not (List.equal TP.equal_step asked o) then err "not every step asked in order";
      if not (String.equal ended "last") then err "nothing decided but not ended by last";
      (match o with
      | TP.Ground_split :: Reask_inline :: Reask_plain :: _ -> ()
      | _ -> err (sprintf "%s: %s does not start with the split and the re-asks" (name_of_mode m) (show_steps o)));
      let rec before a b = function
        | [] -> false
        | x :: rest -> if TP.equal_step x a then List.mem rest b ~equal:TP.equal_step else before a b rest
      in
      (match m with
      | C.Read_before_copy_blind ->
          if not (List.equal TP.equal_step (List.drop o 3) [ Copies; Copy_blind_recheck ]) then
            err (sprintf "early: copies not directly before the re-check: %s" (show_steps o))
      | _ ->
          if not (before Copy_blind_recheck Copies o) then
            err (sprintf "%s: copies before the re-check: %s" (name_of_mode m) (show_steps o)));
      (* a copy's win ends the path through [win] *)
      let asked, ended =
        run_stub ~order:o ~decide:(function TP.Copies -> `Win | _ -> `Next)
      in
      if not (String.equal ended "win") then err "a copy's win did not go to win";
      (match List.last asked with
      | Some TP.Copies -> ()
      | _ -> err (sprintf "a step asked after a copy's win: %s" (show_steps asked)));
      (* a decided split ends the path at once *)
      let asked, ended =
        run_stub ~order:o ~decide:(function TP.Ground_split -> `Decide | _ -> `Next)
      in
      if not (String.equal ended "decided" && List.length asked = 1) then
        err "a step asked after the split decided";
      (* the re-check deciding nothing continues with the steps after it *)
      let asked, ended =
        run_stub ~order:o ~decide:(function
          | TP.Copy_blind_recheck -> `Continue_later
          | _ -> `Next)
      in
      if not (List.equal TP.equal_step asked o && String.equal ended "last") then
        err (sprintf "the re-check's continuation skipped a step: %s" (show_steps asked)));
  match !errors with
  | [] -> pass (sprintf "%s: orders, wins and continuations as specified" label)
  | es -> fail (sprintf "%s: %s" label (String.concat ~sep:"; " (List.rev es)))

let cex = PCSP.Problem.Formula (Ast.LogicOld.Formula.mk_true ())

let answers =
  PCSP.Problem.
    [
      ("sat", Sat Map.Poly.empty);
      ("counter-play", Unsat (Some cex));
      ("unsat without play", Unsat None);
      ("external", Unsat (Some (External "x")));
      ("timeout", Timeout);
      ("unknown", Unknown);
    ]

let check_outcomes ~label outcome =
  let errors = ref [] in
  List.iter modes ~f:(fun m ->
      List.iter answers ~f:(fun (an, sol) ->
          let got =
            match outcome m sol with `Won -> "won" | `Play _ -> "play" | `None -> "none"
          in
          let want =
            match (m, an) with
            | (C.Read_after_copy_blind | Read_before_copy_blind), "sat" -> "won"
            | _, "counter-play" -> "play"
            | _ -> "none"
          in
          if not (String.equal got want) then
            errors := sprintf "%s/%s: %s, want %s" (name_of_mode m) an got want :: !errors));
  match !errors with
  | [] -> pass (sprintf "%s: a copy's win read only when wins are read" label)
  | es -> fail (sprintf "%s: %s" label (String.concat ~sep:"; " (List.rev es)))

let () =
  check_orders ~label:"code" TP.order;
  check_outcomes ~label:"code" TP.copy_outcome;
  (* mutants: each must be caught *)
  let caught f =
    let b = !bad and o = !ok in
    quiet := true;
    f ();
    quiet := false;
    let c = !bad > b in
    bad := b;
    ok := o;
    c
  in
  if
    caught (fun () ->
        check_orders ~label:"mutant (copies first)" (fun m ->
            TP.Copies :: List.filter (TP.order m) ~f:(Fn.non (TP.equal_step Copies))))
  then pass "mutant with the copies before the ground split caught"
  else fail "mutant with the copies before the ground split not caught";
  if
    caught (fun () ->
        check_outcomes ~label:"mutant (win read under Not_read)" (fun _ sol ->
            TP.copy_outcome C.Read_after_copy_blind sol))
  then pass "mutant reading a win under Not_read caught"
  else fail "mutant reading a win under Not_read not caught";
  (* the configuration's spelling *)
  let round =
    List.for_all modes ~f:(fun m ->
        match C.demonic_copy_wins_of_yojson (C.demonic_copy_wins_to_yojson m) with
        | Ok m' -> Stdlib.( = ) m m'
        | Error _ -> false)
  in
  let early =
    match
      C.demonic_copy_wins_of_yojson (Yojson.Safe.from_string {|["Read_before_copy_blind"]|})
    with
    | Ok C.Read_before_copy_blind -> true
    | _ -> false
  in
  if round && early then pass "the three modes read back from their JSON spelling"
  else fail "a mode does not read back from its JSON spelling";
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
