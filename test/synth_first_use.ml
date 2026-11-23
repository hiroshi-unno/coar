(* The synthesis phase built at its first use ([build_synthesizer_on_first_use]
 * of the coordinator) instead of with the other phases before the loop.  What
 * is held:
 *
 *   answers: over the whole solver, with the Houdini pre-pass raced in a
 *            forked copy and run in sequence, the switch gives the answer the
 *            switch-off solver gives on small problems (a declared conjunction
 *            that is a solution, one that misses the goal of an
 *            unsatisfiable problem, nothing declared, an unsatisfiable problem
 *            with nothing declared), and leaves no child process behind;
 *   order:   on a problem the loop answers, with the switch on the synthesizer is built inside the loop's
 *            first synthesis phase, after the pre-pass copy was forked, and
 *            with it off inside the loop's initialisation, before it (read
 *            off the phase account's paths);
 *   copy:    a copy that answers with the pre-pass's solution never builds a
 *            synthesizer when the switch is on, and one that takes the run
 *            over with counterexamples builds its own at first use.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/synth_first_use.exe && ./_build/default/test/synth_first_use.exe *)

open Core
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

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

let parse text =
  let file = Filename_unix.temp_file "synth_first_use" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let one_loop ~goal decl =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
%s
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) %s) false)))
(check-sat)
|}
    decl goal

let atoms = "(set-info :candidates (P ((x Int)) ((>= x 0) (<= x 10) (= x 0))))"
let solvable = one_loop ~goal:"(> x 10)" atoms
let missing = one_loop ~goal:"(> x 5)" atoms
let undeclared = one_loop ~goal:"(> x 10)" ""
let refuted = one_loop ~goal:"(> x 5)" ""

(* a problem the loop answers: the invariant [y = 2x] is in no clause, so no
   pre-pass candidate is inductive and enough, and the synthesizer is run *)
let synthesized =
  {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (P (+ x 1) (+ y 2)))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (= x 5) (not (= y 10))) false)))
(check-sat)
|}

let solver ~parallel ~first_use () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  let coord =
    match cfg.PCSat.Config.coordinator with
    | Common.Util.ExtFile.Instance c -> c
    | Common.Util.ExtFile.Filename _ -> failwith "coordinator not loaded"
  in
  let phase_list =
    List.map coord.Coordination.Coordinator.Config.phase_list ~f:(function
      | Coordination.Coordinator.Config.V (Common.Util.ExtFile.Instance v) ->
          Coordination.Coordinator.Config.V
            (Common.Util.ExtFile.Instance
               {
                 v with
                 Validation.Validator.Config.houdini =
                   (let h = v.Validation.Validator.Config.houdini in
                    {
                      h with
                      schedule =
                        HoudiniConfig.Switch.schedule_of
                          ~before_synthesis:
                            (HoudiniConfig.Switch.before_synthesis h)
                          ~in_parallel:parallel
                          ~declared_atoms:
                            (HoudiniConfig.Switch.declared_atoms h)
                          ~after_ms:(HoudiniConfig.Switch.after_ms h)
                          ~parallel_unbounded:
                            (HoudiniConfig.Switch.parallel_unbounded h)
                          ~parallel_budget_ms:
                            (HoudiniConfig.Switch.parallel_budget_ms h);
                    });
               })
      | Coordination.Coordinator.Config.V _ -> failwith "validator not loaded"
      | p -> p)
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.coordinator =
        Common.Util.ExtFile.Instance
          {
            coord with
            phase_list;
            Coordination.Coordinator.Config.build_synthesizer_on_first_use =
              first_use;
          };
      check_solution = false;
    }

(* the phase account's paths that end in the synthesizer's build *)
let build_paths () =
  Stdlib.Hashtbl.fold
    (fun path _ acc ->
      if String.is_suffix path ~suffix:"build-S" then path :: acc else acc)
    Common.PhaseTime.table []

let solve ~parallel ~first_use text =
  Stdlib.Hashtbl.reset Common.PhaseTime.table;
  let (module S : PCSat.Solver.SolverType) = solver ~parallel ~first_use () in
  let answer =
    match S.solve (parse text) with
    | Ok (PCSP.Problem.Sat _, _) -> "sat"
    | Ok (PCSP.Problem.Unsat _, _) -> "unsat"
    | Ok _ -> "other"
    | Error _ -> "error"
  in
  (answer, build_paths ())

let () =
  (* the account on, without its report at exit or its signal watcher *)
  Common.PhaseTime.on := true;
  List.iter
    [
      ("synthesized", synthesized, "sat");
      ("solvable", solvable, "sat");
      ("missing", missing, "unsat");
      ("undeclared", undeclared, "sat");
      ("refuted", refuted, "unsat");
    ]
    ~f:(fun (name, text, expected) ->
      List.iter [ false; true ] ~f:(fun parallel ->
          let mode = if parallel then "raced" else "in sequence" in
          let me = Core_unix.getpid () in
          let off, off_paths = solve ~parallel ~first_use:false text in
          let off_by_copy = not (Pid.equal me (Core_unix.getpid ())) in
          let me = Core_unix.getpid () in
          let on, on_paths = solve ~parallel ~first_use:true text in
          let by_copy = not (Pid.equal me (Core_unix.getpid ())) in
          check
            (sprintf "answers %s (%s): on %s, off %s, expected %s%s" name mode
               on off expected
               (if by_copy then ", answered by the copy" else ""))
            (String.equal on off && String.equal on expected);
          check
            (sprintf "answers %s (%s): no child process left" name mode)
            (List.is_empty (children ()));
          (* the order is read where the loop ran a synthesis in this process:
             the problem made for it must give paths, and every path read must
             be on the side its setting puts it *)
          (* a phase path names its enclosing phases ("given-problem/cegis-init/build-S"),
             and an enclosing phase may be added above the loop's, so the path is read for
             a [cegis-init] component rather than for a fixed prefix *)
          let in_init p =
            List.mem (String.split p ~on:'/') "cegis-init" ~equal:String.equal
          in
          let paths_ok ~needed ~inside paths =
            ((not needed) || not (List.is_empty paths))
            && List.for_all paths ~f:(fun p -> Bool.equal inside (in_init p))
          in
          let needed = String.equal name "synthesized" in
          if not off_by_copy then
            check
              (sprintf "order %s (%s): off builds in the initialisation [%s]"
                 name mode
                 (String.concat ~sep:"; " off_paths))
              (paths_ok ~needed ~inside:true off_paths);
          if by_copy && needed then
            (* the copy took the run over with counterexamples, so it ran
               the loop and built its own synthesizer there *)
            check
              (sprintf
                 "copy %s (%s): the copy that ran the loop built at first use \
                  [%s]"
                 name mode
                 (String.concat ~sep:"; " on_paths))
              (paths_ok ~needed ~inside:false on_paths)
          else if by_copy then
            check
              (sprintf "copy %s (%s): the answering copy built nothing [%s]"
                 name mode
                 (String.concat ~sep:"; " on_paths))
              (List.is_empty on_paths)
          else
            check
              (sprintf
                 "order %s (%s): on builds at first use, outside the \
                  initialisation [%s]"
                 name mode
                 (String.concat ~sep:"; " on_paths))
              (paths_ok ~needed ~inside:false on_paths)));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
