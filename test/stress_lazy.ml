(* Are the module-level [lazy] values that solver domains force already
 * evaluated when the program starts, so that no two domains can force one at
 * once?
 *
 * OCaml 5 raises [Lazy.Undefined] in a domain that forces a lazy value another
 * domain is forcing at that moment.  MuVal runs its primal and dual problems in
 * parallel domains, and each runs the whole PCSat pipeline, so a module-level
 * [lazy] read on that pipeline (a flag read from the environment, typically)
 * ended a parallel run with that exception and no answer.  Each such value is
 * now [Lazy.from_val], evaluated when its module is initialised.
 *
 * Checks:
 * - source: no [.ml] file under [lib/] binds a module-level value (a [let] in
 *   column 0) to [lazy ...] or [Lazy.from_fun ...], on the same line or the
 *   next.  The list below is written by hand and so only covers the values
 *   someone thought of; this check covers the ones added later.  A value of a
 *   functor body is per functor application, and a solver instance runs in
 *   one domain, so only column 0 is a process-global value.  Run from the
 *   repository root; without a [lib/] directory it fails;
 * - evaluated: every listed module-level lazy is already a value before this
 *   program forces any ([Lazy.is_val]);
 * - concurrent: [domains] domains released together force every listed value,
 *   [rounds] times, and none raises;
 * - control: the same harness on a fresh, unevaluated [lazy] that takes a few
 *   milliseconds to compute, forced by all domains at once each round -- the
 *   shape of the defect.  The count of rounds in which some domain got
 *   [Lazy.Undefined] is printed; it shows the harness can see the defect, and
 *   is not asserted, since whether two domains overlap is up to the scheduler.
 * Prints one line per check and exits 1 on a failure.
 *
 * Build and run from the repository root with
 *   dune build test/stress_lazy.exe && ./_build/default/test/stress_lazy.exe *)

open Core

let failures = ref 0

let check name ok detail =
  printf "%-56s %s  %s\n%!" name (if ok then "ok" else "FAIL") detail;
  if not ok then incr failures

(* forcing gives a bool or an option; only that forcing does not raise
   matters, so each is wrapped into a thunk *)
let candidates : (string * (unit -> bool) * (unit -> unit)) list =
  let b name l = (name, (fun () -> Lazy.is_val l), fun () -> ignore (Lazy.force l : bool)) in
  [
    b "PvarEliminator.set_aside_skeleton"
      Preprocessing.PvarEliminator.set_aside_skeleton;
    b "Preprocessor.Census.enabled" Preprocessing.Preprocessor.Census.enabled;
    b "Preprocessor.finite_log_enabled"
      Preprocessing.Preprocessor.finite_log_enabled;
    b "RefutationCensus.enabled" PCSatCommon.RefutationCensus.enabled;
    b "RefutationCensus.detail" PCSatCommon.RefutationCensus.detail;
    b "GeneralityMonitor.enabled" PCSatCommon.GeneralityMonitor.enabled;
    b "TruthTable.RecQualCensus.on" PCSatCommon.TruthTable.RecQualCensus.on;
    b "TruthTable.RecQualCensus.verbose"
      PCSatCommon.TruthTable.RecQualCensus.verbose;
    b "SharedParams.profile_on" PCSatCommon.SharedParams.profile_on;
    b "ExClauseSet.group_trace" Ast.ExClauseSet.group_trace;
    b "Evaluator.count_fallbacks" Ast.Evaluator.count_fallbacks;
    b "Evaluator.check_bv_eval_skip" Ast.Evaluator.check_bv_eval_skip;
    b "ExClauseSet.unitprop_check" Ast.ExClauseSet.unitprop_check;
    b "QualPropagation.census" Qualifier.QualPropagation.census;
    b "ClauseOld.condense_diag" Ast.ClauseOld.condense_diag;
    b "ClauseOld.condense_premise_on" Ast.ClauseOld.condense_premise_on;
    ( "ClauseOld.joint_trace_left",
      (fun () -> Lazy.is_val Ast.ClauseOld.joint_trace_left),
      fun () -> ignore (Lazy.force Ast.ClauseOld.joint_trace_left : int ref) );
    b "SeqInstantiation.int_memo_stats"
      PCSatCommon.SeqInstantiation.int_memo_stats;
    b "SeqInstantiation.int_memo_check"
      PCSatCommon.SeqInstantiation.int_memo_check;
    b "SeqInstantiation.deep_shape_check"
      PCSatCommon.SeqInstantiation.deep_shape_check;
    b "SeqInstantiation.deep_shape_stats"
      PCSatCommon.SeqInstantiation.deep_shape_stats;
    b "Z3interface.totality_trace" Z3Smt.Z3interface.totality_trace;
    b "Z3interface.totality_memo_trace" Z3Smt.Z3interface.totality_memo_trace;
    ( "Z3interface.rlimit_log_file",
      (fun () -> Lazy.is_val Z3Smt.Z3interface.rlimit_log_file),
      fun () ->
        ignore (Lazy.force Z3Smt.Z3interface.rlimit_log_file : string option) );
  ]

let domains = 8
let rounds = 200

(* run [f] in [domains] domains released together; the number of them that
   raised [Lazy.Undefined] *)
let together f =
  let ready = Atomic.make 0 and go = Atomic.make false in
  let undefined = Atomic.make 0 in
  let body () =
    Atomic.incr ready;
    while not (Atomic.get go) do
      Stdlib.Domain.cpu_relax ()
    done;
    try f () with Lazy.Undefined -> Atomic.incr undefined
  in
  let ds = List.init domains ~f:(fun _ -> Stdlib.Domain.spawn body) in
  while Atomic.get ready < domains do
    Stdlib.Domain.cpu_relax ()
  done;
  Atomic.set go true;
  List.iter ds ~f:Stdlib.Domain.join;
  Atomic.get undefined

let busy () =
  let t0 = Time_float.now () in
  let x = ref 0 in
  while Float.(Time_float.Span.to_ms (Time_float.diff (Time_float.now ()) t0) < 3.)
  do
    incr x
  done;
  !x

(* the module-level [let]s under [dir] whose right-hand side starts with
   [lazy] or [Lazy.from_fun], on the binding's line or the next, as
   "file:line"; [None] when [dir] cannot be read *)
let module_level_lazies dir =
  let starts_lazy rhs =
    let rhs = String.lstrip rhs in
    String.is_prefix rhs ~prefix:"Lazy.from_fun"
    || (String.is_prefix rhs ~prefix:"lazy"
       && (String.length rhs = 4
          || not (Char.is_alphanum rhs.[4] || Char.equal rhs.[4] '_')))
  in
  let rhs_of line =
    (* "let name =" or "let name : ty =" in column 0 -- a value, not a
       function, so the name is followed by "=" or ":" -- gives the text
       after the first "=" *)
    match String.chop_prefix line ~prefix:"let " with
    | None -> None
    | Some rest -> (
        let is_name_char c = Char.is_alphanum c || Char.equal c '_' || Char.equal c '\'' in
        let after = String.lstrip (String.drop_prefix rest
            (Option.value ~default:(String.length rest)
               (String.lfindi rest ~f:(fun _ c -> not (is_name_char c))))) in
        match (if String.is_empty after then None else Some after.[0]) with
        | Some ('=' | ':') -> Option.map (String.lsplit2 line ~on:'=') ~f:snd
        | _ -> None)
  in
  let hits = ref [] in
  let rec walk path =
    match Sys_unix.is_directory path with
    | `Yes ->
        List.iter (Sys_unix.ls_dir path) ~f:(fun n -> walk (path ^/ n))
    | _ ->
        if String.is_suffix path ~suffix:".ml" then
          let lines = Array.of_list (In_channel.read_lines path) in
          Array.iteri lines ~f:(fun i line ->
              match rhs_of line with
              | None -> ()
              | Some rhs ->
                  let rhs =
                    if String.is_empty (String.strip rhs)
                       && i + 1 < Array.length lines
                    then lines.(i + 1)
                    else rhs
                  in
                  if starts_lazy rhs then
                    hits := sprintf "%s:%d" path (i + 1) :: !hits)
  in
  match Sys_unix.is_directory dir with
  | `Yes ->
      walk dir;
      Some (List.rev !hits)
  | _ -> None

let () =
  (match module_level_lazies "lib" with
  | None -> check "source: no module-level lazy under lib/" false "no lib/ here"
  | Some hits ->
      check "source: no module-level lazy under lib/" (List.is_empty hits)
        (String.concat ~sep:" " hits));
  List.iter candidates ~f:(fun (name, is_val, _) ->
      check ("evaluated: " ^ name) (is_val ()) "");
  let raised = ref 0 in
  for _ = 1 to rounds do
    raised :=
      !raised
      + together (fun () -> List.iter candidates ~f:(fun (_, _, force) -> force ()))
  done;
  check "concurrent: every listed value from all domains" (!raised = 0)
    (sprintf "%d raise(s) over %d rounds of %d domains" !raised rounds domains);
  let control_rounds = ref 0 in
  for _ = 1 to rounds do
    let l = lazy (busy ()) in
    if together (fun () -> ignore (Lazy.force l : int)) > 0 then
      incr control_rounds
  done;
  printf "control: a fresh lazy raised in %d of %d rounds\n" !control_rounds
    rounds;
  printf "%d failure(s)\n" !failures;
  if !failures > 0 then exit 1
