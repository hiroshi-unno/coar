(* With [reader.forced_true_release_given] (and [reader.laws.read_once], [reader.define_forced_true]), PCSat lets the
   problem of the first reading go before it reads the input again with the forced-true unknowns
   defined, instead of holding both.  What is held:
   - with the switch on, the first problem is unreachable while the forced-true reading runs (a
     weak pointer to it is empty after a full collection made from inside that reading); with it
     off, it is still reachable there, which shows the instrument can see it;
   - the run is the same with the switch on and off: the same verdict on a satisfiable and an
     unsatisfiable input, the forced unknown defined as [true] in the solution, and the same
     fresh-name counters at the end, from the same counters at the start (with the Houdini pre-pass
     run in the process: raced in a forked copy, which of the copy and the loop gives the run, and so
     how many fresh names it makes, is decided by timing);
   - when the forced-true reading raises after the release, the input is read again and solved as
     given, with the verdict of the run without the release;
   - and why the release, not a rewrite of the problem already read: substituting [true] for the
     forced unknown in the first problem does not give the problem the reading with it defined
     gives (an existential the unknown sat under keeps its functional witness), compared by a
     structural digest up to fresh names.
   Build and run from the repository root (configuration files are read by relative path). *)
open Core
open Ast

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  printf "%s %s\n%!" (if b then "ok  " else "FAIL") name;
  if not b then incr failures

let base_config () =
  let path = "config/solver/pcsat.json" in
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match PCSat.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith (path ^ ": not a [name, config] pair")

(* The configuration with the Houdini pre-pass run in the process rather than raced in a forked copy
   against the loop.  The race is the solver's own nondeterminism: whichever of the copy and the loop
   finishes first gives the run, and the two runs make different numbers of fresh names (on the
   satisfiable input, the copy's fixed point answers before the loop has built its template, whose
   parameters it would otherwise have named), so with the race on the end counters of two runs differ
   whenever the race goes differently in them, whatever the release does.  Run in the process, the
   pre-pass makes every run take the same path, and the counters compare what the release changes. *)
let unraced (cfg : PCSat.Config.t) =
  let coord =
    match cfg.coordinator with
    | Common.Util.ExtFile.Instance c -> c
    | Common.Util.ExtFile.Filename _ -> failwith "coordinator not loaded"
  in
  let phase_list =
    List.map coord.Coordination.Coordinator.Config.phase_list ~f:(function
      | Coordination.Coordinator.Config.V (Common.Util.ExtFile.Instance v) ->
          Coordination.Coordinator.Config.V
            (Common.Util.ExtFile.Instance
               { v with Validation.Validator.Config.houdini = (let h = v.Validation.Validator.Config.houdini in { h with schedule = HoudiniConfig.Switch.(schedule_of ~before_synthesis:(before_synthesis h) ~in_parallel:false ~declared_atoms:(declared_atoms h) ~after_ms:(after_ms h) ~parallel_unbounded:(parallel_unbounded h) ~parallel_budget_ms:(parallel_budget_ms h)) }) })
      | Coordination.Coordinator.Config.V _ -> failwith "validator not loaded"
      | p -> p)
  in
  (* a raced probe ([mode = Raced]: inner-Skolem and function-assumption in
     [pcsat.json], true-precondition, least-definition and opaque-definitions
     by default) races a forked copy against the process in the same way, so
     each is run in the process too *)
  let seq m = PCSat.Config.probe_mode_of ~on:(PCSat.Config.probe_runs m) ~raced:false in
  let p = cfg.PCSat.Config.probes in
  let probes =
    {
      p with
      PCSat.Config.inner_skolem =
        { p.PCSat.Config.inner_skolem with PCSat.Config.mode = seq p.PCSat.Config.inner_skolem.mode };
      PCSat.Config.fn_assumption =
        { p.PCSat.Config.fn_assumption with PCSat.Config.mode = seq p.PCSat.Config.fn_assumption.mode };
      PCSat.Config.true_precondition =
        { p.PCSat.Config.true_precondition with PCSat.Config.mode = seq p.PCSat.Config.true_precondition.mode };
      PCSat.Config.least_definition =
        { p.PCSat.Config.least_definition with PCSat.Config.mode = seq p.PCSat.Config.least_definition.mode };
      PCSat.Config.opaque_definitions =
        { p.PCSat.Config.opaque_definitions with PCSat.Config.mode = seq p.PCSat.Config.opaque_definitions.mode };
    }
  in
  { cfg with PCSat.Config.coordinator = Common.Util.ExtFile.Instance { coord with phase_list }; probes }

let counters =
  Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let set_counters vs = List.iter2_exn counters vs ~f:Atomic.set
let get_counters () = List.map counters ~f:Atomic.get

let with_file text f =
  let file = Filename_unix.temp_file "forced_true_release" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

(* [p] is forced [true] by the first assertion (a universal below a pure disjunct that can be
   falsified); the loop assumes it *)
let problem bad =
  sprintf
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (forall ((y Int)) (p y)))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3) (p x)) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (> x %d)) false)))
(check-sat)
|}
    bad

let read file =
  PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true file

let is_true_lambda t =
  let rec body = function
    | Logic.Bin (Logic.Lambda, _, _, b, _) -> body b
    | t -> t
  in
  Logic.BoolTerm.is_true (body t)

let known_stage = "known unknowns defined"

(* one run as [main.ml] makes it: the reader's switches and the kept assertions set before the
   first reading, then the solver.  [during] is called from inside the forced-true reading with
   whether the first problem is still reachable; [raise_once] makes that reading raise there. *)
let run ~release ?(raise_once = false) ~start text =
  let cfg =
    let c = unraced (base_config ()) in
    {
      c with
      PCSat.Config.reader =
        {
          c.reader with
          laws = { c.reader.laws with read_once = true };
          define_forced_true = true;
          forced_true_release_given = release;
        };
      check_solution = false;
    }
  in
  let (module S : PCSat.Solver.SolverType) = PCSat.Solver.make cfg in
  with_file text @@ fun file ->
  PCSat.Solver.set_law_reader_switches cfg;
  PCSP.Parser.keep_plain_assertions := true;
  set_counters start;
  let weak = Stdlib.Weak.create 1 in
  let seen = ref None and raised = ref false in
  let saved_trace = !PCSP.Parser.stage_trace in
  PCSP.Parser.stage_trace :=
    (fun msg ->
      if String.is_substring msg ~substring:known_stage then (
        Gc.full_major ();
        seen := Some (Stdlib.Weak.check weak 0);
        if raise_once && not !raised then (
          raised := true;
          failwith "injected: the forced-true reading raises")));
  let answer =
    Exn.protect
      ~finally:(fun () ->
        PCSP.Parser.stage_trace := saved_trace;
        PCSP.Parser.keep_plain_assertions := false)
      ~f:(fun () ->
        (* the problem is handed over and not held here *)
        let solve () =
          let pcsp = read file in
          Stdlib.Weak.set weak 0 (Some pcsp);
          S.solve ~filename:(Some file) pcsp
        in
        solve ())
  in
  let verdict =
    match answer with
    | Ok (PCSP.Problem.Sat sol, _) ->
        `Sat
          (Map.Poly.existsi sol ~f:(fun ~key ~data ->
               String.equal (Ident.name_of_tvar key) "p" && is_true_lambda data))
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok _ -> `Other
    | Error e -> `Error (Error.to_string_hum e)
  in
  (verdict, !seen, get_counters ())

let str_of = function
  | `Sat b -> sprintf "sat (p true: %b)" b
  | `Unsat -> "unsat"
  | `Other -> "other"
  | `Error e -> "error " ^ e

(* the digest of [dag_digest_renamed] in the law-reading test: a node's digest computed once per
   physical node from its tag, size and fields, fresh names by first occurrence; the caller has
   made [v] old ([Gc.full_major]) so addresses stay put *)
let address (o : Stdlib.Obj.t) : int = (Stdlib.Obj.magic o : int) lsr 1

let is_fresh_name str =
  String.length str > 1
  && Char.equal str.[0] '#'
  &&
  let rest = String.drop_prefix str 1 in
  let letters = String.take_while rest ~f:Char.is_alpha in
  let digits = String.drop_prefix rest (String.length letters) in
  (not (String.is_empty letters))
  && (not (String.is_empty digits))
  && String.for_all digits ~f:Char.is_digit

let dag_digest_renamed (v : 'a) =
  let memo = Stdlib.Hashtbl.create 1000 in
  let names = Stdlib.Hashtbl.create 100 in
  let mix h x = ((h * 1_000_003) lxor x) land Int.max_value in
  let rec go (o : Stdlib.Obj.t) =
    if Stdlib.Obj.is_int o then mix 17 (Stdlib.Obj.obj o : int)
    else
      let key = address o in
      match Stdlib.Hashtbl.find_opt memo key with
      | Some h -> h
      | None ->
          let tag = Stdlib.Obj.tag o in
          let h =
            if tag = Stdlib.Obj.string_tag then
              let str = (Stdlib.Obj.obj o : string) in
              if is_fresh_name str then (
                let n =
                  match Stdlib.Hashtbl.find_opt names str with
                  | Some n -> n
                  | None ->
                      let n = Stdlib.Hashtbl.length names in
                      Stdlib.Hashtbl.add names str n;
                      n
                in
                mix 23 n)
              else Stdlib.Hashtbl.hash str
            else if tag = Stdlib.Obj.double_tag then
              Stdlib.Hashtbl.hash (Stdlib.Obj.obj o : float)
            else if tag = Stdlib.Obj.custom_tag then
              Stdlib.Hashtbl.hash (Stdlib.Marshal.to_string o [])
            else if tag = Stdlib.Obj.closure_tag || tag = Stdlib.Obj.infix_tag then 7
            else if tag = Stdlib.Obj.forward_tag then go (Stdlib.Obj.field o 0)
            else if tag >= Stdlib.Obj.no_scan_tag then
              failwith (sprintf "dag_digest_renamed: a block of tag %d" tag)
            else
              let h = ref (mix tag (Stdlib.Obj.size o)) in
              for i = 0 to Stdlib.Obj.size o - 1 do
                h := mix !h (go (Stdlib.Obj.field o i))
              done;
              !h
          in
          Stdlib.Hashtbl.replace memo key h;
          h
  in
  go (Stdlib.Obj.repr v)

let digest_up_to_fresh p =
  let ds l =
    Gc.full_major ();
    List.sort ~compare:Int.compare (List.map l ~f:dag_digest_renamed)
  in
  ( ds (Set.to_list (PCSP.Problem.formulas_of p)),
    ds (Map.Poly.to_alist (PCSP.Problem.params_of p).senv) )

(* [p] forced [true]; an existential applies [p] alone, so the first reading gives it a functional
   witness, which the reading with [p] defined has no reason to make *)
let witness_text =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (forall ((y Int)) (p y)))))
(assert (forall ((x Int)) (=> (= x 0) (and (q x) (exists ((y Int)) (p (+ x y)))))))
(assert (forall ((x Int)) (=> (q x) (>= x 0))))
(check-sat)
|}

let () =
  let start = get_counters () in
  List.iter [ 3; 2 ] ~f:(fun bad ->
      let text = problem bad in
      let expected = if bad = 3 then `Sat true else `Unsat in
      let v_off, seen_off, end_off = run ~release:false ~start text in
      let v_on, seen_on, end_on = run ~release:true ~start text in
      let v_raise, seen_raise, _ = run ~release:true ~raise_once:true ~start text in
      let name s = sprintf "bound %d: %s" bad s in
      check (name ("off: " ^ str_of v_off)) Stdlib.(v_off = expected);
      check (name ("on: " ^ str_of v_on)) Stdlib.(v_on = expected);
      check (name "off: the first problem is reachable during the forced-true reading")
        Stdlib.(seen_off = Some true);
      check (name "on: the first problem is unreachable during the forced-true reading")
        Stdlib.(seen_on = Some false);
      let ints l = String.concat ~sep:"," (List.map l ~f:Int.to_string) in
      check (name ("on and off: the same fresh-name counters at the end: " ^ ints end_off ^ " / " ^ ints end_on))
        (List.equal Int.equal end_off end_on);
      check
        (name ("on, the reading raising: read again and solved as given: " ^ str_of v_raise))
        (Stdlib.(seen_raise = Some false)
        &&
        match (v_raise, expected) with
        | `Sat _, `Sat _ | `Unsat, `Unsat -> true
        | _ -> false));
  (* the rewrite route: substitution into the first problem against the reading *)
  with_file witness_text (fun file ->
      let first = read file in
      let p =
        List.find_exn (Map.Poly.keys (PCSP.Problem.senv_of first)) ~f:(fun x ->
            String.equal (Ident.name_of_tvar x) "p")
      in
      let rewritten =
        PCSP.Problem.subst (PCSatCommon.TruePrecondition.true_subst first [ p ]) first
      in
      let defined = ref [] in
      let reread =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true
          ~define_true_known:[ p ] ~defined_true:defined file
      in
      let n pcsp = Map.Poly.length (PCSP.Problem.senv_of pcsp) in
      printf "rewrite: %d unknowns in the first problem, %d after the rewrite, %d read\n" (n first)
        (n rewritten) (n reread);
      check "rewrite route: the substituted problem is not the reading's (digest up to fresh names)"
        (not Stdlib.(digest_up_to_fresh rewritten = digest_up_to_fresh reread));
      check "rewrite route: it keeps an unknown the reading does not have" (n rewritten > n reread));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
