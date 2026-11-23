(* Does the refutation checker certify a refutation obtained at one finite
 * cardinality of a universally quantified sort, and refuse every mutation of
 * the certificate that breaks what the refutation rests on?
 *
 * The problem, over a universally quantified sort T and an unknown X:
 *
 *   forall x : T.  X x
 *   forall x y : T.  X x /\ X y => x = y
 *
 * is satisfiable when T has one element (X := true) and unsatisfiable when it
 * has two (both elements are in X, and they are distinct).  A theory model may
 * give T any non-empty carrier, and the system has to have a solution in every
 * model, so the refutation at two elements refutes the system.
 *
 * The certificate is built here the way the finite instantiation builds it:
 * T is replaced by a two-constructor enumeration with the preprocessor's own
 * instance function, the instance is refuted by a constraint solve with
 * preprocessing off, and that solve's refutation is recorded with the problem
 * the instance was substituted from, the substitution and the environments.
 * Checked against the problem, it must pass with nothing unchecked.  Each
 * mutation must leave the refutation unchecked and never failed:
 *
 *   wrong size       the recorded size is not the enumeration's;
 *   not finite       the substitution sends T to Int;
 *   foreign env      the environment defines the enumeration with three
 *                    constructors, so the instance it describes is not the one
 *                    refuted;
 *   weaker source    the fact clause is dropped from the recorded source, so
 *                    the re-derived instance is satisfiable and the nested
 *                    refutation's clauses do not follow from it;
 *   other kind       the source declares X functional where the problem does
 *                    not.
 *
 * Run from the repository root (the solver configuration names nested files by
 * relative path):
 *   dune build test/finite_instance_cert.exe && ./_build/default/test/finite_instance_cert.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse text =
  let file = Filename_unix.temp_file "finite_instance" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

let header =
  "(set-logic DQHORN)\n\
   (declare-forall-sort T)\n\
   (declare-fun X (T) Bool)\n"

let fact = "(assert (forall ((x T)) (X x)))\n"
let func = "(assert (forall ((x T) (y T)) (=> (and (X x) (X y)) (= x y))))\n"
let problem = parse (header ^ fact ^ func ^ "(check-sat)\n")
let weaker = parse (header ^ func ^ "(check-sat)\n")

let solver () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  let pre =
    match cfg.PCSat.Config.preprocessor with
    | Common.Util.ExtFile.Instance p -> p
    | Common.Util.ExtFile.Filename _ -> failwith "preprocessor not loaded"
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.preprocessor =
        Common.Util.ExtFile.Instance
          { pre with Preprocessing.Preprocessor.Config.enable = false };
      check_solution = false;
    }

let enumeration n name =
  List.fold (List.init n ~f:Fn.id)
    ~init:(Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt)
    ~f:(fun dt i ->
      Datatype.add_cons dt @@ Datatype.mk_cons @@ sprintf "%s_%d" name i)

let svar_of pcsp =
  Set.choose_exn
  @@ Set.Poly.union_list
  @@ List.map (Map.Poly.data (PCSP.Problem.senv_of pcsp)) ~f:(fun so ->
      Term.svs_of_sort @@ Logic.ExtTerm.to_old_sort so)

(* the certificate, as the finite instantiation records it *)
let certificate () =
  let sv = svar_of problem in
  let name = PCSatCommon.CellQual.finite_sort_instance_name 2 (Ident.name_of_svar sv) in
  let dt = enumeration 2 name in
  update_dtenv @@ DTEnv.update_dt (get_dtenv ()) dt;
  let smap = Map.Poly.singleton sv (T_dt.SDT dt) in
  let dtenv = get_dtenv () and fenv = get_fenv () in
  let dtenv_substituted, fenv_substituted =
    Preprocessing.Preprocessor.finite_instance_envs smap dtenv fenv
  in
  set_dtenv dtenv_substituted;
  set_fenv fenv_substituted;
  Z3Smt.Z3interface.clear_instance_pool ();
  let instance =
    PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize
    @@ Preprocessing.Preprocessor.finite_instance_problem smap
         ~dtenv_substituted ~fenv_substituted problem
  in
  let (module S : PCSat.Solver.SolverType) = solver () in
  let answer = S.solve instance in
  set_dtenv dtenv;
  set_fenv fenv;
  Z3Smt.Z3interface.clear_instance_pool ();
  match answer with
  | Ok (PCSP.Problem.Unsat _, { PCSatCommon.State.unsat_witness = Some nested; _ })
    ->
      ( dt,
        {
          PCSatCommon.UnsatWitness.leaf =
            (Map.Poly.empty, Logic.BoolTerm.mk_bool false);
          size = 2;
          smap;
          source = problem;
          dtenv;
          fenv;
          nested;
        } )
  | Ok (sol, _) ->
      failwith
        ("the two-element instance was not refuted with a witness: "
        ^ PCSP.Problem.str_of_solution sol)
  | Error e -> failwith (Error.to_string_hum e)

let false_problem =
  PCSP.Problem.of_old_formulas ~params:(PCSP.Problem.params_of problem)
    (Set.Poly.singleton (Map.Poly.empty, Formula.mk_false ()))

let witness fi =
  PCSatCommon.UnsatWitness.make ~problem:(Some false_problem)
    (PCSP.Problem.senv_of problem)
    (PCSatCommon.UnsatWitness.FiniteInstance fi)

let unsat_report fi =
  PCSat.WitnessChecker.check_unsat_witness ~id:None problem (witness fi)

let certified (r : PCSat.WitnessChecker.report) =
  r.passed > 0 && List.is_empty r.failed && List.is_empty r.unchecked

let refused (r : PCSat.WitnessChecker.report) =
  List.is_empty r.failed
  && List.exists r.unchecked ~f:(fun (why, _) ->
         String.is_substring why ~substring:"finite instance of size")

exception Scope_probe of string

let check_finite_scope () =
  let module P = Preprocessing.Preprocessor in
  let original_dtenv = get_dtenv () and original_fenv = get_fenv () in
  let baseline_dtenv =
    DTEnv.update_dt original_dtenv (enumeration 1 "scope_baseline")
  in
  let baseline_fenv =
    Map.Poly.set original_fenv ~key:(Ident.Tvar "scope_baseline_function")
      ~data:([], T_int.SInt, T_int.zero (), false, Formula.mk_true ())
  in
  let name = "#fin1_scope_probe" in
  let names = [name] in
  let reset () = set_dtenv baseline_dtenv; set_fenv baseline_fenv in
  let snapshots_exact () =
    Map.Poly.equal (fun a b -> Stdlib.compare a b = 0)
      (get_dtenv ()) baseline_dtenv
    && phys_equal (get_fenv ()) baseline_fenv
  in
  let bracket_free () =
    let free = try_enter_env_bracket () in
    if free then leave_env_bracket ();
    free
  in
  let install dtenv =
    set_dtenv (DTEnv.update_dt dtenv (enumeration 1 name));
    set_fenv Map.Poly.empty
  in
  let raises label callback =
    try
      ignore (P.with_finite_instance_scope ~names callback);
      false
    with Scope_probe actual -> String.equal label actual
  in
  Fun.protect
    ~finally:(fun () -> set_dtenv original_dtenv; set_fenv original_fenv)
    (fun () ->
      reset ();
      let entered = ref false in
      let held = try_enter_env_bracket () in
      let declined =
        Fun.protect ~finally:leave_env_bracket (fun () ->
          let result = P.with_finite_instance_scope ~names
            (fun _ _ -> entered := true; `Restore ()) in
          held && Option.is_none result && not !entered && snapshots_exact ()
          && not (try_enter_env_bracket ()))
      in
      check "finite scope: busy owner declines without entering or changing snapshots"
        (declined && bracket_free ());
      let collision_entered = ref false in
      let collision = P.with_finite_instance_scope ~names:["scope_baseline"]
        (fun _ _ -> collision_entered := true; `Restore ()) in
      check "finite scope: collision refuses inside ownership and releases it"
        (Option.is_none collision && not !collision_entered
         && snapshots_exact () && bracket_free ());
      check "finite scope: construction exception restores snapshots and releases ownership"
        (raises "construction" (fun _ _ -> raise (Scope_probe "construction"))
         && snapshots_exact () && bracket_free ());
      check "finite scope: installed exception restores both snapshots and releases ownership"
        (raises "installed" (fun dtenv _ ->
           install dtenv; raise (Scope_probe "installed"))
         && snapshots_exact () && bracket_free ());
      let failed_install =
        try
          ignore (P.with_finite_instance_scope ~names (fun dtenv _ ->
            set_fenv Map.Poly.empty;
            let conflict = Map.Poly.set dtenv ~key:"scope_baseline"
              ~data:(enumeration 2 "scope_baseline") in
            set_dtenv conflict;
            `Restore ()));
          false
        with Failure _ -> true
      in
      check "finite scope: datatype install failure restores function environment and ownership"
        (failed_install && snapshots_exact () && bracket_free ());
      for repetition = 1 to 2 do
        let result = P.with_finite_instance_scope ~names (fun dtenv _ ->
          install dtenv; `Restore repetition) in
        check (sprintf "finite scope: repeated success %d restores pre-extension snapshots" repetition)
          (Option.equal Int.equal result (Some repetition) && snapshots_exact ()
           && P.finite_instance_names_fresh ~names (get_dtenv ())
           && bracket_free ())
      done;
      let async_restored =
        try
          ignore (P.with_finite_instance_scope ~names (fun dtenv _ ->
            install dtenv; raise Common.Timer.Timeout));
          false
        with Common.Timer.Timeout -> true
      in
      check "finite scope: explicit async exception propagates after restoration"
        (async_restored && snapshots_exact () && bracket_free ());
      let across = P.with_finite_instance_scope ~names (fun dtenv _ ->
        install dtenv;
        let worker = Stdlib.Domain.spawn (fun () ->
          let entered = ref false in
          let result = P.with_finite_instance_scope ~names
            (fun _ _ -> entered := true; `Restore ()) in
          Option.is_none result && not !entered) in
        `Restore (Stdlib.Domain.join worker)) in
      check "finite scope: another domain declines while installed owner retains scope"
        (Option.equal Bool.equal across (Some true)
         && snapshots_exact () && bracket_free ());
      let committed = P.with_finite_instance_scope ~names (fun dtenv _ ->
        install dtenv; `Commit 7) in
      check "finite scope: successful explicit emission commits environment and releases ownership"
        (Option.equal Int.equal committed (Some 7)
         && Option.is_some (DTEnv.look_up_dt (get_dtenv ()) name)
         && Map.Poly.is_empty (get_fenv ()) && bracket_free ());
      reset ())

let check_checker_scope (fi : PCSatCommon.UnsatWitness.finite_instance) =
  let saved_dt = get_dtenv () and saved_fn = get_fenv () in
  let exact () =
    Map.Poly.equal (fun a b -> Stdlib.compare a b = 0) (get_dtenv ()) saved_dt
    && phys_equal (get_fenv ()) saved_fn
  in
  let free () =
    let acquired = try_enter_env_bracket () in
    if acquired then leave_env_bracket ();
    acquired
  in
  let busy r =
    List.is_empty r.PCSat.WitnessChecker.failed
    && List.exists r.unchecked ~f:(fun (why, _) ->
         String.is_substring why ~substring:"global environments are held elsewhere")
  in
  let held = try_enter_env_bracket () in
  check "finite checker: test acquires cooperative ownership" held;
  if held then
    Fun.protect
      ~finally:(fun () -> set_dtenv saved_dt; set_fenv saved_fn; leave_env_bracket ())
      (fun () ->
        (* Deliberately disagree with the certificate while another owner is
           installed. A busy checker must decline before reading that owner's
           environments, rather than reporting an agreement test on them. *)
        set_fenv Map.Poly.empty;
        let installed_fn = get_fenv () in
        let report = unsat_report { fi with fenv =
          Map.Poly.set fi.fenv ~key:(Ident.Tvar "checker_scope_foreign")
            ~data:([], T_int.SInt, T_int.zero (), false, Formula.mk_true ()) } in
        check "finite checker: busy ownership precedes environment agreement"
          (busy report && phys_equal (get_fenv ()) installed_fn);
        let worker = Stdlib.Domain.spawn (fun () -> busy (unsat_report fi)) in
        check "finite checker: another domain declines without releasing owner"
          (Stdlib.Domain.join worker && not (try_enter_env_bracket ())));
  check "finite checker: busy checks preserve snapshots and release only their owner"
    (exact () && free ());
  for repetition = 1 to 2 do
    let report = unsat_report fi in
    check (sprintf "finite checker: repeated certificate %d restores and releases" repetition)
      (certified report && exact () && free ())
  done;
  let report = unsat_report { fi with size = 3 } in
  check "finite checker: malformed certificate releases ownership"
    (refused report && exact () && free ())

let check_problem_factory_alias () =
  let saved_dt = get_dtenv () and saved_fn = get_fenv () in
  Fun.protect ~finally:(fun () -> set_dtenv saved_dt; set_fenv saved_fn) (fun () ->
    let dt = Datatype.mk_unit_dt () in
    let declared = DTEnv.update_dt (DTEnv.mk_empty ()) dt in
    let both = DTEnv.force_merge declared
      (Map.Poly.singleton (Datatype.instance_key dt) dt) in
    let env : SMT.Problem.envs =
      { decl_reading = Synthesize; uni_sort = Set.Poly.empty;
        uni_senv = Map.Poly.empty; exi_senv = Map.Poly.empty;
        dep_map = Map.Poly.empty; kind_map = Map.Poly.empty;
        fenv = Map.Poly.empty; dtenv = both; lifted_universals = Map.Poly.empty;
        candidates = Map.Poly.empty } in
    check "problem factory accepts identical declaration and instance roles"
      (try ignore (PCSP.Problem.make [Formula.mk_true ()] env); true
       with exn when not (Common.Timer.is_async exn) -> false);
    let key, definition = Datatype.size_fun_of dt in
    check "problem factory preserves the exact size definition"
      (Option.exists (Map.Poly.find (get_fenv ()) key) ~f:(Poly.equal definition)))

let () =
  check_finite_scope ();
  check_problem_factory_alias ();
  let source_dtenv = get_dtenv () and source_fenv = get_fenv () in
  Fun.protect
    ~finally:(fun () -> set_dtenv source_dtenv; set_fenv source_fenv)
    (fun () ->
      ignore (parse
        "(set-logic DQHORN)\n(declare-forall-sort T)\n\
         (declare-datatypes ((|#fin2_T| 0)) (((original_ctor))))\n\
         (declare-fun X (T) Bool)\n\
         (assert (forall ((x T)) (X x)))\n(check-sat)\n");
      let current = get_dtenv () in
      check "quoted finite-prefix source datatype retains its definition"
        (Option.exists (DTEnv.look_up_dt current "#fin2_T") ~f:(fun original ->
           List.exists (Datatype.conses_of original) ~f:(fun c ->
             String.equal (Datatype.name_of_cons c) "original_ctor")));
      check "quoted source collision declines proposed finite family"
        (not (Preprocessing.Preprocessor.finite_instance_names_fresh
           ~names:["#fin2_T"] current)));
  let dt, fi = certificate () in
  check_checker_scope fi;
  let occupied_name = "#fin2_occupied" in
  let occupied = enumeration 1 occupied_name in
  let occupied_env = DTEnv.update_dt (DTEnv.mk_empty ()) occupied in
  check "finite generated names: fresh family admitted"
    (Preprocessing.Preprocessor.finite_instance_names_fresh
       ~names:["#fin1_fresh"; "#fin2_fresh"] occupied_env);
  check "finite generated names: whole family collision refused"
    (not (Preprocessing.Preprocessor.finite_instance_names_fresh
       ~names:["#fin1_fresh"; occupied_name] occupied_env));
  check "finite generated names: instance entry collision refused"
    (not (Preprocessing.Preprocessor.finite_instance_names_fresh
       ~names:[occupied_name]
       (Map.Poly.singleton (Datatype.instance_key occupied) occupied)));
  check "finite generated names: alias nominal collision refused"
    (not (Preprocessing.Preprocessor.finite_instance_names_fresh
       ~names:[occupied_name]
       (DTEnv.update_dt (DTEnv.mk_empty ())
          (Datatype.mk_alias occupied_name T_int.SInt))));
  let grouped =
    Datatype.make "group_root"
      [Datatype.mk_dt "group_root" []; Datatype.mk_dt occupied_name []]
      Datatype.FDt
  in
  check "finite generated names: stored group member collision refused"
    (not (Preprocessing.Preprocessor.finite_instance_names_fresh
       ~names:[occupied_name] (DTEnv.update_dt (DTEnv.mk_empty ()) grouped)));

  let r = unsat_report fi in
  check "genuine certificate: the refutation is certified" (certified r);
  check "genuine certificate: the source follows from the problem"
    (certified
       (PCSat.WitnessChecker.check_preprocessing ~id:None problem (witness fi)));
  check "wrong size: refused" (refused (unsat_report { fi with size = 3 }));
  check "not finite: refused"
    (refused
       (unsat_report
          { fi with smap = Map.Poly.map fi.smap ~f:(fun _ -> T_int.SInt) }));
  check "foreign env: refused"
    (refused
       (unsat_report
          {
            fi with
            dtenv =
              Map.Poly.set fi.dtenv ~key:(Datatype.name_of dt)
                ~data:(enumeration 3 (Datatype.name_of dt));
          }));
  check "equivalent legacy and tagged entries: certified"
    (certified
       (unsat_report
          { fi with dtenv = Map.Poly.set fi.dtenv
              ~key:(Datatype.name_of dt) ~data:dt }));
  check "foreign tagged declaration: refused"
    (refused
       (unsat_report
          { fi with dtenv = DTEnv.update_dt fi.dtenv
              (enumeration 3 (Datatype.name_of dt)) }));
  check "independently rebuilt actual enumeration remains certified"
    (certified (unsat_report { fi with smap =
        Map.Poly.map fi.smap ~f:(fun _ ->
          T_dt.SDT (enumeration fi.size (Datatype.name_of dt))) }));
  let foreign_instance =
    Datatype.make (Datatype.name_of dt)
      [Datatype.mk_dt (Datatype.name_of dt) [T_int.SInt]] Datatype.FDt
    |> fun d -> Datatype.add_cons d (Datatype.mk_cons "foreign_instance_ctor")
  in
  check "enumeration name does not exempt another parameter instance"
    (refused (unsat_report { fi with dtenv =
        Map.Poly.set fi.dtenv ~key:(Datatype.instance_key foreign_instance)
          ~data:foreign_instance }));
  let unrelated_name = "#fin9_unrelated_source" in
  let unrelated_env = DTEnv.update_dt fi.dtenv (enumeration 1 unrelated_name) in
  let original_env = get_dtenv () in
  set_dtenv unrelated_env;
  let unrelated_result =
    Fun.protect
      ~finally:(fun () -> set_dtenv original_env)
      (fun () -> unsat_report { fi with dtenv =
          DTEnv.update_dt unrelated_env (enumeration 3 unrelated_name) })
  in
  check "unrelated finite-prefix source definition disagreement: refused"
    (refused unrelated_result);
  check "weaker source: refused" (refused (unsat_report { fi with source = weaker }));
  check "other kind: refused"
    (refused
       (unsat_report
          {
            fi with
            source =
              PCSP.Problem.update_params problem
                {
                  (PCSP.Problem.params_of problem) with
                  PCSP.Params.kind_map =
                    Map.Poly.map
                      (PCSP.Problem.params_of problem).PCSP.Params.kind_map
                      ~f:(fun _ -> Kind.FN);
                };
          }));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
