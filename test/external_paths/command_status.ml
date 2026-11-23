open Core

let () =
  let args = Sys.get_argv () in
  Out_channel.write_all args.(2)
    ~data:(Int.to_string (Pid.to_int (Core_unix.getpid ())));
  let arguments =
    Array.to_list (Array.sub args ~pos:4 ~len:(Array.length args - 4))
  in
  match args.(1) with
  | "budget-route" ->
      let module Coord = Coordination.Coordinator in
      let stage = args.(4) in
      let clock_kind = if Array.length args > 8 then args.(8) else "fixed" in
      let per_query, whole = (Int.of_string args.(5), Int.of_string args.(6)) in
      let config =
        match Coord.Config.of_yojson (Yojson.Safe.from_file args.(7)) with
        | Error msg -> failwith msg
        | Ok cfg -> Or_error.ok_exn (Coord.Config.instantiate_ext_files cfg)
      in
      let config =
        {
          config with
          verbose = false;
          zero_unknown =
            {
              config.zero_unknown with
              budgets =
                {
                  config.zero_unknown.budgets with
                  quick_sweep =
                    Some
                      {
                        per_question_ms = per_query;
                        whole_ms = whole;
                        finish_clause =
                          Coordination.ZeroUnknownConfig.Switch
                          .quick_sweep_finish_clause config.zero_unknown;
                        plain_retry =
                          Coordination.ZeroUnknownConfig.Switch
                          .quick_sweep_plain_retry config.zero_unknown;
                        onepoint_retry =
                          Coordination.ZeroUnknownConfig.Switch
                          .quick_sweep_onepoint_retry config.zero_unknown;
                        seed_retry = [];
                        seed_retry_ms = 2000;
                        sibling_premises_retry =
                          Coordination.ZeroUnknownConfig.Switch
                          .quick_sweep_sibling_premises_retry config.zero_unknown;
                        undecided_retry_ms =
                          Option.value ~default:0
                            (Coordination.ZeroUnknownConfig.Switch
                             .quick_sweep_undecided_retry config.zero_unknown);
                        witness_instances_ms = 0;
                      };
                };
            };
          unknown_free_clauses =
            {
              sweep = String.equal stage "unknown-free";
              prove_first = Coordination.Coordinator.Config.No_prove_first;
            };
        }
      in
      let config =
        if String.is_prefix stage ~prefix:"early-" then
          {
            config with
            zero_unknown =
              {
                config.zero_unknown with
                budgets = { config.zero_unknown.budgets with quick_sweep = None };
                early_stage = (let s = Coordination.ZeroUnknownConfig.Switch.early_pin_settings config.zero_unknown in { config.zero_unknown.early_stage with exact_forms_first = false; pins_after_exact_forms = false; pins = Early_pins { s with budget = { per_question_ms = per_query; whole_ms = whole }; relation = { s.relation with budget = None } } });
                pins =
                  {
                    config.zero_unknown.pins with
                    seq_lengths = (if String.equal stage "early-sequence" then Length_pin (Coordination.ZeroUnknownConfig.Switch.length_pin config.zero_unknown) else No_length_pin);
                    scalars = (if String.equal stage "early-scalar" then Point_pin (Coordination.ZeroUnknownConfig.Switch.point_pin config.zero_unknown) else No_point_pin);
                    relations = false;
                  };
              };
          }
        else config
      in
      let relation =
        List.mem
          [ "early-relation-lazy"; "early-relation-cpu" ]
          stage ~equal:String.equal
      in
      let config =
        if relation then
          {
            config with
            zero_unknown =
              {
                config.zero_unknown with
                early_stage =
                  {
                    config.zero_unknown.early_stage with
                    pins = (match config.zero_unknown.early_stage.pins with No_early_pins -> No_early_pins | Early_pins s -> Early_pins { s with budget = { per_question_ms = 1000; whole_ms = 0 }; relation = { s.relation with first = true; budget = Some { per_question_ms = per_query; whole_ms = whole; cpu_clock = String.equal stage "early-relation-cpu"; max_scale = Coordination.ZeroUnknownConfig.Switch.early_relation_pin_max_scale config.zero_unknown } } });
                  };
                pins =
                  {
                    config.zero_unknown.pins with
                    relations = true;
                  };
              };
          }
        else config
      in
      let module S =
        Coord.Make
          (struct
            let config = config
          end)
          (struct
            let context = PCSatCommon.Context.create ()
          end)
          (struct
            let policy = PCSatCommon.TruthTable.default_policy ()
          end)
      in
      let file = args.(2) ^ ".smt2" in
      let clock = !Common.Clock.time_of_day_source in
      let monotonic = Common.Clock.is_monotonic () in
      let result =
        Exn.protect
          ~finally:(fun () ->
            Sys_unix.remove file;
            Common.Clock.set_time_of_day_source clock;
            Common.Clock.set_monotonic monotonic)
          ~f:(fun () ->
            Common.Clock.set_monotonic (String.equal clock_kind "monotonic");
            Common.Clock.set_time_of_day_source
              (if String.equal clock_kind "fixed" then Some (fun () -> 1000.)
               else None);
            Out_channel.write_all file
              ~data:
                ("(set-logic HORN)\n"
                ^ (if String.equal stage "unknown-free" then
                     "(declare-fun route_P (Int) Bool)\n(assert (route_P 0))\n"
                   else "")
                ^ (if relation then
                     "(assert (forall ((route_r (Array Int Bool))) (select \
                      route_r 0)))\n"
                   else if String.equal stage "early-sequence" then
                     "(assert (forall ((route_s (Seq Int))) (> (seq.len \
                      route_s) 0)))\n"
                   else
                     "(assert (forall ((route_y Int)) (>= (* route_y route_y) \
                      1)))\n")
                ^ "(check-sat)\n");
            let problem =
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
              |> PCSP.Problem.to_nnf |> PCSP.Problem.to_cnf
            in
            match S.solve problem with
            | Ok (PCSP.Problem.Unsat _, _) -> "unsat"
            | Ok (PCSP.Problem.Sat _, _) -> "sat"
            | Ok (PCSP.Problem.Unknown, _) -> "unknown"
            | Ok _ -> "other"
            | Error _ -> "error")
      in
      print_endline
        (Yojson.Safe.to_string
           (`Assoc
              [
                ("stage", `String stage);
                ("input", `List [ `Int per_query; `Int whole ]);
                ("result", `String result);
                ( "restored",
                  `Bool
                    (phys_equal !Common.Clock.time_of_day_source clock
                    && Bool.equal (Common.Clock.is_monotonic ()) monotonic
                    && not (Sys_unix.file_exists_exn file)) );
              ]))
  | "budget-config" ->
      let module C = Coordination.Coordinator.Config in
      let module L = PCSatCommon.NoUnknownLadder in
      let base =
        match C.of_yojson (Yojson.Safe.from_file args.(4)) with
        | Ok cfg -> cfg
        | Error msg -> failwith msg
      in
      let option_json = function None -> `Null | Some ms -> `Int ms in
      List.iter
        [
          (0, 10000);
          (-1, 10000);
          (1, 10000);
          (1000, 10000);
          (1000, 0);
          (1000, -1);
        ]
        ~f:(fun ((per_query, whole) as input) ->
          let json =
            C.to_yojson
              {
                base with
                zero_unknown =
                  {
                    base.zero_unknown with
                    budgets =
                      {
                        base.zero_unknown.budgets with
                        quick_sweep =
                          Some
                            {
                              per_question_ms = fst input;
                              whole_ms = snd input;
                              finish_clause = true;
                              plain_retry = false;
                              onepoint_retry = false;
                              seed_retry = [];
                              seed_retry_ms = 2000;
                              sibling_premises_retry = false;
                              undecided_retry_ms = 0;
                              witness_instances_ms = 0;
                            };
                      };
                    early_stage =
                      {
                        base.zero_unknown.early_stage with
                        pins = (let s = Coordination.ZeroUnknownConfig.Switch.early_pin_settings base.zero_unknown in Early_pins { s with budget = { per_question_ms = fst input; whole_ms = snd input }; relation = { s.relation with budget = Some { per_question_ms = fst input; whole_ms = snd input; cpu_clock = Coordination.ZeroUnknownConfig.Switch.early_relation_pin_cpu_clock base.zero_unknown; max_scale = Coordination.ZeroUnknownConfig.Switch.early_relation_pin_max_scale base.zero_unknown } } });
                      };
                  };
              }
          in
          let fields =
            match C.of_yojson json with
            | Error message ->
                [ ("accepted", `Bool false); ("error", `String message) ]
            | Ok cfg ->
                assert (Poly.equal (Coordination.ZeroUnknownConfig.Switch.early_pins_budget cfg.zero_unknown) input);
                assert (
                  Poly.equal (Coordination.ZeroUnknownConfig.Switch.early_relation_pin_budget cfg.zero_unknown)
                    (Some input));
                assert (Poly.equal (Coordination.ZeroUnknownConfig.Switch.quick_sweep cfg.zero_unknown) (Some input));
                let lazy_within, lazy_expired =
                  L.lazy_budget ~now:(fun () -> 1000.) input
                in
                let cpu_within, cpu_expired =
                  L.cpu_budget
                    ~now:(fun () -> 1000.)
                    ~cpu:(fun () -> 5.)
                    ~max_scale:6. input
                in
                [
                  ("accepted", `Bool true);
                  ("retained_fields", `Int 3);
                  ("lazy", option_json (lazy_within ()));
                  ("lazy_expired", `Bool (lazy_expired ()));
                  ("cpu", option_json (cpu_within ()));
                  ("cpu_expired", `Bool (cpu_expired ()));
                ]
          in
          print_endline
            (Yojson.Safe.to_string
               (`Assoc
                  (("input", `List [ `Int per_query; `Int whole ]) :: fields))))
  | "raw" ->
      let pcs = Common.Util.Command.async_command args.(3) arguments in
      Out_channel.write_all
        (args.(2) ^ ".shell")
        ~data:
          (Int.to_string
             (Caml_unix.process_full_pid (pcs.stdout, pcs.stdin, pcs.stderr)));
      let lines = Common.Util.map_channel_lines Fn.id pcs.stdout in
      Out_channel.close_no_err pcs.stdin;
      let status = Core_unix.close_process_full pcs in
      printf "status:%s\n"
        (Sexp.to_string (Core_unix.Exit_or_signal.sexp_of_t status));
      List.iter lines ~f:print_endline
  | "witness" -> (
      match PCSat.WitnessChecker.unsat_by_cvc5 "(assert false)\n" with
      | accepted -> printf "accepted:%b\n" accepted
      | exception Sys_unix.Break -> print_endline "break")
  | "proof-log-clock" ->
      let kind = args.(4) in
      let clock = !Common.Clock.time_of_day_source in
      let monotonic = Common.Clock.is_monotonic () in
      let reads = ref 0 in
      let accepted =
        Exn.protect
          ~finally:(fun () ->
            Common.Clock.set_time_of_day_source clock;
            Common.Clock.set_monotonic monotonic)
          ~f:(fun () ->
            Common.Clock.set_monotonic (String.equal kind "monotonic");
            Common.Clock.set_time_of_day_source
              (Some
                 (fun () ->
                   if String.equal kind "monotonic" then
                     failwith "monotonic mode read the time-of-day source";
                   incr reads;
                   if String.equal kind "stepped" && !reads > 1 then 1000.25
                   else 1000.));
            PCSatCommon.Cvc5Proof.unsat_within ~ms:100
              "(assert false)\n(check-sat)\n")
      in
      printf "accepted:%b restored:%b\n" accepted
        (phys_equal !Common.Clock.time_of_day_source clock
        && Bool.equal (Common.Clock.is_monotonic ()) monotonic)
  | "proof" | "proof-log" -> (
      let ms = if String.equal args.(1) "proof-log" then 100 else 1000 in
      match
        PCSatCommon.Cvc5Proof.unsat_within ~ms "(assert false)\n(check-sat)\n"
      with
      | accepted -> printf "accepted:%b\n" accepted
      | exception Sys_unix.Break -> print_endline "break")
  | "proof-deadline" ->
      PCSatCommon.SolveDeadline.within
        ~strict_budget:(Bool.of_string args.(4))
        ~seconds:(Float.of_string args.(5))
        (fun () ->
          printf "expired:%b strict-expired:%b\n"
            (PCSatCommon.SolveDeadline.expired ())
            (PCSatCommon.SolveDeadline.expired_strict ());
          let accepted =
            PCSatCommon.Cvc5Proof.unsat_within ~ms:100
              "(assert false)\n(check-sat)\n"
          in
          printf "accepted:%b\n" accepted);
      printf "restored:%b\n" (not (PCSatCommon.SolveDeadline.active ()))
  | "proof-callback" ->
      let module Coord = Coordination.Coordinator in
      let module Inst = PCSatCommon.SeqInstantiation in
      let module F = Ast.LogicOld.Formula in
      let guard = Bool.of_string args.(4) in
      let retry = Bool.of_string args.(7) in
      let decided = Bool.of_string args.(8) in
      let cfg =
        match Coord.Config.of_yojson (Yojson.Safe.from_file args.(9)) with
        | Ok cfg ->
            {
              cfg with
              zero_unknown =
                {
                  cfg.zero_unknown with
                  budgets = { cfg.zero_unknown.budgets with reads_strict_deadline = guard };
                  external_ =
                    {
                      cfg.zero_unknown.external_ with
                      cvc5_retry = (if retry then Some { ms = 100; rlimit = Some 17; on_undecided_form = Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_on_undecided_form cfg.zero_unknown } else None);
                      proof_shortcuts = false;
                    };
                  lemmas = No_lemmas;
                  case_split_index = No_index_cases;
                };
            }
        | Error msg -> failwith msg
      in
      Coord.LadderSwitches.set cfg;
      let x =
        Ast.LogicOld.Term.mk_var (Ast.Ident.Tvar "callback_x")
          Ast.LogicOld.T_int.SInt
      in
      let small =
        F.gt (Ast.LogicOld.T_int.mk_add x (Ast.LogicOld.T_int.one ())) x
      in
      let large = F.mk_and small (F.geq x x) in
      assert (F.ast_size large > F.ast_size small);
      let expected =
        Z3Smt.Z3interface.elimination_query_text ~id:None
          (Z3Smt.Z3interface.fenv_reached_by (Ast.LogicOld.get_fenv ()) large)
          [ F.negate large ]
        |> PCSatCommon.Cvc5Proof.cvc5_text |> Option.value_exn
      in
      Out_channel.write_all (args.(2) ^ ".expected") ~data:expected;
      PCSatCommon.SolveDeadline.within
        ~strict_budget:(Bool.of_string args.(5))
        ~seconds:(Float.of_string args.(6))
        (fun () ->
          printf "expired:%b strict-expired:%b\n"
            (PCSatCommon.SolveDeadline.expired ())
            (PCSatCommon.SolveDeadline.expired_strict ());
          let forms = ref 0 in
          let asked = !Inst.undecided_piece_asked in
          let processes = Atomic.get PCSatCommon.Cvc5Proof.file_count in
          let accepted =
            Inst.piece_proved
              ~ask:(fun _ ->
                incr forms;
                if decided then `Valid else `Timeout)
              [ Lazy.from_val (Some small); Lazy.from_val (Some large) ]
          in
          printf "accepted:%b\nforms:%d retries:%d processes:%d\n" accepted
            !forms
            (!Inst.undecided_piece_asked - asked)
            (Atomic.get PCSatCommon.Cvc5Proof.file_count - processes));
      Coord.LadderSwitches.set
        {
          cfg with
          zero_unknown =
            {
              cfg.zero_unknown with
              external_ =
                {
                  cfg.zero_unknown.external_ with
                  cvc5_retry = None;
                };
            };
        };
      printf "disabled:%b restored:%b\n"
        (Option.is_none !Inst.undecided_piece_prover)
        (not (PCSatCommon.SolveDeadline.active ()))
  | "proof-houdini" ->
      let module Coord = Coordination.Coordinator in
      let module Inst = PCSatCommon.SeqInstantiation in
      let module F = Ast.LogicOld.Formula in
      let retry = Bool.of_string args.(4) in
      let mode = args.(5) in
      let cfg =
        match Coord.Config.of_yojson (Yojson.Safe.from_file args.(6)) with
        | Ok cfg ->
            {
              cfg with
              zero_unknown =
                {
                  cfg.zero_unknown with
                  external_ =
                    {
                      cfg.zero_unknown.external_ with
                      cvc5_retry = (if retry then Some { ms = 100; rlimit = Some 17; on_undecided_form = Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_on_undecided_form cfg.zero_unknown } else None);
                      proof_shortcuts = false;
                    };
                  lemmas = No_lemmas;
                  case_split_index = No_index_cases;
                };
            }
        | Error msg -> failwith msg
      in
      let vcfg =
        match
          Validation.Validator.Config.of_yojson (Yojson.Safe.from_file args.(7))
        with
        | Ok cfg ->
            {
              cfg with
              Validation.Validator.Config.questions =
                (let c = cfg in
                 let q = c.Validation.Validator.Config.questions in
                 {
                   q with
                   readback =
                     {
                       q.readback with
                       retry_undecided_forms = false;
                     };
                   arrays_as_functions = false;
                   clause_check =
                     {
                       q.clause_check with
                       seq_axiom_fallback = Validation.Validator.Config.No_fallback;
                     };
                   weaken = Validation.Validator.Config.QuestionsSwitch.weaken_of ~on:(false) ~keep_cells:(Validation.Validator.Config.QuestionsSwitch.weaken_unreturnable_keep_cells c) ~seq_binders_only:(Validation.Validator.Config.QuestionsSwitch.weaken_seq_binders_only c) ~rest_copy_ask:(Validation.Validator.Config.QuestionsSwitch.weaken_rest_copy_ask c);
                 });
            }
        | Error msg -> failwith msg
      in
      let file = args.(2) ^ ".smt2" in
      Out_channel.write_all file
        ~data:"(set-logic HORN)\n(assert true)\n(check-sat)\n";
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
      in
      Core_unix.unlink file;
      let module V =
        Validation.Validator.Make
          (struct
            let config = PCSatCommon.RLConfig.disabled
          end)
          (struct
            let config = vcfg
          end)
          (struct
            let problem = pcsp
          end)
      in
      let x =
        Ast.LogicOld.Term.mk_var (Ast.Ident.Tvar "houdini_x")
          Ast.LogicOld.T_int.SInt
      in
      let int n = Ast.LogicOld.T_int.mk_int (Z.of_int n) in
      let phi = F.mk_imply (F.gt x (int 2)) (F.gt x (int 1)) in
      Coord.LadderSwitches.set cfg;
      let clock = !Common.Clock.time_of_day_source in
      let monotonic = Common.Clock.is_monotonic () in
      let trace = !Inst.clause_trace in
      let selected = ref 0 in
      let expired = ref false in
      let remaining = ref None in
      let asked = !Inst.undecided_piece_asked in
      let processes = Atomic.get PCSatCommon.Cvc5Proof.file_count in
      Exn.protect
        ~finally:(fun () ->
          Inst.clause_trace := trace;
          Common.Clock.set_time_of_day_source clock;
          Common.Clock.set_monotonic monotonic;
          V.in_houdini_fixed_point := false)
        ~f:(fun () ->
          Common.Clock.set_monotonic false;
          Common.Clock.set_time_of_day_source (Some (fun () -> 1000.));
          V.in_houdini_fixed_point := true;
          (Inst.clause_trace :=
             fun message ->
               let message = Lazy.force message in
               if
                 String.is_prefix message
                   ~prefix:"undecided piece: its largest form"
               then (
                 incr selected;
                 if String.equal mode "expire-at-retry" then
                   V.houdini_deadline := Some (Common.Clock.ns_of_s 999.);
                 expired := V.houdini_budget_spent ();
                 remaining := V.houdini_remaining_ms ()));
          let result =
            V.within_question_budget
              (Some (if String.equal mode "pre-spent" then 0 else 50))
              (fun () ->
                Z3Smt.Z3interface.with_rlimit ~label:"audit-houdini-route"
                  (Some 1) (fun () ->
                    V.check_clause_readback ~guard_both_ways:false ~ladder:true
                      ~timeout:None Map.Poly.empty phi))
          in
          printf
            "result:%s\n\
             selected:%d expired:%b remaining:%s retries:%d processes:%d\n"
            (match result with
            | `Unsat -> "unsat"
            | `Sat _ -> "sat"
            | `Timeout -> "timeout"
            | `Unknown _ -> "unknown")
            !selected !expired
            (Option.value_map !remaining ~default:"-" ~f:Int.to_string)
            (!Inst.undecided_piece_asked - asked)
            (Atomic.get PCSatCommon.Cvc5Proof.file_count - processes));
      Coord.LadderSwitches.set
        {
          cfg with
          zero_unknown =
            {
              cfg.zero_unknown with
              external_ =
                {
                  cfg.zero_unknown.external_ with
                  cvc5_retry = None;
                };
            };
        };
      printf "disabled:%b restored:%b\n"
        (Option.is_none !Inst.undecided_piece_prover)
        (Option.is_none !V.houdini_deadline
        && (not !V.in_capped_question)
        && (not !V.in_houdini_fixed_point)
        && phys_equal !Inst.clause_trace trace
        && Bool.equal (Common.Clock.is_monotonic ()) monotonic
        && phys_equal !Common.Clock.time_of_day_source clock
        && Option.is_none (Stdlib.Domain.DLS.get Z3Smt.Z3interface.rlimit_key)
        && Option.is_none
             (Stdlib.Domain.DLS.get Z3Smt.Z3interface.rlimit_label_key))
  | "sync" -> (
      match Common.Util.Command.sync_command args.(3) arguments [] with
      | lines -> List.iter lines ~f:print_endline
      | exception Common.Util.Command.Shell_error text ->
          printf "shell-error:%s\n" text
      | exception Sys_unix.Break -> print_endline "break")
  | _ ->
      failwith
        "expected budget-route, budget-config, raw, witness, proof, proof-log, \
         proof-log-clock, proof-deadline, proof-callback, proof-houdini or \
         sync"
