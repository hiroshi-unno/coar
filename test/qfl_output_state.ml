open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let wait_until ready n =
  while Atomic.get ready < n do
    Domain.cpu_relax ()
  done

let () =
  let cfg =
    match
      CoAR.Solver.Config.load_config
        "./config/solver/muval_qfl_native_deg1.json"
    with
    | Ok (CoAR.Solver.Config.MuVal cfg) -> cfg
    | Ok _ -> failwith "the QFL test configuration is not a MuVal configuration"
    | Error error -> Error.raise error
  in
  let module Q = MuVal.QflSolver.Make (struct
    let config = cfg
  end) in
  let attempt ready verdict =
    Q.attempt_deferred ~sols:[] ~pareto_cache:[] (fun () ->
        Atomic.incr ready;
        wait_until ready 2;
        Q.print_query_verdict ~print_sol:true ~top_level:true ~weakened:false
          verdict "0s";
        Or_error.return ([ verdict ], [ None ]))
  in
  let ready = Atomic.make 0 in
  let left =
    Domain.spawn (fun () ->
        Q.with_fresh_run_state (fun () -> attempt ready Common.Verdict.Valid))
  in
  let right =
    Domain.spawn (fun () ->
        Q.with_fresh_run_state (fun () -> attempt ready Common.Verdict.Invalid))
  in
  let _, left_verdict, left_line, _ = Domain.join left in
  let _, right_verdict, right_line, _ = Domain.join right in
  check "left concurrent verdict"
    Stdlib.(left_verdict = Some Common.Verdict.Valid);
  check "right concurrent verdict"
    Stdlib.(right_verdict = Some Common.Verdict.Invalid);
  check "left concurrent line"
    (Option.value_map left_line ~default:false
       ~f:(String.is_prefix ~prefix:"valid"));
  check "right concurrent line"
    (Option.value_map right_line ~default:false
       ~f:(String.is_prefix ~prefix:"invalid"));
  let _, _, outer_line, _ =
    Q.attempt_deferred ~sols:[] ~pareto_cache:[] (fun () ->
        let _, _, inner_line, _ =
          Q.attempt_deferred ~sols:[] ~pareto_cache:[] (fun () ->
              Q.print_query_verdict ~print_sol:true ~top_level:true
                ~weakened:false Common.Verdict.Invalid "0s";
              Or_error.return ([ Common.Verdict.Invalid ], [ None ]))
        in
        check "nested inner line"
          (Option.value_map inner_line ~default:false
             ~f:(String.is_prefix ~prefix:"invalid"));
        Q.print_query_verdict ~print_sol:true ~top_level:true ~weakened:false
          Common.Verdict.Valid "0s";
        Or_error.return ([ Common.Verdict.Valid ], [ None ]))
  in
  check "nested outer line"
    (Option.value_map outer_line ~default:false
       ~f:(String.is_prefix ~prefix:"valid"));
  let marker = Failure "qfl output state marker" in
  let propagated =
    try
      ignore
        (Q.attempt_deferred ~sols:[] ~pareto_cache:[] (fun () -> raise marker));
      false
    with exn -> phys_equal exn marker
  in
  check "exception propagates" propagated;
  let _, _, after_line, _ =
    Q.attempt_deferred ~sols:[] ~pareto_cache:[] (fun () ->
        Q.print_query_verdict ~print_sol:true ~top_level:true ~weakened:false
          Common.Verdict.Valid "0s";
        Or_error.return ([ Common.Verdict.Valid ], [ None ]))
  in
  check "exception restores deferral"
    (Option.value_map after_line ~default:false
       ~f:(String.is_prefix ~prefix:"valid"));
  Q.with_fresh_run_state (fun () ->
      let opened = Ast.Ident.Tvar "opened_for_child" in
      let pred =
        QFL.Pred.make Ast.LogicOld.Predicate.Mu (Ast.Ident.Tvar "P") []
          (Ast.LogicOld.Term.mk_var opened Ast.LogicOld.T_real.SReal)
      in
      Q.opened_sup_vars_ref () := Set.Poly.singleton opened;
      Q.set_pqe_tally (0, 0., 0, 0.);
      let child =
        Domain.spawn (fun () ->
            let keeps = Q.carries_opened_sup pred in
            Q.add_pqe_tally (1, 2., 3, 4.);
            keeps)
      in
      check "helper domain keeps the opened supremum definition"
        (Domain.join child);
      check "helper domain contributes to the operation PQE tally"
        Stdlib.(Q.get_pqe_tally () = (1, 2., 3, 4.));
      Q.with_fresh_run_state (fun () ->
          check "nested public operation starts without opened suprema"
            (Set.is_empty !(Q.opened_sup_vars_ref ()));
          check "nested public operation starts with an empty PQE tally"
            Stdlib.(Q.get_pqe_tally () = (0, 0., 0, 0.)));
      check "outer opened supremum state is restored"
        (Q.carries_opened_sup pred);
      check "outer PQE tally is restored"
        Stdlib.(Q.get_pqe_tally () = (1, 2., 3, 4.)));
  printf "QFL output state: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
