(* Z3Released against the bindings' own calls.

   The stubs read the Z3 bindings' custom blocks, whose layout they restate,
   so a Z3 update that changes the layout would make them read garbage.
   Checked here for each of [fixedpoint_query], [fixedpoint_query_r],
   [optimize_check] and [tactic_apply]:
   (1) on small inputs, the stub's call and the bindings' call give the same
       answer (and, where one is read, the same model value or subgoal), and
       the same [Z3.Error] where the bindings raise one;
   (2) during a call that runs for about two seconds (stopped by its own
       budget), another thread runs OCaml code -- the property the stubs exist
       for: through the bindings' call the thread does not run -- and the
       budget's outcome (an answer or an exception) is the same under both.
   The counts of (2) under both calls are printed; only the stub's is
   asserted, together with the bindings' count being far smaller, which is
   what shows the instrument can tell the two apart.  Every apply_result made
   is collected at the end ([Gc.full_major]), which runs the bindings'
   finaliser on the blocks the stub filled.  The result is the exit status.

   From Z3 5.4 on, the bindings release the lock themselves in these four
   calls (Z3 pull request #11476, which added them to the list of long calls
   in [scripts/update_api.py]; it is not in 5.3.3).  Against such a library
   the assertion on the bindings' count is reversed: the thread must run
   through both calls, and the stubs are then redundant.  Against an older
   library a bindings' call that lets the thread run still means a broken
   instrument.  A 5.4 build from before that change (a nightly of an earlier
   date) reports the same version and fails the reversed assertion. *)

(* does the linked library's own binding release the lock in these calls? *)
let bindings_release = (Z3.Version.major, Z3.Version.minor) >= (5, 4)

let ok = ref true

let fail fmt =
  Printf.ksprintf
    (fun s ->
      print_endline ("FAILED: " ^ s);
      ok := false)
    fmt

let status = function
  | Z3.Solver.SATISFIABLE -> "sat"
  | Z3.Solver.UNSATISFIABLE -> "unsat"
  | Z3.Solver.UNKNOWN -> "unknown"

(* the outcome of a call, its exception included *)
let outcome f = try f () with Z3.Error m -> "error " ^ m

let compare_small name expected bindings released =
  let a = outcome bindings and b = outcome released in
  Printf.printf "%s: bindings %s, released %s (expected %s)\n" name a b expected;
  if a <> b || b <> expected then fail "%s" name

(* ---- the fixed-point system: inv(0); inv(x + 1) <- inv(x), x < bound;
   bad <- inv(x), cond(x) ---- *)

let counter ?timeout_ms ?bound ctx cond =
  let fp = Z3.Fixedpoint.mk_fixedpoint ctx in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_symbol params
    (Z3.Symbol.mk_string ctx "engine")
    (Z3.Symbol.mk_string ctx "spacer");
  (match timeout_ms with
  | Some ms -> Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") ms
  | None -> ());
  Z3.Fixedpoint.set_parameters fp params;
  let int = Z3.Arithmetic.Integer.mk_sort ctx in
  let bool = Z3.Boolean.mk_sort ctx in
  let inv = Z3.FuncDecl.mk_func_decl_s ctx "inv" [ int ] bool in
  let bad = Z3.FuncDecl.mk_func_decl_s ctx "bad" [] bool in
  Z3.Fixedpoint.register_relation fp inv;
  Z3.Fixedpoint.register_relation fp bad;
  let x = Z3.Arithmetic.Integer.mk_const_s ctx "x" in
  let n k = Z3.Arithmetic.Integer.mk_numeral_i ctx k in
  let forall body =
    Z3.Quantifier.expr_of_quantifier
    @@ Z3.Quantifier.mk_forall_const ctx [ x ] body None [] [] None None
  in
  Z3.Fixedpoint.add_rule fp (Z3.FuncDecl.apply inv [ n 0 ]) None;
  let step_guard =
    match bound with
    | Some b -> [ Z3.Arithmetic.mk_lt ctx x (n b) ]
    | None -> []
  in
  Z3.Fixedpoint.add_rule fp
    (forall
       (Z3.Boolean.mk_implies ctx
          (Z3.Boolean.mk_and ctx (Z3.FuncDecl.apply inv [ x ] :: step_guard))
          (Z3.FuncDecl.apply inv [ Z3.Arithmetic.mk_add ctx [ x; n 1 ] ])))
    None;
  let c = cond ctx x n in
  Z3.Fixedpoint.add_rule fp
    (forall
       (Z3.Boolean.mk_implies ctx
          (Z3.Boolean.mk_and ctx [ Z3.FuncDecl.apply inv [ x ]; c ])
          (Z3.FuncDecl.apply bad [])))
    None;
  let query =
    Z3.Quantifier.expr_of_quantifier
    @@ Z3.Quantifier.mk_exists_const ctx [ x ]
         (Z3.Boolean.mk_and ctx [ Z3.FuncDecl.apply inv [ x ]; c ])
         None [] [] None None
  in
  (fp, bad, query)

let eq5 ctx x n = Z3.Boolean.mk_eq ctx x (n 5)
let gt10 ctx x n = Z3.Arithmetic.mk_gt ctx x (n 10)
let far ctx x n = Z3.Boolean.mk_eq ctx x (n 1_000_000_000)

let fixedpoint_small () =
  List.iter
    (fun (name, cond, expected) ->
      let via_query q () =
        let ctx = Z3.mk_context [] in
        let fp, _, query = counter ~bound:10 ctx cond in
        status (q fp query)
      in
      let via_query_r q () =
        let ctx = Z3.mk_context [] in
        let fp, bad, _ = counter ~bound:10 ctx cond in
        status (q fp [ bad ])
      in
      compare_small ("query, " ^ name) expected
        (via_query Z3.Fixedpoint.query)
        (via_query Z3Released.fixedpoint_query);
      compare_small ("query_r, " ^ name) expected
        (via_query_r Z3.Fixedpoint.query_r)
        (via_query_r Z3Released.fixedpoint_query_r))
    [ ("reachable x = 5", eq5, "sat"); ("unreachable x > 10", gt10, "unsat") ]

(* ---- optimisation ---- *)

(* maximise x subject to 0 <= x <= 7 (or the unsatisfiable x > 9 too): the
   answer and the model's value of x *)
let optimize_small check unsat () =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let o = Z3.Optimize.mk_opt ctx in
  let x = Z3.Arithmetic.Integer.mk_const_s ctx "x" in
  let n k = Z3.Arithmetic.Integer.mk_numeral_i ctx k in
  Z3.Optimize.add o
    ([ Z3.Arithmetic.mk_ge ctx x (n 0); Z3.Arithmetic.mk_le ctx x (n 7) ]
    @ if unsat then [ Z3.Arithmetic.mk_gt ctx x (n 9) ] else []);
  ignore (Z3.Optimize.maximize o x);
  let st = check o in
  match (st, Z3.Optimize.get_model o) with
  | Z3.Solver.SATISFIABLE, Some m -> (
      match Z3.Model.eval m x true with
      | Some v -> "sat x=" ^ Z3.Expr.to_string v
      | None -> "sat, no value")
  | st, _ -> status st

let optimize_cases () =
  compare_small "optimize, max x <= 7" "sat x=7"
    (optimize_small Z3.Optimize.check false)
    (optimize_small Z3Released.optimize_check false);
  compare_small "optimize, x <= 7 and x > 9" "unsat"
    (optimize_small Z3.Optimize.check true)
    (optimize_small Z3Released.optimize_check true)

(* ---- tactics ---- *)

(* quantifier elimination of exists y. x < y < 3 over the integers: the
   number of subgoals and the subgoal *)
let tactic_small apply with_params () =
  let ctx = Z3.mk_context [] in
  let x = Z3.Arithmetic.Integer.mk_const_s ctx "x" in
  let y = Z3.Arithmetic.Integer.mk_const_s ctx "y" in
  let n k = Z3.Arithmetic.Integer.mk_numeral_i ctx k in
  let phi =
    Z3.Quantifier.expr_of_quantifier
    @@ Z3.Quantifier.mk_exists_const ctx [ y ]
         (Z3.Boolean.mk_and ctx
            [ Z3.Arithmetic.mk_lt ctx x y; Z3.Arithmetic.mk_lt ctx y (n 3) ])
         None [] [] None None
  in
  let g = Z3.Goal.mk_goal ctx false false false in
  Z3.Goal.add g [ phi ];
  let p =
    if with_params then (
      let p = Z3.Params.mk_params ctx in
      Z3.Params.add_bool p
        (Z3.Symbol.mk_string ctx "eliminate_variables_as_block")
        true;
      Some p)
    else None
  in
  let r = apply (Z3.Tactic.mk_tactic ctx "qe") g p in
  Printf.sprintf "%d subgoal(s): %s"
    (Z3.Tactic.ApplyResult.get_num_subgoals r)
    (Z3.Goal.to_string (Z3.Tactic.ApplyResult.get_subgoal r 0))

(* a parameter the tactic does not know: the bindings raise Z3.Error *)
let tactic_error apply () =
  let ctx = Z3.mk_context [] in
  let g = Z3.Goal.mk_goal ctx false false false in
  Z3.Goal.add g [ Z3.Boolean.mk_true ctx ];
  let p = Z3.Params.mk_params ctx in
  Z3.Params.add_bool p (Z3.Symbol.mk_string ctx "no_such_parameter") true;
  let r = apply (Z3.Tactic.mk_tactic ctx "qe") g (Some p) in
  string_of_int (Z3.Tactic.ApplyResult.get_num_subgoals r)

let tactic_cases () =
  let expected = tactic_small Z3.Tactic.apply false () in
  compare_small "tactic qe" expected
    (tactic_small Z3.Tactic.apply false)
    (tactic_small Z3Released.tactic_apply false);
  compare_small "tactic qe with params" expected
    (tactic_small Z3.Tactic.apply true)
    (tactic_small Z3Released.tactic_apply true);
  let expected_error = outcome (tactic_error Z3.Tactic.apply) in
  if String.length expected_error < 6 || String.sub expected_error 0 6 <> "error "
  then fail "tactic with an unknown parameter raised nothing: %s" expected_error;
  compare_small "tactic, unknown parameter" expected_error
    (tactic_error Z3.Tactic.apply)
    (tactic_error Z3Released.tactic_apply)

(* ---- long calls: the pigeonhole principle, 13 pigeons in 12 holes, which
   no Z3 tactic decides in two seconds ---- *)

let pigeonhole ctx =
  let holes = 12 in
  let pigeons = holes + 1 in
  let v p h = Z3.Boolean.mk_const_s ctx (Printf.sprintf "p%d_h%d" p h) in
  let some_hole =
    List.init pigeons (fun p ->
        Z3.Boolean.mk_or ctx (List.init holes (fun h -> v p h)))
  in
  let at_most_one =
    List.concat
      (List.init holes (fun h ->
           List.concat
             (List.init pigeons (fun p ->
                  List.init (pigeons - p - 1) (fun d ->
                      Z3.Boolean.mk_not ctx
                        (Z3.Boolean.mk_and ctx [ v p h; v (p + d + 1) h ]))))))
  in
  some_hole @ at_most_one

(* how many times another thread ran OCaml code during [call ()], and how
   many rounds of allocation another domain completed meanwhile; [call] is
   expected to last about two seconds *)
let ticks_during call =
  let ticks = Atomic.make 0 and stop = Atomic.make false in
  let rounds = Atomic.make 0 in
  let t =
    Thread.create
      (fun () ->
        while not (Atomic.get stop) do
          Thread.delay 0.01;
          Atomic.incr ticks
        done)
      ()
  in
  let d =
    Domain.spawn (fun () ->
        while not (Atomic.get stop) do
          (* enough allocation to need a minor collection every round *)
          ignore (Sys.opaque_identity (List.init 100_000 (fun i -> i)));
          Atomic.incr rounds
        done)
  in
  Thread.delay 0.2;
  let before = Atomic.get ticks and rounds_before = Atomic.get rounds in
  (* the monotonic clock: the time of day can step by seconds in a VM *)
  let t0 = Common.PhaseTime.now () in
  let r = outcome call in
  let during = Atomic.get ticks - before in
  let rounds_during = Atomic.get rounds - rounds_before in
  let elapsed = Common.PhaseTime.now () -. t0 in
  Atomic.set stop true;
  Thread.join t;
  Domain.join d;
  (r, elapsed, during, rounds_during)

let long_case name bindings released =
  let r1, e1, d1, g1 = ticks_during bindings in
  let r2, e2, d2, g2 = ticks_during released in
  Printf.printf
    "%s: bindings %s in %.2f s, thread ran %d times, domain %d rounds; released \
     %s in %.2f s, thread ran %d times, domain %d rounds\n"
    name r1 e1 d1 g1 r2 e2 d2 g2;
  (* the thread wakes every 10 ms: over a call of at least 1 s it must have
     run at least 20 times through the stub; through the bindings, at least
     as often where they release the lock, and otherwise, where they keep it,
     at most a quarter of the stub's count *)
  if not (e2 >= 1.0 && d2 >= 20) then fail "%s: the thread did not run" name;
  if bindings_release then (
    if not (e1 >= 1.0 && d1 >= 20) then
      fail "%s: the bindings' call kept the lock on Z3 %s" name
        Z3.Version.to_string)
  else if not (e1 >= 1.0 && d1 * 4 < d2) then
    fail "%s: the bindings' call let the thread run (instrument broken?)" name;
  (* the budget's outcome is the same under both *)
  if r1 <> r2 then fail "%s: outcomes differ" name

let long_query q () =
  let ctx = Z3.mk_context [] in
  let fp, _, query = counter ~timeout_ms:2000 ctx far in
  status (q fp query)

let long_query_r q () =
  let ctx = Z3.mk_context [] in
  let fp, bad, _ = counter ~timeout_ms:2000 ctx far in
  status (q fp [ bad ])

let long_optimize check () =
  let ctx = Z3.mk_context [ ("timeout", "2000") ] in
  let o = Z3.Optimize.mk_opt ctx in
  Z3.Optimize.add o (pigeonhole ctx);
  status (check o)

let long_tactic apply () =
  let ctx = Z3.mk_context [] in
  let g = Z3.Goal.mk_goal ctx false false false in
  Z3.Goal.add g (pigeonhole ctx);
  let t = Z3.Tactic.try_for ctx (Z3.Tactic.mk_tactic ctx "smt") 2000 in
  let r = apply t g None in
  Printf.sprintf "%d subgoal(s)" (Z3.Tactic.ApplyResult.get_num_subgoals r)

let () =
  Printf.printf "Z3 %s: the bindings %s the lock in the long calls\n"
    Z3.Version.to_string
    (if bindings_release then "release" else "keep");
  fixedpoint_small ();
  optimize_cases ();
  tactic_cases ();
  long_case "long query" (long_query Z3.Fixedpoint.query)
    (long_query Z3Released.fixedpoint_query);
  long_case "long query_r"
    (long_query_r Z3.Fixedpoint.query_r)
    (long_query_r Z3Released.fixedpoint_query_r);
  long_case "long optimize" (long_optimize Z3.Optimize.check)
    (long_optimize Z3Released.optimize_check);
  long_case "long tactic" (long_tactic Z3.Tactic.apply)
    (long_tactic Z3Released.tactic_apply);
  (* the finalisers of every block made above, the stub's included *)
  Gc.full_major ();
  print_endline (if !ok then "OK" else "FAILED");
  exit (if !ok then 0 else 1)
