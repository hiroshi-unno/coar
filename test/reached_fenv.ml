(* Do [declare_reached_functions_only] (PCSat; [Z3interface.fenv_for_query],
 * [Z3interface.declare_reached]) and [prune_unreached_definitions]
 * ([PCSP.Problem.prune_unreached_definitions]) keep their contracts?  What is
 * held:
 *   - off (the default), a query's function environment is passed on as it
 *     is: [fenv_for_query] returns its argument, and a query declares every
 *     function of the environment, applied or not;
 *   - on, a query declares exactly the functions it reaches: those it applies,
 *     and those a reached function's definition applies (transitively); an
 *     unused definition is never declared, and a query that applies nothing
 *     declares nothing;
 *   - on, a query that applies a function still sees its definition: a
 *     question whose answer depends on the definition (unsat with it, sat if
 *     the function were uninterpreted) gets the same answer as off;
 *   - a kept context ([declare_reached]) declares each reached function once,
 *     at the first batch that reaches it, and a later batch declares only
 *     what is new;
 *   - pruning keeps in a problem's own environment exactly the definitions
 *     its clauses reach (transitively) and the size functions, and returns
 *     the problem itself when nothing is dropped;
 *   - end to end, with both switches on, a linear loop whose goal applies a
 *     defined function, with two unused recursive definitions beside it,
 *     gets the verdicts its sat and unsat twins are named for (a function
 *     lost from a query would be uninterpreted there, and the sat twin would
 *     then fail in the models where it differs from its definition);
 *   - [lambda_unsat_ignores_unreached_definitions]: a native unsat to a
 *     question holding an array lambda, beside definitions it does not reach,
 *     is read as a refutation only with the switch on, and never when the
 *     question applies a defined function.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/reached_fenv.exe && ./_build/default/test/reached_fenv.exe
 *
 * With file arguments it prints, per file, how many definitions the parsed
 * problem holds and how many its clauses reach, and stops (an instrument; no
 * solver is asked). *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "reached_fenv" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

(* [twice] calls [inc], [unused] is applied by nothing; [inc] is not
   recursive in itself but is registered as a recursive definition like every
   function of the environment *)
let defs =
  {|(define-fun-rec inc ((x Int)) Int (+ x 1))
(define-fun-rec twice ((x Int) (k Int)) Int
  (ite (<= k 0) x (twice (inc (inc x)) (- k 1))))
(define-fun-rec unused ((x Int) (k Int)) Int
  (ite (<= k 0) x (+ (unused x (- k 1)) 2)))|}

let loop goal =
  sprintf
    {|(set-logic HORN)
%s
(declare-fun inv (Int Int Int) Bool)
(assert (forall ((x Int) (j Int)) (=> (= j 0) (inv x j x))))
(assert (forall ((x Int) (j Int) (r Int))
  (=> (and (inv x j r) (>= j 0) (<= (+ j 1) 3)) (inv x (+ j 1) (+ r 2)))))
(assert (forall ((x Int) (r Int)) (=> (inv x 3 r) %s)))
(check-sat)
|}
    defs goal

let tvar s = Ident.Tvar s

(* the names a call declares, through the declaration hook *)
let declared_by f =
  let names = ref [] in
  Z3Smt.Z3interface.rec_func_decl_hook := (fun _ n -> names := n :: !names);
  let r = f () in
  Z3Smt.Z3interface.rec_func_decl_hook := (fun _ _ -> ());
  (r, List.dedup_and_sort ~compare:String.compare !names)

let app name args =
  let params, sret, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar name) in
  Term.mk_fsym_app (FVar (tvar name, List.map params ~f:snd, sret)) args

let x = Term.mk_var (tvar "x") T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

(* [twice x 2 = x + 4] holds; its negation is unsat only with the
   definitions, sat when [twice] is uninterpreted (built after the fixture is
   parsed, since the function's sort is read from the environment) *)
let needs_def () = Formula.mk_neg (Formula.eq (app "twice" [ x; int 2 ]) (T_int.mk_add x (int 4)))
let applies_nothing = Formula.eq (T_int.mk_add x (int 1)) (int 3)
let names fenv = List.sort ~compare:String.compare (List.map (Map.Poly.keys fenv) ~f:Ident.name_of_tvar)
let set_switch b = Atomic.set Z3Smt.Z3interface.declare_reached_functions_only b

let answer = function
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | `Unknown _ -> "unknown"
  | `Timeout -> "timeout"
  | _ -> "other"

let ask phi =
  declared_by (fun () ->
      answer
        (Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~fresh_solver:true
           ~id:None (get_fenv ()) [ phi ]))

let unit_tests () =
  with_file (loop "(= r (+ x 6))") @@ fun file ->
  ignore (parse file : PCSP.Problem.t);
  let fenv = get_fenv () in
  check "fixture: three definitions in the environment"
    (Stdlib.( = ) (names fenv) [ "inc"; "twice"; "unused" ]);
  let policy declare_reached_only_value reached_first_validity_value =
    Z3Smt.Z3interface.
      {
        declare_reached_only = declare_reached_only_value;
        reached_first_validity = reached_first_validity_value;
        kill_unreturning_under_binder = false;
        drop_unreached_with_property = false;
        lambda_unsat_ignores_unreached_definitions = false;
      }
  in
  set_switch true;
  Z3Smt.Z3interface.with_definition_query_policy (policy false false)
    (fun () ->
      check "an explicit off policy ignores an earlier process-global on"
        (phys_equal
           (Z3Smt.Z3interface.fenv_for_query fenv [ needs_def () ])
           fenv);
      Z3Smt.Z3interface.with_definition_query_policy (policy true true)
        (fun () ->
          check "a nested on policy sees only reached definitions"
            (Stdlib.( = )
               (names
                  (Z3Smt.Z3interface.fenv_for_query fenv [ needs_def () ]))
               [ "inc"; "twice" ]));
      check "leaving a nested policy restores the enclosing off policy"
        (phys_equal
           (Z3Smt.Z3interface.fenv_for_query fenv [ needs_def () ])
           fenv));
  let asks = ref [] in
  let ask_valid ~reduced env =
    asks := (reduced, Map.Poly.length env) :: !asks;
    if reduced then `Valid else `Invalid []
  in
  Z3Smt.Z3interface.with_definition_query_policy (policy false false)
    (fun () ->
      ignore
        (Z3Smt.Z3interface.valid_reached_first fenv applies_nothing ask_valid));
  check "reached-first off asks the complete environment once"
    (Stdlib.( = ) !asks [ (false, Map.Poly.length fenv) ]);
  asks := [];
  Z3Smt.Z3interface.with_definition_query_policy (policy false true)
    (fun () ->
      ignore
        (Z3Smt.Z3interface.valid_reached_first fenv applies_nothing ask_valid));
  check "reached-first on accepts a reduced proof without a full retry"
    (Stdlib.( = ) !asks [ (true, 0) ]);
  set_switch false;
  check "off: fenv_for_query returns its argument"
    (phys_equal (Z3Smt.Z3interface.fenv_for_query fenv [ needs_def () ]) fenv);
  let a_off, d_off = ask (needs_def ()) in
  check (sprintf "off: the query is %s" a_off) (String.equal a_off "unsat");
  check
    (sprintf "off: every function declared (%s)" (String.concat ~sep:" " d_off))
    (Stdlib.( = ) d_off [ "inc"; "twice"; "unused" ]);
  set_switch true;
  check "on: the reached part is the applied function and what it calls"
    (Stdlib.( = )
       (names (Z3Smt.Z3interface.fenv_for_query fenv [ needs_def () ]))
       [ "inc"; "twice" ]);
  check "on: a formula applying nothing reaches nothing"
    (Map.Poly.is_empty
       (Z3Smt.Z3interface.fenv_for_query fenv [ applies_nothing ]));
  let a_on, d_on = ask (needs_def ()) in
  check (sprintf "on: the query is %s, as off" a_on) (String.equal a_on a_off);
  check
    (sprintf "on: only reached functions declared (%s)"
       (String.concat ~sep:" " d_on))
    (Stdlib.( = ) d_on [ "inc"; "twice" ]);
  let a_none, d_none = ask applies_nothing in
  check (sprintf "on: a query applying nothing is %s" a_none)
    (String.equal a_none "sat");
  check "on: a query applying nothing declares nothing" (List.is_empty d_none);
  (* a kept context, as the synthesis phase keeps one *)
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let dtenv = Set.Poly.empty in
  let z3fenv, d1 =
    declared_by (fun () ->
        Z3Smt.Z3interface.declare_reached ~id:None ctx Map.Poly.empty fenv
          dtenv [ applies_nothing ])
  in
  check "kept context: a batch applying nothing declares nothing"
    (Map.Poly.is_empty z3fenv && List.is_empty d1);
  let z3fenv, d2 =
    declared_by (fun () ->
        Z3Smt.Z3interface.declare_reached ~id:None ctx z3fenv fenv dtenv
          [ needs_def () ])
  in
  check "kept context: the batch applying twice declares twice and inc"
    (Stdlib.( = ) d2 [ "inc"; "twice" ] && Map.Poly.length z3fenv = 2);
  let z3fenv, d3 =
    declared_by (fun () ->
        Z3Smt.Z3interface.declare_reached ~id:None ctx z3fenv fenv dtenv
          [ needs_def (); applies_nothing ])
  in
  check "kept context: a later batch redeclares nothing"
    (List.is_empty d3 && Map.Poly.length z3fenv = 2);
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver
    [
      Z3Smt.Z3interface.of_formula_with_z3fenv ~id:None ctx [] [] z3fenv dtenv
        (needs_def ());
    ];
  check "kept context: the converted query sees the definitions (unsat)"
    (Stdlib.( = ) (Z3.Solver.check solver []) Z3.Solver.UNSATISFIABLE);
  set_switch false

(* [PCSP.Problem.prune_unreached_definitions] on parsed fixtures *)
let prune_tests () =
  let pruned text =
    with_file text @@ fun file ->
    let pcsp = parse file in
    let pcsp' = PCSP.Problem.prune_unreached_definitions pcsp in
    (pcsp, pcsp', names (PCSP.Problem.fenv_of pcsp'))
  in
  let _, _, kept = pruned (loop "(= r (+ x 6))") in
  check
    (sprintf "prune: a problem applying nothing keeps nothing (%s)"
       (String.concat ~sep:" " kept))
    (List.is_empty kept);
  let _, _, kept = pruned (loop "(= r (twice x 3))") in
  check
    (sprintf "prune: the applied function and what it calls are kept (%s)"
       (String.concat ~sep:" " kept))
    (Stdlib.( = ) kept [ "inc"; "twice" ]);
  let pcsp, pcsp', _ =
    pruned
      {|(set-logic HORN)
(define-fun-rec inc ((x Int)) Int (+ x 1))
(declare-fun inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (inv x) (inv (inc x)))))
(assert (forall ((x Int)) (=> (inv x) (>= x 0))))
(check-sat)
|}
  in
  check "prune: nothing to drop returns the problem itself" (phys_equal pcsp pcsp');
  let _, _, kept =
    pruned
      {|(set-logic HORN)
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(define-fun-rec spare ((x Int)) Int (+ x 1))
(declare-fun P (L) Bool)
(assert (P nil))
(assert (forall ((x L)) (=> (P x) (P (cons 1 x)))))
(assert (forall ((x L)) (=> (and (P x) ((_ is cons) x)) (>= (hd x) 1))))
(check-sat)
|}
  in
  check
    (sprintf "prune: the size function is kept, the unused one dropped (%s)"
       (String.concat ~sep:" " kept))
    (List.length kept = 1
    && List.for_all kept ~f:(fun n -> Ident.is_size_fun_var (tvar n)))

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
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.recursive_functions =
        {
          cfg.recursive_functions with
          definitions =
            {
              cfg.recursive_functions.definitions with
              declare_reached_only = true;
              prune_unreached = true;
            };
        };
    }

let verdict_tests () =
  (* [r = inc x + 5] is [r = x + 6], the loop's value; [+ 6] is false.  The
     goal applies [inc] only: a goal applying the recursive [twice] puts
     [twice] into the hypothesis space (every reached function is applied to
     the parameters' terms) and the truth of such a qualifier at a parametric
     example is a question about the recursion that Z3 does not settle within
     its budget -- the stall the pruning removes for an unused definition,
     which this test cannot also cover for a used one *)
  List.iter
    [
      ("sat", "(= r (+ (inc x) 5))", `Sat);
      ("unsat", "(= r (+ (inc x) 6))", `Unsat);
    ]
    ~f:(fun (name, goal, expected) ->
      let (module S : PCSat.Solver.SolverType) = solver () in
      let got =
        with_file (loop goal) @@ fun file ->
        match S.solve ~filename:(Some file) (parse file) with
        | Ok (PCSP.Problem.Sat _, _) -> `Sat
        | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
        | Ok _ -> `Other
        | Error _ -> `Error
      in
      check
        (sprintf "end to end, on: the %s twin is %s" name
           (match got with
           | `Sat -> "sat"
           | `Unsat -> "unsat"
           | `Other -> "other"
           | `Error -> "an error"))
        (Stdlib.( = ) got expected))

(* the instrument: per file, the definitions the parsed problem's clauses
   reach and those they do not (parse only, no solver asked) *)
let census files =
  List.iter files ~f:(fun file ->
      match parse file with
      | exception e ->
          printf "FENV %s error %s\n%!" file
            (String.prefix (Exn.to_string e) 80)
      | pcsp ->
          let fenv = get_fenv () in
          let reached =
            Z3Smt.Z3interface.fenv_reached_by fenv
              (PCSP.Problem.old_formula_of pcsp)
          in
          let unreached =
            List.filter (names fenv) ~f:(fun n ->
                not (Map.Poly.mem reached (tvar n)))
          in
          printf "FENV %s defs %d reached %d unreached %d%s\n%!" file
            (Map.Poly.length fenv) (Map.Poly.length reached)
            (List.length unreached)
            (if List.is_empty unreached then ""
             else " : " ^ String.concat ~sep:" " unreached))

(* [Z3interface.lambda_refutation_reaches_no_definition] read through the
   certificate of a native [unsat] (no solver is asked): a refutation of a
   question holding an array lambda, beside a definition that is not stated
   as an equation (it has a recorded property), is read as a refutation with
   [lambda_unsat_ignores_unreached_definitions] on when the question applies
   no defined function, and stays undecided when it applies one -- here a
   recursive one -- or when the switch is off. *)
let lambda_unsat_tests () =
  with_file (loop "(= r (+ x 6))") @@ fun file ->
  ignore (parse file : PCSP.Problem.t);
  let fenv = get_fenv () in
  let with_property (params, sret, body, flag, _) =
    (params, sret, body, flag, Formula.geq (T_int.mk_add x (int 1)) x)
  in
  let inc_only =
    Map.Poly.singleton (tvar "inc")
      (with_property (Map.Poly.find_exn fenv (tvar "inc")))
  in
  let inc_twice =
    Map.Poly.set inc_only ~key:(tvar "twice")
      ~data:(Map.Poly.find_exn fenv (tvar "twice"))
  in
  let i = Term.mk_var (tvar "i") T_int.SInt in
  let lam = T_array.mk_lambda (tvar "i", T_int.SInt) T_int.SInt (T_int.mk_add i (int 1)) in
  let reads_lambda =
    Formula.mk_neg
      (Formula.eq (T_array.mk_select T_int.SInt T_int.SInt lam x) (T_int.mk_add x (int 1)))
  in
  let policy on =
    Z3Smt.Z3interface.
      {
        declare_reached_only = false;
        reached_first_validity = false;
        kill_unreturning_under_binder = false;
        drop_unreached_with_property = false;
        lambda_unsat_ignores_unreached_definitions = on;
      }
  in
  let certify on fenv phis =
    Z3Smt.Z3interface.with_definition_query_policy (policy on) (fun () ->
        answer
          (Z3Smt.Z3interface.certify_shared_native_result_body
             ~asked_sequence_free:false ~id:None fenv phis `Unsat))
  in
  check "lambda unsat, unreached definition with a property, switch off: undecided"
    (String.equal (certify false inc_only [ reads_lambda ]) "unknown");
  check "lambda unsat, unreached definition with a property, switch on: unsat"
    (String.equal (certify true inc_only [ reads_lambda ]) "unsat");
  check "lambda unsat applying a recursive definition, switch on: undecided"
    (String.equal (certify true inc_twice [ reads_lambda; needs_def () ]) "unknown");
  check "lambda unsat applying a non-recursive definition, switch on: undecided"
    (String.equal
       (certify true inc_only
          [ reads_lambda; Formula.eq (app "inc" [ x ]) (T_int.mk_add x (int 1)) ])
       "unknown")

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] ->
      unit_tests ();
      lambda_unsat_tests ();
      prune_tests ();
      verdict_tests ();
      printf "reached_fenv: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | files -> census files
