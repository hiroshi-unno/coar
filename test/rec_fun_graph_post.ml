(* Do the two later stages of the counted-recursion encoding keep their
 * contracts?
 *
 *   - [PCSP.RecFunGraph.encode_clauses] (the clause-form entry point behind
 *     PCSat's [After_preprocessing]): with
 *     [~unknown_free_only:true] a clause that mentions an unknown is kept as
 *     the very value it was and an unknown-free one beside it is encoded
 *     (one unknown, goal, base and step); [~only] restricts the encoded
 *     clauses to those it picks, and picking none returns the problem
 *     itself; a problem not in clause form is returned as it is;
 *     [~keep_functions:true] keeps a definition nothing applies any more,
 *     which leaves the environment without it; [encodable_clauses] picks
 *     exactly the clauses holding a candidate application;
 *   - the solver with [After_preprocessing]: the read-time
 *     encoding is never applied (its counter does not move) and the
 *     clause-form one is; a clause whose only unknown predicate elimination
 *     removes is encoded after preprocessing, while one whose unknown stays
 *     (a loop) is not; small relational properties of counted functions get
 *     the verdict they are named for, with and without
 *     [dynamic];
 *   - with [After_elimination] instead, the same encoding is
 *     applied right after predicate elimination (the clause whose unknown
 *     elimination removes is encoded, an invalid unknown-free clause is
 *     refuted by the sweep before anything is encoded) and the named
 *     verdicts are kept;
 *   - with [refute_first], in either
 *     placement, an invalid unknown-free clause that applies a recursive
 *     function under a quantifier (which neither the plain sweep nor the
 *     loop's validator can refute) is answered [unsat] by the zero-unknown
 *     verdict, and a valid one is still encoded;
 *   - [PCSatCommon.RecFunDynamic.solve], with a stand-in for the solve: a
 *     report of an armed clause ends in one restart whose problem has that
 *     clause encoded, every other clause kept and the function environment
 *     whole; a report of a clause that is not a candidate, or with the
 *     registry off, gives no restart and the stand-in's [unknown]; a [sat]
 *     with a report pending is returned as it is.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/rec_fun_graph_post.exe && ./_build/default/test/rec_fun_graph_post.exe *)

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
  let file = Filename_unix.temp_file "rec_fun_graph_post" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let sum_def =
  {|(define-fun-rec sum ((x Int) (k Int)) Int
  (ite (<= k 0) 0 (+ (sum x (- k 1)) x)))|}

let add2_def =
  {|(define-fun-rec add2 ((x Int) (k Int)) Int
  (ite (<= k 0) x (+ (add2 x (- k 1)) 2)))|}

let problem defs asserts =
  sprintf "(set-logic HORN)\n%s\n%s\n(check-sat)\n" defs asserts

let in_fenv name pcsp =
  Map.Poly.existsi (PCSP.Problem.params_of pcsp).PCSP.Params.fenv
    ~f:(fun ~key ~data:_ -> String.equal (Ident.name_of_tvar key) name)

let has_app_of name pcsp =
  let fml = PCSP.Problem.old_formula_of pcsp in
  Set.exists (Formula.fvar_apps_of fml) ~f:(function
    | Term.FunApp (FVar (g, _, _), _, _) ->
        String.equal (Ident.name_of_tvar g) name
    | _ -> false)

(* the problem in the clause form the preprocessor ends with *)
let clause_form pcsp =
  PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize pcsp

let clauses p = PCSP.Problem.clauses_of ~full_clauses:false p

let mentions_unknown p cl =
  (not (Set.is_empty (Clause.pvs_of cl)))
  || Set.exists
       (Logic.Term.fvs_of (snd (Clause.to_senv_formula cl)))
       ~f:(Map.Poly.mem (PCSP.Problem.senv_of p))

let mixed =
  problem
    (sum_def ^ "\n(declare-fun p (Int Int) Bool)")
    "(assert (forall ((x Int)) (=> (>= x 0) (p x 4))))\n\
     (assert (forall ((x Int) (y Int)) (=> (p x y) (>= (sum x y) 0))))\n\
     (assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 4))))"

let clause_tests () =
  with_file mixed @@ fun file ->
  let raw = parse file in
  let p0, added = PCSP.RecFunGraph.encode_clauses ~unknown_free_only:true raw in
  check "clauses: a raw problem is returned as it is"
    (List.is_empty added && phys_equal p0 raw);
  let p = clause_form raw in
  let with_unknown = Set.filter (clauses p) ~f:(mentions_unknown p) in
  let p', added = PCSP.RecFunGraph.encode_clauses ~unknown_free_only:true p in
  check "clauses: one unknown for the unknown-free clause"
    (List.length added = 1);
  check "clauses: every clause with an unknown is kept as the same value"
    (Set.for_all with_unknown ~f:(Set.mem (clauses p')));
  check "clauses: the unknown-free clause is gone, goal, base and step added"
    (Set.length (clauses p') = Set.length (clauses p) + 2
    && Set.exists (clauses p) ~f:(fun cl -> not (Set.mem (clauses p') cl)));
  check "clauses: the function is still applied (by the kept clause)"
    (has_app_of "sum" p' && in_fenv "sum" p');
  let p'', added = PCSP.RecFunGraph.encode_clauses ~only:(fun _ -> false) p in
  check "clauses: picking nothing returns the problem itself"
    (List.is_empty added && phys_equal p'' p);
  let encodable =
    PCSP.RecFunGraph.encodable_clauses (PCSP.Problem.params_of p) (clauses p)
  in
  check
    (sprintf "clauses: two clauses apply sum outside a binder (%d)"
       (Set.length encodable))
    (Set.length encodable = 2);
  (* every clause encoded: nothing applies [sum] any more *)
  let pa, _ = PCSP.RecFunGraph.encode_clauses p in
  check "clauses: encoding everything drops the definition"
    ((not (has_app_of "sum" pa)) && not (in_fenv "sum" pa));
  let pk, _ = PCSP.RecFunGraph.encode_clauses ~keep_functions:true p in
  check "clauses: [keep_functions] keeps it"
    ((not (has_app_of "sum" pk)) && in_fenv "sum" pk)

(* the parameters of a static placement after preprocessing: those [cfg]
   states, or the defaults under any other placement *)
let after_of (cfg : PCSat.Config.t) : PCSat.Config.graph_after =
  match cfg.recursive_functions.graph with
  | Graph { placement = After_preprocessing a | After_elimination a } -> a
  | Graph { placement = As_read _ | Dynamic_only } | Off ->
      Result.ok_or_failwith (PCSat.Config.graph_after_of_yojson (`Assoc []))

let set_placement placement (cfg : PCSat.Config.t) =
  {
    cfg with
    recursive_functions =
      { cfg.recursive_functions with graph = Graph { placement } };
  }

(* [f] applied to the parameters of a static placement after preprocessing;
   [cfg] itself under any other placement *)
let map_after f (cfg : PCSat.Config.t) =
  match cfg.recursive_functions.graph with
  | Graph { placement = After_preprocessing a } ->
      set_placement (After_preprocessing (f a)) cfg
  | Graph { placement = After_elimination a } ->
      set_placement (After_elimination (f a)) cfg
  | Graph { placement = As_read _ | Dynamic_only } | Off -> cfg

let solver settings =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  (* the refute-first step is on by default; every check states whether it
     wants it, and only [refuting] turns it on *)
  PCSat.Solver.make
    (settings
       (map_after
          (fun a -> { a with PCSat.Config.refute_first = No_refute_first })
          cfg))

(* the encoding after the last preprocessing pass; the placement is stated,
   since the default moves the encoding earlier *)
let post (cfg : PCSat.Config.t) =
  set_placement (After_preprocessing (after_of cfg)) cfg

let post_dyn (cfg : PCSat.Config.t) =
  set_placement (After_preprocessing { (after_of cfg) with dynamic = true }) cfg

(* the same static encoding applied right after predicate elimination (the
   preprocessor's hook) rather than after the last preprocessing pass *)
let post_elim (cfg : PCSat.Config.t) =
  set_placement (After_elimination (after_of cfg)) cfg

(* the two placements with the refute-first step *)
let refuting settings (cfg : PCSat.Config.t) =
  map_after
    (fun a ->
      {
        a with
        PCSat.Config.refute_first =
          Refute_first
            { kill_ms = 10000; rlimit = Some 100_000; read_proof = None };
      })
    (settings cfg)

let solve settings text =
  let (module S : PCSat.Solver.SolverType) = solver settings in
  with_file text @@ fun file ->
  match S.solve ~filename:(Some file) (parse file) with
  | Ok (PCSP.Problem.Sat _, _) -> `Sat
  | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
  | Ok _ -> `Other
  | Error e -> `Error (Error.to_string_hum e)

let str_of = function
  | `Sat -> "sat"
  | `Unsat -> "unsat"
  | `Other -> "other"
  | `Error e -> "error " ^ e

(* how the read-time and the clause-form counters move over one solve *)
let counted settings text =
  let r0 = Atomic.get PCSP.RecFunGraph.encodings_introducing in
  let c0 = Atomic.get PCSP.RecFunGraph.clause_encodings_introducing in
  let v = solve settings text in
  ( v,
    Atomic.get PCSP.RecFunGraph.encodings_introducing - r0,
    Atomic.get PCSP.RecFunGraph.clause_encodings_introducing - c0 )

let solver_tests () =
  (* the unknown [p] is eliminated by preprocessing, leaving a clause that
     mentions no unknown: encoded after preprocessing, never at read time *)
  let eliminated =
    problem
      (sum_def ^ "\n(declare-fun p (Int Int) Bool)")
      "(assert (forall ((x Int) (y Int)) (=> (and (>= x 0) (>= y 0)) (p x y))))\n\
       (assert (forall ((x Int) (y Int)) (=> (p x y) (>= (sum x y) 0))))"
  in
  let v, r, c = counted post eliminated in
  check
    (sprintf
       "post: eliminated unknown, encoded after preprocessing (%s, %d, %d)"
       (str_of v) r c)
    (Stdlib.( = ) v `Sat && r = 0 && c >= 1);
  (* a loop keeps its unknown through preprocessing: not encoded *)
  let loop =
    problem
      (sum_def ^ "\n(declare-fun inv (Int Int) Bool)")
      "(assert (forall ((x Int)) (=> (>= x 0) (inv x 0))))\n\
       (assert (forall ((x Int) (k Int)) (=> (and (inv x k) (< k 10)) (inv x \
       (+ k 1)))))\n\
       (assert (forall ((x Int) (k Int)) (=> (inv x k) (>= (sum x k) 0))))"
  in
  let v, r, c = counted post loop in
  check
    (sprintf "post: a clause whose unknown stays is not encoded (%s, %d, %d)"
       (str_of v) r c)
    ((not (Stdlib.( = ) v `Unsat)) && r = 0 && c = 0);
  let cases =
    [
      ( "one application, sat",
        "(assert (forall ((x Int)) (= (add2 x 3) (+ x 6))))",
        `Sat );
      ( "one application, unsat",
        "(assert (forall ((x Int)) (= (add2 x 3) (+ x 7))))",
        `Unsat );
      ( "two applications, sat",
        "(assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 4))))",
        `Sat );
      ( "two applications, unsat",
        "(assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 5))))",
        `Unsat );
      ( "guarded, sat",
        "(assert (forall ((x Int)) (=> (>= x 0) (>= (sum x 4) 0))))",
        `Sat );
      ( "guarded, unsat",
        "(assert (forall ((x Int)) (=> (>= x 0) (> (sum x 4) 0))))",
        `Unsat );
    ]
  in
  (* properties at a symbolic counter, which need an induction: the
     clause-form encoding acts on the true one (the false one may already be
     refuted in preprocessing, by unfolding, before anything is encoded) *)
  let inductive =
    [
      ( "symbolic counter, sat",
        "(assert (forall ((x Int) (k Int)) (=> (and (>= x 0) (>= k 0)) (>= \
         (sum x k) 0))))",
        `Sat );
      ( "symbolic counter, unsat",
        "(assert (forall ((x Int) (k Int)) (=> (and (>= x 0) (>= k 0)) (> (sum \
         x k) 0))))",
        `Unsat );
    ]
  in
  List.iter inductive ~f:(fun (name, goal, expected) ->
      let v, r, c = counted post (problem sum_def goal) in
      check
        (sprintf "post: %s (%s), encoded after preprocessing only (%d, %d)" name
           (str_of v) r c)
        (Stdlib.( = ) v expected && r = 0
        && (Stdlib.( = ) expected `Unsat || c >= 1)));
  (* after elimination: either entry point may encode (the problem may still
     be in formula form there), never the read-time one before elimination;
     an unknown-free clause that is simply invalid is refuted by the sweep
     before the hook, so nothing is encoded for it *)
  let v, r, c = counted post_elim eliminated in
  check
    (sprintf
       "post+elim: eliminated unknown, encoded after elimination (%s, %d, %d)"
       (str_of v) r c)
    (Stdlib.( = ) v `Sat && r + c >= 1);
  List.iter inductive ~f:(fun (name, goal, expected) ->
      let v, r, c = counted post_elim (problem sum_def goal) in
      check
        (sprintf "post+elim: %s (%s), encoded only when true (%d, %d)" name
           (str_of v) r c)
        (Stdlib.( = ) v expected
        && if Stdlib.( = ) expected `Unsat then r + c = 0 else r + c >= 1));
  (* an unknown-free clause left by elimination that is invalid (false at
     [k = 0]) and applies a recursive function under a quantifier: the plain
     sweep before the encoding cannot read Z3's [sat] about it, and once
     encoded the loop's validator cannot either; with
     [refute_first] the zero-unknown verdict
     refutes it, in either placement (the encoding computed beside it is
     discarded, so the counters may move).  The unknown-free control of each
     placement keeps its verdict and is encoded (its clause is not refuted,
     so the encoding goes on) *)
  let quantified_invalid =
    problem
      (sum_def ^ "\n" ^ add2_def ^ "\n(declare-fun p (Int Int) Bool)")
      "(assert (forall ((x Int) (k Int)) (=> (and (>= x 0) (>= k 0)) (p x k))))\n\
       (assert (forall ((x Int) (k Int)) (=> (p x k) (or (> (sum x k) 0) \
       (exists ((q Int)) (and (< q k) (>= (add2 q k) 100)))))))"
  in
  List.iter
    [ ("post", refuting post); ("post+elim", refuting post_elim) ]
    ~f:(fun (arm, settings) ->
      let v, r, c = counted settings quantified_invalid in
      check
        (sprintf
           "%s, refute first: invalid quantified clause refuted (%s, %d, %d)"
           arm (str_of v) r c)
        (Stdlib.( = ) v `Unsat);
      let v, r, c = counted settings eliminated in
      check
        (sprintf
           "%s, refute first: valid clause still encoded and sat (%s, %d, %d)"
           arm (str_of v) r c)
        (Stdlib.( = ) v `Sat && r + c >= 1));
  List.iter
    [ ("post", post); ("post+dynamic", post_dyn); ("post+elim", post_elim) ]
    ~f:(fun (arm, settings) ->
      List.iter cases ~f:(fun (name, goal, expected) ->
          let text = problem (sum_def ^ "\n" ^ add2_def) goal in
          let v, r, _ = counted settings text in
          check
            (sprintf "verdict %s: %s (%s)" arm name (str_of v))
            (Stdlib.( = ) v expected && r = 0)))

let unknown_result =
  Ok
    ( PCSP.Problem.Unknown,
      {
        PCSatCommon.State.num_cegis_iters = 0;
        unsat_witness = None;
        kind_certificates = Map.Poly.empty;
      } )

let sat_result =
  Ok
    ( PCSP.Problem.Sat Map.Poly.empty,
      {
        PCSatCommon.State.num_cegis_iters = 0;
        unsat_witness = None;
        kind_certificates = Map.Poly.empty;
      } )

let dynamic_tests () =
  with_file mixed @@ fun file ->
  let p = clause_form (parse file) in
  let encodable =
    PCSP.RecFunGraph.encodable_clauses (PCSP.Problem.params_of p) (clauses p)
  in
  let with_p = Set.filter encodable ~f:(mentions_unknown p) in
  let target = Set.min_elt_exn with_p in
  (* the stand-in: on its first call reports [target] and answers
     [unknown]; afterwards answers [sat]; records every problem it is given *)
  let stand_in ~report ~first =
    let seen = ref [] in
    let f q =
      seen := q :: !seen;
      if List.length !seen = 1 then (
        PCSatCommon.RecFunDynamic.note_undecided report;
        first)
      else sat_result
    in
    (seen, f)
  in
  let r0 = Atomic.get PCSatCommon.RecFunDynamic.restarts in
  let seen, f = stand_in ~report:target ~first:unknown_result in
  let r = PCSatCommon.RecFunDynamic.solve ~solve:f ~candidates:(clauses p) p in
  check "dynamic: a reported candidate gives one restart and its answer"
    (Atomic.get PCSatCommon.RecFunDynamic.restarts - r0 = 1
    && List.length !seen = 2
    && match r with Ok (PCSP.Problem.Sat _, _) -> true | _ -> false);
  (match !seen with
  | [ q; _ ] ->
      check "dynamic: the restarted problem has the reported clause encoded"
        ((not (Set.mem (clauses q) target))
        && Set.length (clauses q) = Set.length (clauses p) + 2);
      check "dynamic: every other clause is kept as the same value"
        (Set.for_all (clauses p) ~f:(fun cl ->
             Stdlib.compare cl target = 0 || Set.mem (clauses q) cl));
      check "dynamic: the function environment is kept whole" (in_fenv "sum" q)
  | _ -> check "dynamic: two problems solved" false);
  (* a report of a clause outside the candidates restarts nothing *)
  let seen, f = stand_in ~report:target ~first:unknown_result in
  let r =
    PCSatCommon.RecFunDynamic.solve ~solve:f
      ~candidates:(Set.remove (clauses p) target)
      p
  in
  check "dynamic: a clause that is not a candidate is never encoded"
    (List.length !seen = 1
    && match r with Ok (PCSP.Problem.Unknown, _) -> true | _ -> false);
  (* a [sat] with a report pending is the answer *)
  let seen, f = stand_in ~report:target ~first:sat_result in
  let r = PCSatCommon.RecFunDynamic.solve ~solve:f ~candidates:(clauses p) p in
  check "dynamic: a sat with a report pending is returned as it is"
    (List.length !seen = 1
    && match r with Ok (PCSP.Problem.Sat _, _) -> true | _ -> false);
  (* nested and parallel solves must not observe one another's registry *)
  let state_a = PCSatCommon.RecFunDynamic.create () in
  let state_b = PCSatCommon.RecFunDynamic.create () in
  Atomic.set state_a.encodable (Set.Poly.singleton target);
  Atomic.set state_b.encodable Set.Poly.empty;
  PCSatCommon.RecFunDynamic.with_state state_a (fun () ->
      PCSatCommon.RecFunDynamic.note_undecided target;
      check "dynamic: the armed state records its own report"
        (PCSatCommon.RecFunDynamic.has_pending ());
      PCSatCommon.RecFunDynamic.with_state state_b (fun () ->
          PCSatCommon.RecFunDynamic.note_undecided target;
          check "dynamic: a nested state cannot see the enclosing report"
            (not (PCSatCommon.RecFunDynamic.has_pending ())));
      check "dynamic: leaving a nested state restores the enclosing report"
        (PCSatCommon.RecFunDynamic.has_pending ()));
  PCSatCommon.RecFunDynamic.note_undecided target;
  check "dynamic: nothing pending once a solve returns"
    (not (PCSatCommon.RecFunDynamic.has_pending ()))

let () =
  clause_tests ();
  dynamic_tests ();
  solver_tests ();
  printf "rec_fun_graph_post: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
