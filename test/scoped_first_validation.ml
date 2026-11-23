(* Does [scoped_first_quantified_validation] (validator) only change the order
 * of the asks of a quantified counterexample query?
 *
 * With the switch, a quantified question asked in this process is first asked
 * inside a scope of the pooled solver under a short budget
 * ([Z3interface.check_sat_scoped_first]); only its [unsat] or its [sat] is
 * read, and anything else leaves the question to the unscoped ask made
 * without the switch.
 *
 * Checks, in one process:
 * - [forall x. exists y. y > x], answered sat outside a scope and not inside
 *   one: with the switch the answer is the one without it, given by the
 *   unscoped ask after the scoped one fell through;
 * - a question the scoped ask decides (a non-negative sequence whose first
 *   element is negative, unsat): proved by the first ask, the unscoped ask
 *   never made;
 * - seven quantified questions, valid and invalid: no answer with the switch
 *   contradicts the answer without it (an invalid clause is never proved),
 *   and a satisfiable question is never answered unsat;
 * - switch off, or a quantifier-free question: the unscoped ask made exactly
 *   once and no scoped ask;
 * - the pooled solver the scoped ask used holds no scope and no assertion
 *   afterwards;
 * - the validator on two problems, switch off and on: the same
 *   counterexamples, no scoped ask off and some on.
 * With SMT-LIB files as arguments (each a satisfiability question, e.g. a
 * dumped validation query), also prints each one's scoped and unscoped
 * answers and times; those lines assert nothing.
 * Prints one line per check and exits 1 on any failure.
 *
 * Build and run from the repository root with
 *   dune build test/scoped_first_validation.exe && ./_build/default/test/scoped_first_validation.exe *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-62s %s  %s\n%!" name (if ok then "ok" else "FAIL") detail;
  if not ok then incr failures

let parse_formula_file file =
  SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let parse_formula text =
  let file = Filename_unix.temp_file "scoped_first_validation" ".smt2" in
  Out_channel.write_all file ~data:text;
  let phi = parse_formula_file file in
  Core_unix.unlink file;
  phi

let parse_problem text =
  let file = Filename_unix.temp_file "scoped_first_validation" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let str_of = function
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | `Timeout -> "timeout"
  | `Unknown _ -> "unknown"

let timeout = Some 5000

let unscoped phi = Z.check_sat ~timeout ~id:None Map.Poly.empty [ phi ]

(* the combinator with a counted unscoped ask *)
let scoped_first ~enabled phi =
  let asks = ref 0 and scoped = ref None in
  let res, path =
    Z.check_sat_scoped_first
      ~on_scoped:(fun r -> scoped := Some (str_of r))
      ~enabled ~scoped_ms:1000 ~timeout ~id:None Map.Poly.empty [ phi ]
      ~ask:(fun () ->
        incr asks;
        unscoped phi)
  in
  (res, path, !asks, !scoped)

let str_of_path = function
  | `Not_asked -> "not-asked"
  | `Scoped -> "scoped"
  | `Fell_through -> "fell-through"

let forall_exists = "(assert (forall ((x Int)) (exists ((y Int)) (> y x))))"

let seq_unsat =
  "(declare-const s (Seq Int)) (assert (forall ((i Int)) (=> (and (<= 0 i) \
   (< i (seq.len s))) (>= (seq.nth s i) 0)))) (assert (> (seq.len s) 0)) \
   (assert (< (seq.nth s 0) 0))"

let questions =
  [
    seq_unsat;
    (* the same with the empty sequence allowed: satisfiable *)
    "(declare-const s (Seq Int)) (assert (forall ((i Int)) (=> (and (<= 0 i) \
     (< i (seq.len s))) (>= (seq.nth s i) 0)))) (assert (= (seq.len s) 0))";
    (* a concatenation of two non-negative sequences holding a negative *)
    "(declare-const s (Seq Int)) (declare-const t (Seq Int)) (assert (forall \
     ((i Int)) (=> (and (<= 0 i) (< i (seq.len s))) (>= (seq.nth s i) 0)))) \
     (assert (forall ((i Int)) (=> (and (<= 0 i) (< i (seq.len t))) (>= \
     (seq.nth t i) 0)))) (assert (exists ((k Int)) (and (<= 0 k) (< k (seq.len \
     (seq.++ s t))) (< (seq.nth (seq.++ s t) k) 0))))";
    forall_exists;
    "(declare-const c Int) (assert (forall ((x Int)) (> x c)))";
    "(declare-const a (Array Int Int)) (assert (forall ((i Int)) (= (select a \
     i) 0))) (assert (= (select a 3) 1))";
    "(declare-const a (Array Int Int)) (assert (forall ((i Int)) (=> (> i 0) \
     (= (select a i) i)))) (assert (= (select a 0) 5))";
  ]

(* known satisfiable questions: an answer [unsat] to one would prove an
   invalid clause *)
let satisfiable = [ 1; 3; 6 ]

let combinator_checks () =
  (* earlier pooled questions, one in a scope, so that the pooled context is
     in the state a run leaves it in *)
  List.iter
    [
      "(declare-const u Int) (declare-const v Int) (assert (> u (+ v 3))) \
       (assert (< u 10))";
      "(declare-fun g (Int) Int) (assert (forall ((x Int)) (>= (g x) x))) \
       (assert (< (g 3) 5))";
    ]
    ~f:(fun t -> ignore (unscoped (parse_formula t)));
  (* the forall-exists question *)
  let phi = parse_formula forall_exists in
  let off = unscoped phi in
  let res, path, asks, scoped = scoped_first ~enabled:true phi in
  check "forall-exists: answered as without the switch, after falling through"
    (String.equal (str_of res) (str_of off)
    && Poly.(path = `Fell_through)
    && asks = 1)
    (sprintf "off %s, on %s (%s, scoped %s)" (str_of off) (str_of res)
       (str_of_path path)
       (Option.value scoped ~default:"-"));
  (* a question the scoped ask proves; the pooled solver it used is clean
     afterwards *)
  let used = ref [] in
  (Z.query_solver_hook := fun _ solver -> used := solver :: !used);
  let res, path, asks, scoped = scoped_first ~enabled:true (parse_formula seq_unsat) in
  Z.query_solver_hook := (fun _ _ -> ());
  check "scoped-decidable: proved by the first ask"
    (Poly.(path = `Scoped) && asks = 0 && String.equal (str_of res) "unsat")
    (sprintf "%s (%s, scoped %s, %d unscoped asks)" (str_of res)
       (str_of_path path)
       (Option.value scoped ~default:"-")
       asks);
  check "scoped-decidable: the pooled solver left with no scope, no assertion"
    ((not (List.is_empty !used))
    && List.for_all !used ~f:(fun s ->
           Z3.Solver.get_num_scopes s = 0
           && List.is_empty (Z3.Solver.get_assertions s)))
    (sprintf "%d solvers" (List.length !used));
  (* every question, both ways *)
  let rows =
    List.mapi questions ~f:(fun i t ->
        let phi = parse_formula t in
        let off = unscoped phi in
        let res, path, _, scoped = scoped_first ~enabled:true phi in
        (i, off, res, path, scoped))
  in
  let contradicts =
    List.count rows ~f:(fun (_, off, on, _, _) ->
        match (off, on) with
        | `Sat _, `Unsat | `Unsat, `Sat _ -> true
        | _ -> false)
  in
  let wrong_unsat =
    List.count rows ~f:(fun (i, _, on, _, _) ->
        List.mem satisfiable i ~equal:Int.equal
        && String.equal (str_of on) "unsat")
  in
  check "questions: no answer contradicts the switch-off answer"
    (contradicts = 0 && wrong_unsat = 0)
    (String.concat ~sep:" "
       (List.map rows ~f:(fun (i, off, on, path, scoped) ->
            sprintf "q%d:%s/%s(%s,%s)" i (str_of off) (str_of on)
              (str_of_path path)
              (Option.value scoped ~default:"-"))));
  (* switch off, and a quantifier-free question *)
  let a0 = Atomic.get Z.scoped_first_asked in
  let _, path_off, asks_off, scoped_off =
    scoped_first ~enabled:false (parse_formula seq_unsat)
  in
  let _, path_qf, asks_qf, scoped_qf =
    scoped_first ~enabled:true
      (parse_formula
         "(declare-const u Int) (assert (> u 3)) (assert (< u 2))")
  in
  check "switch off / quantifier-free: one unscoped ask, no scoped ask"
    (Poly.(path_off = `Not_asked)
    && asks_off = 1 && Option.is_none scoped_off
    && Poly.(path_qf = `Not_asked)
    && asks_qf = 1 && Option.is_none scoped_qf
    && Atomic.get Z.scoped_first_asked = a0)
    (sprintf "off %s/%d, qf %s/%d" (str_of_path path_off) asks_off
       (str_of_path path_qf) asks_qf)

let valid_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(assert (P (as seq.empty (Seq Int))))
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((w Int)) (>= (+ w 1) w)) (>= x 0)) (P (seq.++ s (seq.unit x))))))
(check-sat)
|}

let int_problem =
  {|(set-logic HORN)
(declare-fun Q (Int) Bool)
(assert (forall ((y Int)) (=> (> y 3) (Q y))))
(assert (forall ((y Int) (z Int)) (=> (and (Q y) (forall ((w Int)) (>= (+ w 1) w)) (= z (+ y 1))) (Q z))))
(assert (forall ((y Int)) (=> (Q y) (> y 2))))
(check-sat)
|}

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* candidate: P s := len s >= 0 /\ forall i. 0 <= i < len s => s[i] >= 0,
   Q y := y >= 0 *)
let candidate pcsp =
  let s = Ident.Tvar "s" and y = Ident.Tvar "y" and i = Ident.Tvar "i" in
  let sq = T_seq.SSeq T_int.SInt in
  let sv = Term.mk_var s sq and iv = Term.mk_var i T_int.SInt in
  let p =
    Formula.mk_and
      (Formula.mk_atom
         (T_int.mk_geq (T_seq.mk_len T_int.SInt sv) (T_int.zero ())))
    @@ Formula.forall
         [ (i, T_int.SInt) ]
         (Formula.or_of
            [
              Formula.mk_atom (T_int.mk_lt iv (T_int.zero ()));
              Formula.mk_atom (T_int.mk_geq iv (T_seq.mk_len T_int.SInt sv));
              Formula.mk_atom
                (T_int.mk_geq (T_seq.mk_nth T_int.SInt sv iv) (T_int.zero ()));
            ])
  in
  let q =
    Formula.mk_atom (T_int.mk_geq (Term.mk_var y T_int.SInt) (T_int.zero ()))
  in
  let senv = PCSP.Problem.senv_of pcsp in
  let binds =
    List.filter_map
      [ ("P", ([ (s, sq) ], p)); ("Q", ([ (y, T_int.SInt) ], q)) ]
      ~f:(fun (n, b) ->
        if Map.Poly.mem senv (Ident.Tvar n) then Some (Ident.Pvar n, b)
        else None)
  in
  CandSol.of_old (Map.Poly.empty, Set.Poly.of_list binds)

(* the clauses refuted, by the unknowns of their examples, sorted *)
let run ~on pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config =
          {
            (nce ()) with
            Validation.Validator.Config.questions =
              (let c = nce () in
               let q = c.Validation.Validator.Config.questions in
               {
                 q with
                 timeout_ms = None;
                 quantified_timeout_ms = Some 5000;
                 clause_check =
                   {
                     q.clause_check with
                     seq_axiom_fallback = Validation.Validator.Config.No_fallback;
                   };
                 unreturnable = Validation.Validator.Config.QuestionsSwitch.unreturnable_of ~fork:(false) ~quantified:(Validation.Validator.Config.QuestionsSwitch.fork_quantified_queries c) ~kill_ms:(Validation.Validator.Config.QuestionsSwitch.fork_unreturnable_kill_ms c);
                 scoped_first = Validation.Validator.Config.QuestionsSwitch.scoped_first_of ~on:(on) ~budget_ms:(Validation.Validator.Config.QuestionsSwitch.scoped_first_quantified_validation_ms c);
               });
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  let cexs =
    V.find_all_counterexamples (PCSP.Problem.clauses_of pcsp)
      (PCSP.Problem.fenv_of pcsp) (candidate pcsp)
  in
  Set.to_list cexs
  |> List.map ~f:(fun (ex, _) ->
         ExClause.pvs_of ex |> Set.to_list
         |> List.map ~f:Ident.name_of_pvar
         |> String.concat ~sep:",")
  |> List.sort ~compare:String.compare

let validator_checks () =
  List.iter [ ("valid", valid_problem); ("int", int_problem) ]
    ~f:(fun (name, text) ->
      let pcsp = parse_problem text in
      let a0 = Atomic.get Z.scoped_first_asked in
      let off = run ~on:false pcsp in
      let a1 = Atomic.get Z.scoped_first_asked in
      let on = run ~on:true pcsp in
      let a2 = Atomic.get Z.scoped_first_asked in
      check
        (sprintf "validator %s: same counterexamples off and on" name)
        (List.equal String.equal off on && a1 = a0 && a2 > a1)
        (sprintf "off [%s] on [%s], scoped asks off %d on %d"
           (String.concat ~sep:" " off) (String.concat ~sep:" " on) (a1 - a0)
           (a2 - a1)))

(* diagnostic: each file's scoped and unscoped answers *)
let file_rows files =
  List.iter files ~f:(fun file ->
      match parse_formula_file file with
      | exception e ->
          printf "FILE %s parse-error %s\n%!" file
            (String.prefix (Exn.to_string e) 80)
      | phi -> (
          let phi = Formula.elim_let phi in
          let time f =
            let t0 = Core_unix.gettimeofday () in
            let r = f () in
            (r, Core_unix.gettimeofday () -. t0)
          in
          try
            let s, ts =
              time (fun () ->
                  Z.check_sat_without_retry ~scoped:true ~timeout ~id:None
                    Map.Poly.empty [ phi ])
            in
            let u, tu = time (fun () -> unscoped phi) in
            printf "FILE %s scoped %s %.2fs unscoped %s %.2fs\n%!" file
              (str_of s) ts (str_of u) tu
          with e ->
            printf "FILE %s raised %s\n%!" file
              (String.prefix (Exn.to_string e) 80)))

let () =
  printf "Z3 version: %s\n%!" Z3.Version.to_string;
  combinator_checks ();
  validator_checks ();
  file_rows (List.tl_exn (Array.to_list (Sys.get_argv ())));
  printf "%s\n" (if !failures = 0 then "OK" else sprintf "FAILED: %d" !failures);
  if !failures > 0 then exit 1
