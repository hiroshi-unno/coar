(* Does [fresh_context_quantified_queries] (validator) ask a quantified
 * counterexample query in a context of its own, with the same answers, and
 * leave the clean context pool clean?
 *
 * With the switch, a counterexample query that holds a quantifier and is
 * asked in this process goes to [Z3interface.check_sat ~fresh_solver:true] in
 * negation normal form instead of the pooled context every other query shares
 * (a reset clean context when [clean_reset_pool] is on).
 *
 * Checks, in one process:
 * - questions: eight quantified satisfiability questions (sequences, arrays,
 *   integers, the incremental canary's goal) asked in the pooled context after
 *   earlier pooled questions, and in a context of their own on the negation
 *   normal form: no question answered [sat] one way and [unsat] the other
 *   (each side's decided count printed);
 * - the validator on three problems (a valid one over sequences, one with a
 *   refutable clause, one with a quantified integer clause), switch off and
 *   on, two rounds each: the same number of counterexamples per round and the
 *   same clauses refuted; off routes nothing (a fresh retry after a pooled
 *   [unknown] is the process-wide default's, not the switch's), on asks the
 *   quantified questions in a context of their own and the quantifier-free
 *   ones in the pool; the solvers the fresh asks used are never the pooled
 *   ones;
 * - with the clean pool on: the fresh asks are served by it (hits), and every
 *   context waiting in it holds no assertion, no scope and no recursive
 *   function.
 * Prints one line per check and exits 1 on any failure.
 *
 * Build and run from the repository root with
 *   dune build test/fresh_context_quantified.exe && ./_build/default/test/fresh_context_quantified.exe *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-62s %s  %s\n%!" name (if ok then "ok" else "FAIL") detail;
  if not ok then incr failures

let parse_formula text =
  let file = Filename_unix.temp_file "fresh_context_quantified" ".smt2" in
  Out_channel.write_all file ~data:text;
  let phi = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Core_unix.unlink file;
  phi

let parse_problem text =
  let file = Filename_unix.temp_file "fresh_context_quantified" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

type outcome = Sat | Unsat | Undecided

let outcome_of = function
  | `Sat _ -> Sat
  | `Unsat -> Unsat
  | `Unknown _ | `Timeout -> Undecided

let str_of_outcome = function
  | Sat -> "sat"
  | Unsat -> "unsat"
  | Undecided -> "undecided"

let questions =
  [
    (* a non-negative sequence whose first element is negative *)
    "(declare-const s (Seq Int)) (assert (forall ((i Int)) (=> (and (<= 0 i) \
     (< i (seq.len s))) (>= (seq.nth s i) 0)))) (assert (> (seq.len s) 0)) \
     (assert (< (seq.nth s 0) 0))";
    (* the same with the empty sequence allowed: satisfiable *)
    "(declare-const s (Seq Int)) (assert (forall ((i Int)) (=> (and (<= 0 i) \
     (< i (seq.len s))) (>= (seq.nth s i) 0)))) (assert (= (seq.len s) 0))";
    (* a concatenation of two non-negative sequences holding a negative *)
    "(declare-const s (Seq Int)) (declare-const t (Seq Int)) (assert (forall \
     ((i Int)) (=> (and (<= 0 i) (< i (seq.len s))) (>= (seq.nth s i) 0)))) \
     (assert (forall ((i Int)) (=> (and (<= 0 i) (< i (seq.len t))) (>= \
     (seq.nth t i) 0)))) (assert (exists ((k Int)) (and (<= 0 k) (< k (seq.len \
     (seq.++ s t))) (< (seq.nth (seq.++ s t) k) 0))))";
    "(assert (forall ((x Int)) (exists ((y Int)) (> y x))))";
    "(declare-const c Int) (assert (forall ((x Int)) (> x c)))";
    "(declare-const a (Array Int Int)) (assert (forall ((i Int)) (= (select a \
     i) 0))) (assert (= (select a 3) 1))";
    "(declare-const a (Array Int Int)) (assert (forall ((i Int)) (=> (> i 0) \
     (= (select a i) i)))) (assert (= (select a 0) 5))";
  ]

let canary = "benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2"
let timeout = Some 5000

(* the questions asked both ways *)
let compare_questions () =
  (* earlier pooled questions, one in a scope, so that the pooled context is
     in the state a run leaves it in *)
  List.iter
    [
      "(declare-const u Int) (declare-const v Int) (assert (> u (+ v 3))) \
       (assert (< u 10))";
      "(declare-fun g (Int) Int) (assert (forall ((x Int)) (>= (g x) x))) \
       (assert (< (g 3) 5))";
    ]
    ~f:(fun t ->
      ignore (Z.check_sat ~timeout ~id:None Map.Poly.empty [ parse_formula t ]));
  let phis =
    List.map questions ~f:parse_formula
    @ [ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true canary ]
  in
  let both =
    List.map phis ~f:(fun phi ->
        let pooled =
          outcome_of (Z.check_sat ~timeout ~id:None Map.Poly.empty [ phi ])
        in
        let fresh =
          outcome_of
            (Z.check_sat ~timeout ~fresh_solver:true ~id:None Map.Poly.empty
               [ Formula.nnf_of phi ])
        in
        (pooled, fresh))
  in
  let contradicts =
    List.count both ~f:(function
      | Sat, Unsat | Unsat, Sat -> true
      | _ -> false)
  in
  let decided f = List.count both ~f:(fun p -> Poly.(f p <> Undecided)) in
  check "questions: no answer contradicted between pooled and fresh"
    (contradicts = 0)
    (sprintf "%d questions, decided pooled %d, fresh %d; %s"
       (List.length both) (decided fst) (decided snd)
       (String.concat ~sep:" "
          (List.map both ~f:(fun (p, f) ->
               str_of_outcome p ^ "/" ^ str_of_outcome f))))

let valid_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(assert (P (as seq.empty (Seq Int))))
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((w Int)) (>= (+ w 1) w)) (>= x 0)) (P (seq.++ s (seq.unit x))))))
(check-sat)
|}

let mixed_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((w Int)) (>= (+ w 1) w))) (P (seq.++ s (seq.unit x))))))
(assert (forall ((y Int)) (=> (Q y) (> y 0))))
(check-sat)
|}

(* an integer clause whose question is quantified through the candidate of
   [P] only where [P] is applied; the refutable one is the second *)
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

let config ~fresh =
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
         fresh_context_quantified = fresh;
         unreturnable = Validation.Validator.Config.QuestionsSwitch.unreturnable_of ~fork:(false) ~quantified:(Validation.Validator.Config.QuestionsSwitch.fork_quantified_queries c) ~kill_ms:(Validation.Validator.Config.QuestionsSwitch.fork_unreturnable_kill_ms c);
       });
    (* every question asked in this process, so that the switch decides
       where *)
  }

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

(* solvers the checks were made in, each tagged by whether it was an ask in
   a context of its own *)
let seen_solvers : (bool * Z3.Solver.solver) list ref = ref []

(* per round: the number of counterexamples, the clauses refuted (printed
   sorted), and the fresh asks made *)
let run ~fresh ~rounds pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~fresh
      end)
      (struct
        let problem = pcsp
      end)
  in
  (* a check is a fresh ask when [check_sat_fresh] counted an attempt since
     the previous check (it counts before asking) *)
  let last = ref (Atomic.get Z.fresh_retry_attempted) in
  (Z.query_solver_hook :=
     fun _ solver ->
       let now = Atomic.get Z.fresh_retry_attempted in
       seen_solvers := (now <> !last, solver) :: !seen_solvers;
       last := now);
  let cand = candidate pcsp in
  let fenv = PCSP.Problem.fenv_of pcsp in
  let clauses = PCSP.Problem.clauses_of pcsp in
  let outs =
    List.rev
    @@ List.fold (List.range 0 rounds) ~init:[] ~f:(fun acc _ ->
           let f0 = !V.fresh_context_asked in
           let cexs = V.find_all_counterexamples clauses fenv cand in
           let n = Set.length cexs in
           let refuted =
             Set.to_list cexs
             |> List.map ~f:(fun (ex, _) ->
                    (* the atoms of the example, not its values: which clause
                       was refuted, not by which model *)
                    ExClause.pvs_of ex |> Set.to_list
                    |> List.map ~f:Ident.name_of_pvar
                    |> String.concat ~sep:",")
             |> List.sort ~compare:String.compare
           in
           (n, refuted, !V.fresh_context_asked - f0) :: acc)
  in
  Z.query_solver_hook := (fun _ _ -> ());
  outs

let str_of_round (n, refuted, f) =
  sprintf "%d cex [%s] fresh %d" n (String.concat ~sep:" " refuted) f

(* [has_qf]: the problem has a clause whose question is quantifier-free,
   which must stay in the pool *)
let compare_validator ?(has_qf = false) name text =
  let pcsp = parse_problem text in
  seen_solvers := [];
  let off = run ~fresh:false ~rounds:2 pcsp in
  let off_solvers = !seen_solvers in
  seen_solvers := [];
  let on = run ~fresh:true ~rounds:2 pcsp in
  let on_solvers = !seen_solvers in
  check
    (sprintf "%s: same counterexamples per round, off and on" name)
    (List.equal
       (fun (n, r, _) (n', r', _) -> n = n' && List.equal String.equal r r')
       off on)
    (sprintf "off %s | on %s"
       (String.concat ~sep:"; " (List.map off ~f:str_of_round))
       (String.concat ~sep:"; " (List.map on ~f:str_of_round)));
  check
    (sprintf "%s: off asks nothing in a context of its own" name)
    (List.for_all off ~f:(fun (_, _, f) -> f = 0))
    (sprintf "%d checks" (List.length off_solvers));
  let fresh_asks = List.sum (module Int) on ~f:(fun (_, _, f) -> f) in
  let pooled_on = List.filter on_solvers ~f:(fun (f, _) -> not f) in
  let fresh_on = List.filter on_solvers ~f:fst in
  check
    (sprintf "%s: on routes the quantified questions" name)
    (fresh_asks > 0
    && List.length fresh_on > 0
    && ((not has_qf) || not (List.is_empty pooled_on)))
    (sprintf "%d fresh asks, %d fresh checks, %d pooled checks" fresh_asks
       (List.length fresh_on) (List.length pooled_on));
  check
    (sprintf "%s: a fresh ask never uses a pooled solver" name)
    (not
       (List.exists fresh_on ~f:(fun (_, s) ->
            List.exists
              (pooled_on @ List.filter off_solvers ~f:(fun (f, _) -> not f))
              ~f:(fun (_, s') ->
                phys_equal s s'))))
    "";
  fresh_asks

let () =
  printf "Z3 version: %s\n%!" Z3.Version.to_string;
  compare_questions ();
  let fresh_valid = compare_validator "valid" valid_problem in
  ignore (compare_validator ~has_qf:true "mixed" mixed_problem : int);
  ignore (compare_validator ~has_qf:true "int" int_problem : int);
  (* the clean pool *)
  Z.set_clean_reset_pool true;
  let h0 = Atomic.get Z.clean_pool_hits in
  ignore (compare_validator "valid, clean pool" valid_problem : int);
  let h1 = Atomic.get Z.clean_pool_hits in
  check "clean pool: serves the fresh asks"
    (h1 - h0 >= fresh_valid - 1)
    (sprintf "%d hits for %d asks per run; %s" (h1 - h0) fresh_valid
       (Z.clean_pool_report ()));
  let waiting =
    Hashtbl.data Z.clean_pool |> List.concat
  in
  check "clean pool: every waiting context is clean"
    ((not (List.is_empty waiting))
    && List.for_all waiting ~f:(fun (inst : Z.instance) ->
           List.is_empty (Z3.Solver.get_assertions inst.solver)
           && Z3.Solver.get_num_scopes inst.solver = 0
           && Map.Poly.is_empty inst.fenv))
    (sprintf "%d contexts waiting" (List.length waiting));
  printf "%s\n" (if !failures = 0 then "OK" else sprintf "FAILED: %d" !failures);
  if !failures > 0 then exit 1
