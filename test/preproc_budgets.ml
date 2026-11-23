(* Budgets of two optional preprocessing passes: does each return either its
 * full result or the problem as if the pass were off, and never anything in
 * between?
 *
 * The argument-sharing pass ([share_determined_pvar_args]): over a loop whose
 * unknown P(x, y) has y a copy of x in every clause, the pass drops one
 * argument.  The fact clause fixes x by two inequalities rather than an
 * equation, so the candidate y = x there is not proved by rewriting
 * ([argument_reduction.share_determined.syntactic_first]) and the pass must ask a solver: an
 * input every candidate of which the syntax proves asks nothing, and its
 * budget is then never charged.  With [argument_reduction.share_determined.budget_ms
 * = Some 0] the budget is spent before the first question, so the pass must
 * return the problem unchanged (P keeps two arguments); with a large budget, or with the
 * sequence-axiom fallback capped at 0 (the problem has no sequence, so the
 * fallback is never asked), the result must be the unbudgeted one.
 *
 * The finite instantiation of a quantified sort ([finite_forall_sorts]): over
 *
 *   forall x : T.  X x
 *   forall x y : T.  X x /\ X y => x = y
 *
 * with X kept from elimination, size 1 is satisfiable and size 2 refutes the
 * system, so the default ladder returns the problem [false].  A size guard
 * smaller than the problem ([finite_forall_sorts.max_instance_size = Some 0])
 * must decline every size and leave the problem as it was; a guard larger
 * than both sizes must not change the result.  With the construction charged
 * to the query's budget ([finite_forall_sorts.charge_construction]) and a
 * budget of 0 ms, every size is past its budget before its instance is
 * built, so nothing is refuted (no nested solver is passed, so a size answered
 * [Timeout] is undecided); with the default 2000 ms the refutation is found
 * as without the switch.
 *
 * Run from the repository root:
 *   dune build test/preproc_budgets.exe && ./_build/default/test/preproc_budgets.exe *)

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
  let file = Filename_unix.temp_file "preproc_budgets" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  pcsp

let base_config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let preprocess ?(bpvs = Set.Poly.empty) cfg pcsp =
  let (module P) = Preprocessing.Preprocessor.make cfg in
  snd
    (P.preprocess
       ~purpose:(Preprocessing.Preprocessor.Purpose.Decide bpvs)
       ~normalize_params:true pcsp)

(* the arities of the unknowns left *)
let arities pcsp =
  List.map (Map.Poly.data (PCSP.Problem.senv_of pcsp)) ~f:(fun s ->
      List.length (Logic.Sort.args_of s))

let refuted pcsp =
  Formula.is_false (Evaluator.simplify (PCSP.Problem.old_formula_of pcsp))

let ints l = String.concat ~sep:"," (List.map l ~f:string_of_int)

(* ---- the argument-sharing pass ---- *)

let loop =
  {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (<= x 0) (>= x 0) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 10)) (P (+ x 1) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (> x 10)) false)))
(check-sat)
|}

let () =
  let open Preprocessing.Preprocessor.Config in
  let base = base_config () in
  (* the sharing pass on with the base's parameters, or its defaults when the
     base has it off; argument reduction off *)
  let cfg =
    {
      base with
      argument_reduction =
        {
          base.argument_reduction with
          share_determined =
            (match base.argument_reduction.share_determined with
            | No_share_determined ->
                Common.Util.config_default share_determined_of_yojson
                  {|["Share_determined", {}]|}
            | s -> s);
          reduce = No_arg_reduction;
        };
    }
  in
  (* [cfg] with the sharing pass's budget and fallback cap set *)
  let budgeted ?seq_axiom_fallback_ms budget_ms =
    match cfg.argument_reduction.share_determined with
    | Share_determined s ->
        {
          cfg with
          argument_reduction =
            {
              cfg.argument_reduction with
              share_determined =
                Share_determined
                  {
                    s with
                    budget_ms;
                    seq_axiom_fallback_ms =
                      Option.first_some seq_axiom_fallback_ms
                        s.seq_axiom_fallback_ms;
                  };
            };
        }
    | No_share_determined -> assert false
  in
  let run cfg = arities (preprocess cfg (parse loop)) in
  let unbudgeted = run cfg in
  let off =
    run
      {
        cfg with
        argument_reduction =
          { cfg.argument_reduction with share_determined = No_share_determined };
      }
  in
  printf "  (arities: unbudgeted %s, pass off %s)\n" (ints unbudgeted) (ints off);
  check "share: unbudgeted, the copied argument is dropped"
    (List.equal Int.equal unbudgeted [ 1 ]);
  check "share: off, both arguments are kept" (List.equal Int.equal off [ 2 ]);
  check "share: a spent budget returns the problem as the pass off does"
    (List.equal Int.equal
       (run (budgeted (Some 0)))
       off);
  check "share: a large budget gives the unbudgeted result"
    (List.equal Int.equal
       (run (budgeted (Some 600_000)))
       unbudgeted);
  check "share: a fallback cap of 0 changes nothing without sequences"
    (List.equal Int.equal
       (run (budgeted ~seq_axiom_fallback_ms:0 (Some 600_000)))
       unbudgeted)

(* ---- the finite instantiation of a quantified sort ---- *)

let pigeon =
  "(set-logic DQHORN)\n\
   (declare-forall-sort T)\n\
   (declare-fun X (T) Bool)\n\
   (assert (forall ((x T)) (X x)))\n\
   (assert (forall ((x T) (y T)) (=> (and (X x) (X y)) (= x y))))\n\
   (check-sat)\n"

let () =
  let open Preprocessing.Preprocessor.Config in
  (* the unfolding refutation is a default and refutes this input on its
     own; it is turned off so that the finite instantiation is what decides *)
  let cfg =
    let base = base_config () in
    {
      base with
      finite_forall_sorts =
        (match base.finite_forall_sorts with
        | No_finite_instances ->
            Common.Util.config_default finite_forall_sorts_of_yojson
              {|["Instantiate", {}]|}
        | f -> f);
      refute_by_unfolding = No_unfolding;
    }
  in
  let run cfg =
    let p = parse pigeon in
    refuted (preprocess ~bpvs:(Set.Poly.singleton (Ident.Tvar "X")) cfg p)
  in
  check "finite: by default the size-2 instance refutes" (run cfg);
  (* [cfg] with its finite instantiation's instance-size guard, or its
     construction charge and query budget, set *)
  let guarded max_instance_size =
    match cfg.finite_forall_sorts with
    | Instantiate r ->
        { cfg with finite_forall_sorts = Instantiate { r with max_instance_size } }
    | No_finite_instances -> assert false
  in
  let charged query_timeout_ms =
    match cfg.finite_forall_sorts with
    | Instantiate r ->
        {
          cfg with
          finite_forall_sorts =
            Instantiate
              {
                r with
                charge_construction = true;
                query_timeout_ms =
                  Option.value query_timeout_ms ~default:r.query_timeout_ms;
              };
        }
    | No_finite_instances -> assert false
  in
  check "finite: a guard below the problem's size declines every size"
    (not (run (guarded (Some 0))));
  check "finite: a guard above both sizes changes nothing"
    (run (guarded (Some 1_000_000)));
  check "finite: construction charged to a 0 ms budget refutes nothing"
    (not (run (charged (Some 0))));
  check "finite: construction charged to the default budget still refutes"
    (run (charged None))

let () =
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
