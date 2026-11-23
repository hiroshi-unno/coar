(* Do the validation question orderings and memo keep their contracts?
 *
 * [validation_memo = Proved_only] (exact): a clause question equal up to
 * bound names to one proved valid earlier in the solve is answered valid
 * unasked.  Each
 * round substitutes the candidate afresh, so its binders get new names; the
 * memo must still match it, and must never answer a question it was not
 * shown.  [Proved_and_undecided] (not exact): an undecided one is
 * answered undecided unasked.
 *
 * [axiom_first_when_proved] of [clause_check_seq_axiom_fallback] (exact): a
 * clause whose question the native solver left undecided and the
 * sequence-axiom form proved is asked in
 * the axiom form first in the next round; held as an invariant over
 * consecutive rounds, since whether the native question is decided at a 1 ms
 * budget is a draw.
 *
 * [defer_undecided_clauses] (not exact): a clause left undecided is asked
 * after the others and skipped once a counterexample was found.
 *
 * Inputs: two problems over [Seq Int] with a fixed candidate
 * [P := fun s -> len s >= 0 /\ forall i. 0 <= i < len s => s[i] >= 0] and a quantifier-free
 * [Q := fun y -> y >= 0]: [valid] (the empty sequence, and the step appending
 * a non-negative element under a sequence law) and [mixed] (the step
 * appending any element, invalid, and [Q y => y > 0], refuted by [y = 0]).
 * At a 3 s budget the native solver decides every question; at 1 ms the law's
 * sequence binder sends the step to a killed copy, which leaves it undecided.
 *
 * Mutation checks: keying the memo on the question as printed with its bound
 * names fails the hit counts (no hit); answering an undecided entry without
 * [Proved_and_undecided] fails the mixed run's fallback counts.
 *
 * Build and run from the repository root with
 *   dune build test/validation_axiom_first.exe && ./_build/default/test/validation_axiom_first.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse text =
  let file = Filename_unix.temp_file "validation_axiom_first" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let valid_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(assert (P (as seq.empty (Seq Int))))
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((t (Seq Int))) (>= (seq.len t) 0)) (>= x 0)) (P (seq.++ s (seq.unit x))))))
(check-sat)
|}

(* a step whose head, once the candidate (a conjunction) is substituted, is a
   conjunction, so that its question has two pieces *)
let pieces_problem ~valid =
  sprintf
    {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((t (Seq Int))) (>= (seq.len t) 0)) %s) (P (seq.++ s (seq.unit x))))))
(check-sat)
|}
    (if valid then "(>= x 0)" else "true")

let mixed_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((t (Seq Int))) (>= (seq.len t) 0))) (P (seq.++ s (seq.unit x))))))
(assert (forall ((y Int)) (=> (Q y) (> y 0))))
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

let config ~budget ~memo ~memo_undecided ~pieces ~first ~defer =
  {
    (nce ()) with
    Validation.Validator.Config.questions =
      (let c = nce () in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         timeout_ms = None;
         quantified_timeout_ms = Some budget;
         clause_check =
           {
             q.clause_check with
             seq_axiom_fallback = Validation.Validator.Config.Fallback { axiom_first_when_proved = first };
           };
         defer_undecided = defer;
         memo = Validation.Validator.Config.( if not memo then No_memo else if memo_undecided then Proved_and_undecided else Proved_only);
         unreturnable = Validation.Validator.Config.QuestionsSwitch.unreturnable_of ~fork:(true) ~quantified:(Validation.Validator.Config.QuestionsSwitch.fork_quantified_queries c) ~kill_ms:(None);
         by_pieces = Option.map (pieces) ~f:(fun (axiom_ms, native_ms) -> { Validation.Validator.Config.axiom_ms; native_ms });
       });
  }

let candidate pcsp =
  let open Ast in
  let open Ast.LogicOld in
  let s = Ident.Tvar "s" and y = Ident.Tvar "y" and i = Ident.Tvar "i" in
  let sq = T_seq.SSeq T_int.SInt in
  let sv = Term.mk_var s sq and iv = Term.mk_var i T_int.SInt in
  let p =
    Formula.mk_and
      (Formula.mk_atom (T_int.mk_geq (T_seq.mk_len T_int.SInt sv) (T_int.zero ())))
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
  let q = Formula.mk_atom (T_int.mk_geq (Term.mk_var y T_int.SInt) (T_int.zero ())) in
  let senv = PCSP.Problem.senv_of pcsp in
  let binds =
    List.filter_map
      [ ("P", ([ (s, sq) ], p)); ("Q", ([ (y, T_int.SInt) ], q)) ]
      ~f:(fun (n, b) ->
        if Map.Poly.mem senv (Ast.Ident.Tvar n) then Some (Ast.Ident.Pvar n, b) else None)
  in
  Ast.CandSol.of_old (Map.Poly.empty, Set.Poly.of_list binds)

(* each round's counterexamples, printed, and the counters' growth over the
   rounds *)
let run ?(budget = 1) ?(memo = false) ?(memo_undecided = false) ?pieces
    ~first ~defer ~rounds pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~budget ~memo ~memo_undecided ~pieces ~first ~defer
      end)
      (struct
        let problem = pcsp
      end)
  in
  let cand = candidate pcsp in
  let fenv = PCSP.Problem.fenv_of pcsp in
  let clauses = PCSP.Problem.clauses_of pcsp in
  (* the rounds in order: [List.init] does not promise to call [f] in order *)
  let outs =
    List.rev
    @@ List.fold (List.range 0 rounds) ~init:[] ~f:(fun acc _ ->
        (
        let a0 = !V.axiom_first_asked and p0 = !V.axiom_first_proved
        and f0 = !V.clause_check_seq_axiom_asked and d0 = !V.deferred_skipped
        and q0 = Atomic.get Z3Smt.Z3interface.seq_axiom_proved
        and h0 = !V.validation_memo_hits
        and b0 = !(fst V.by_pieces_counts)
        and c0 = !(snd V.by_pieces_counts) in
        let cexs = V.find_all_counterexamples clauses fenv cand in
        let printed =
          Set.to_list cexs
          |> List.map ~f:(fun (ex, _) -> Ast.ExClause.str_of ex)
          |> List.sort ~compare:String.compare
        in
        ( printed,
          ( !V.axiom_first_asked - a0,
            !V.axiom_first_proved - p0,
            !V.clause_check_seq_axiom_asked - f0,
            !V.deferred_skipped - d0,
            Atomic.get Z3Smt.Z3interface.seq_axiom_proved - q0,
            !V.validation_memo_hits - h0,
            (!(fst V.by_pieces_counts) - b0, !(snd V.by_pieces_counts) - c0) ) ))
        :: acc)
  in
  List.iteri outs ~f:(fun r (printed, (a, p, f, d, q, h, (pa, pd))) ->
      printf
        "  budget %d memo %b/%b first %b defer %b round %d: %d example(s), \
         axiom-first %d proved %d, fallback %d, skipped %d, axiom proofs %d, \
         memo hits %d, by pieces %d decided %d\n"
        budget memo memo_undecided first defer r (List.length printed) a p f d
        q h pa pd;
      Out_channel.flush stdout);
  outs

let vacuous = Ast.ExClause.str_of (Ast.ExClause.mk_unit_pos (Ast.ExAtom.mk_true ()))

(* every example printed is the vacuous one of an undecided clause *)
let only_vacuous (p, _) = List.for_all p ~f:(String.equal vacuous)

(* the switch's own invariant over consecutive rounds: the axiom form is asked
   first in a round exactly when the previous round proved the clause in the
   axiom form (by either route), never in the first round, and a round whose
   axiom-first question proved the clause asks no fallback *)
let axiom_first_follows outs =
  let rec go prev = function
    | [] -> true
    | (_, (a, p, f, _, q, _, _)) :: rest ->
        let expected = match prev with None -> 0 | Some q' -> if q' >= 1 then 1 else 0 in
        a = expected && (p = 0 || f = 0) && go (Some q) rest
  in
  go None outs

let hits (_, (_, _, _, _, _, h, _)) = h
let fallbacks (_, (_, _, f, _, _, _, _)) = f
let by_pieces (_, (_, _, _, _, _, _, b)) = b

let check_memo_scope () =
  let open Ast in
  let open Ast.LogicOld in
  let pcsp = parse "(set-logic HORN) (assert true)" in
  let module V = Validation.Validator.Make
      (struct let config = PCSatCommon.RLConfig.disabled end)
      (struct let config =
        { (config ~budget:1000 ~memo:true ~memo_undecided:false
             ~pieces:None ~first:false ~defer:false) with
          Validation.Validator.Config.questions =
            (let q =
               (config ~budget:1000 ~memo:true ~memo_undecided:false
                  ~pieces:None ~first:false ~defer:false)
                 .Validation.Validator.Config.questions
             in
             { q with
               rewrites =
                 { q.rewrites with
                   onepoint = false; seq_pointwise_extract = false;
                   unfold_eliminable_apps = false } }) } end)
      (struct let problem = pcsp end) in
  let v name = Term.mk_var (Ident.Tvar name) T_int.SInt in
  let quantified name rhs = Formula.mk_forall [Ident.Tvar name,T_int.SInt]
      (Formula.eq (v name) (v rhs)) in
  let valid = quantified "bound_x" "bound_x" in
  let variant = quantified "bound_y" "bound_y" in
  let invalid = quantified "bound_x" "#vmemo1" in
  check "memo scope: genuine alpha variants share key"
    Stdlib.(V.alpha_key valid = V.alpha_key variant);
  check "memo scope: free reserved-prefix name is not captured"
    Stdlib.(V.alpha_key valid <> V.alpha_key invalid);
  let fenv = Map.Poly.empty in
  let ask name phi = V.check_validation_clause ~key:(lazy name) fenv phi in
  check "memo scope: valid question is proved" (match ask "valid" valid with
    | `Unsat -> true | _ -> false);
  let hits = !V.validation_memo_hits in
  check "memo scope: alpha variant reads valid memo" (match ask "variant" variant with
    | `Unsat -> !V.validation_memo_hits = hits+1 | _ -> false);
  let hits = !V.validation_memo_hits in
  check "memo scope: distinct invalid question gives a countermodel"
    (match ask "invalid" invalid with
     | `Sat _ -> !V.validation_memo_hits = hits | _ -> false)

let () =
  check_memo_scope ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--memo-scope-only") then (
    printf "%d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  Z3Smt.Z3interface.set_seq_axiom_fallback 10000;
  let valid = parse valid_problem and mixed = parse mixed_problem in
  printf "the memo, at a budget that decides every question\n%!";
  let v_off = run ~budget:3000 ~first:false ~defer:false ~rounds:3 valid in
  let v_on = run ~budget:3000 ~memo:true ~first:false ~defer:false ~rounds:3 valid in
  check "memo: no counterexample on a valid problem, on or off"
    (List.for_all (v_off @ v_on) ~f:(fun (p, _) -> List.is_empty p));
  check "memo off: no hit" (List.for_all v_off ~f:(fun o -> hits o = 0));
  check "memo on: no hit in the first round, both clauses answered unasked later"
    (match v_on with
    | first :: rest -> hits first = 0 && List.for_all rest ~f:(fun o -> hits o = 2)
    | [] -> false);
  let m_off = run ~budget:3000 ~first:false ~defer:false ~rounds:3 mixed in
  let m_on = run ~budget:3000 ~memo:true ~first:false ~defer:false ~rounds:3 mixed in
  check "memo: a refuted clause is never answered from the memo"
    (List.for_all m_on ~f:(fun o -> hits o = 0));
  check "memo: the same examples on and off, each round with a counterexample"
    (List.equal
       (fun (a, _) (b, _) -> List.length a = List.length b)
       m_off m_on
    && List.for_all m_on ~f:(fun (p, _) -> not (List.is_empty p)));
  (* the remaining runs ask the invalid step at 1 ms: a fallback question that
     does not return is killed rather than waited for *)
  Z3Smt.Z3interface.set_seq_axiom_fork_runner
    (Some (fun ~ms ask -> PCSatCommon.ForkedQuery.run_forked ~ms ask));
  printf "an undecided step and a refuted clause, at 1 ms\n%!";
  let u_off = run ~first:false ~defer:false ~rounds:3 mixed in
  let u_memo = run ~memo:true ~first:false ~defer:false ~rounds:3 mixed in
  let u_und = run ~memo:true ~memo_undecided:true ~first:false ~defer:false ~rounds:3 mixed in
  check "undecided: asked again every round without memo_undecided"
    (List.for_all (u_off @ u_memo) ~f:(fun o -> fallbacks o = 1 && hits o = 0));
  check "memo_undecided: asked in the first round only"
    (match u_und with
    | first :: rest ->
        fallbacks first = 1 && hits first = 0
        && List.for_all rest ~f:(fun o -> fallbacks o = 0 && hits o = 1)
    | [] -> false);
  check "undecided: the refuted clause's counterexample and the vacuous one every round"
    (List.for_all (u_off @ u_memo @ u_und) ~f:(fun (p, _) ->
         List.mem p vacuous ~equal:String.equal
         && List.exists p ~f:(Fn.non (String.equal vacuous))));
  printf "axiom form first, at 1 ms\n%!";
  (* asked in this process, where the axiom form proves the valid step within
     the 1 ms budget on some draws (a killed copy never does) *)
  let runner = Atomic.get Z3Smt.Z3interface.seq_axiom_fork_runner in
  Z3Smt.Z3interface.set_seq_axiom_fork_runner None;
  let a_off = run ~first:false ~defer:false ~rounds:4 valid in
  let a_on = run ~first:true ~defer:false ~rounds:4 valid in
  Z3Smt.Z3interface.set_seq_axiom_fork_runner runner;
  printf "  axiom form first exercised: %b\n%!"
    (List.exists a_on ~f:(fun (_, (_, p, _, _, _, _, _)) -> p >= 1));
  check "axiom first: no counterexample but the vacuous one, on or off"
    (List.for_all (a_off @ a_on) ~f:only_vacuous);
  check "axiom first, off: never asked first"
    (List.for_all a_off ~f:(fun (_, (a, _, _, _, _, _, _)) -> a = 0));
  check "axiom first, on: asked first exactly after a round the axiom form proved, with no second axiom question"
    (axiom_first_follows a_on);
  check "axiom first: never asked first for the invalid step"
    (List.for_all (run ~first:true ~defer:false ~rounds:3 mixed) ~f:(fun (_, (a, p, _, _, q, _, _)) ->
         a = 0 && p = 0 && q = 0));
  printf "by pieces, at 1 ms\n%!";
  let pv = parse (pieces_problem ~valid:true) and pi = parse (pieces_problem ~valid:false) in
  let p_off = run ~first:false ~defer:false ~rounds:3 pv in
  let p_on = run ~pieces:(1000, 1000) ~first:false ~defer:false ~rounds:3 pv in
  check "pieces off: never asked by pieces"
    (List.for_all p_off ~f:(fun o -> Stdlib.(by_pieces o = (0, 0))));
  check "pieces, valid: no counterexample but the vacuous one, on or off"
    (List.for_all (p_off @ p_on) ~f:only_vacuous);
  check "pieces, valid: some round decided by pieces, and then no fallback in a later round"
    (List.exists p_on ~f:(fun o -> snd (by_pieces o) >= 1)
    && List.for_all (List.tl_exn p_on) ~f:(fun o ->
           snd (by_pieces o) = 0 || fallbacks o = 0));
  let i_on = run ~pieces:(1000, 1000) ~first:false ~defer:false ~rounds:2 pi in
  check "pieces, invalid: a real counterexample every round, decided by pieces or natively"
    (List.for_all i_on ~f:(fun (p, _) -> List.exists p ~f:(Fn.non (String.equal vacuous))));
  printf "deferral, at 1 ms\n%!";
  let m_def = run ~first:true ~defer:true ~rounds:3 mixed in
  check "defer: round 1 asks every clause"
    (match m_def with (_, (_, _, f, 0, _, _, _)) :: _ -> f = 1 | _ -> false);
  check "defer: a later round skips the step left undecided before, asking it nothing"
    (List.for_all (List.tl_exn m_def) ~f:(fun (_, (_, _, f, d, _, _, _)) -> d = 1 && f = 0));
  check "defer: a later round keeps the refuted clause's counterexample and the vacuous one"
    (List.for_all (List.tl_exn m_def) ~f:(fun (p, _) ->
         List.mem p vacuous ~equal:String.equal
         && List.exists p ~f:(Fn.non (String.equal vacuous))));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
