(* Does the Houdini pre-pass's per-clause skip ([houdini.questions.skip_clause_after_timeout])
 * keep its contract?  Once a question about a clause has run out of its budget in
 * a pass, every atom still to be asked about that clause in that pass is dropped
 * unasked, as a spent budget drops it, and the pass goes on with the next clause.
 * What is held, on a hand-built problem whose one step clause carries an integer
 * cubic premise ([a^3 + b^3 = c^3] over positive [a], [b], [c]) that the solver
 * cannot refute within the 300 ms budget given here:
 *
 *   - with the switch off, every atom of that clause is asked; the ones whose
 *     head instance follows linearly ([y = 1], [z = 1]) are kept and the ones
 *     that need the cubic premise refuted ([x = 1], [x <= 1]) time out and are
 *     dropped;
 *   - with it on, the first question ([x = 1]) times out and the three atoms
 *     after it are dropped unasked: fewer questions, and the kept atoms are a
 *     SUBSET of those kept with it off (it can only lose atoms);
 *   - a clause asked after the stalled one in the same pass is still asked:
 *     the other unknown's atoms are kept, the same with the switch on and off;
 *   - on a problem with no question that runs out of its budget, the switch
 *     changes nothing (same questions, same fixed point, nothing skipped).
 *
 * A mutation of the skip that stalls every later clause of the pass, or that
 * skips on a refuted rather than a timed-out question, fails the third or the
 * fourth check respectively.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_clause_skip.exe && ./_build/default/test/houdini_clause_skip.exe *)

open Core
open Ast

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
  let file = Filename_unix.temp_file "houdini_clause_skip" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let problem ~hard =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int Int) Bool)
(declare-fun Q (Int) Bool)
(set-info :candidates (P ((x Int) (y Int) (z Int)) ((= x 1) (<= x 1) (= y 1) (= z 1))))
(set-info :candidates (Q ((u Int)) ((>= u 0) (<= u 3))))
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (= x 1) (= y 1) (= z 1)) (P x y z))))
(assert (forall ((u Int)) (=> (= u 2) (Q u))))
(assert (forall ((x Int) (y Int) (z Int) (a Int) (b Int) (c Int))
  (=> (and (P x y z) %s) (P (+ x 1) y z))))
(assert (forall ((u Int) (x Int) (y Int) (z Int)) (=> (and (Q u) (P x y z) (> u 0)) (Q u))))
(check-sat)
|}
    (if hard then
       "(> a 0) (> b 0) (> c 0) (= (+ (* a a a) (* b b b)) (* c c c))"
     else "(> a 0) (< a 0)")

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let config ~skip =
  {
    (nce ()) with
    Validation.Validator.Config.houdini_extracted_qualifiers = None;
    Validation.Validator.Config.houdini =
      (let h = (nce ()).Validation.Validator.Config.houdini in
       {
         h with
         candidates =
           {
             h.candidates with
             defined_body_atoms = 0;
             frame_equations = 0;
             contract_memberships = 0;
             oriented_inequalities = 0;
             quantified_facts = 0;
             relation_inclusions = 0;
           };
         budget_ms = Some 60000;
         questions =
           {
             h.questions with
             skip_clause_after_timeout = skip;
           };
       });
    Validation.Validator.Config.questions =
      (let c = nce () in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         timeout_ms = Some 300;
       });
  }

(* the fixed point's kept atoms per unknown, as printed strings, the number of
   questions asked and the number of atoms dropped unasked *)
let run ~skip pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~skip
      end)
      (struct
        let problem = pcsp
      end)
  in
  let fp =
    V.houdini_fixed_point (PCSP.Problem.fenv_of pcsp)
      (PCSP.Problem.clauses_of pcsp)
  in
  let kept =
    match fp with
    | None -> None
    | Some cand ->
        Some
          (List.map (Map.Poly.to_alist (CandSol.to_subst cand))
             ~f:(fun (p, t) -> (Ident.name_of_tvar p, Logic.ExtTerm.str_of t)))
  in
  (kept, !V.houdini_last_questions, !V.houdini_last_skipped)

(* whether the printed definition of [p] contains [needle], the printed form
   of one of its atoms *)
let mentions kept p needle =
  match kept with
  | None -> false
  | Some kept -> (
      match List.Assoc.find kept p ~equal:String.equal with
      | None -> false
      | Some s -> String.is_substring s ~substring:needle)

let () =
  let hard = PCSP.Problem.to_cnf @@ parse (problem ~hard:true) in
  let k_off, q_off, s_off = run ~skip:false hard in
  let k_on, q_on, s_on = run ~skip:true hard in
  printf "hard: off %d questions, %d skipped; on %d questions, %d skipped\n" q_off
    s_off q_on s_on;
  let show k =
    match k with
    | None -> "none"
    | Some k -> String.concat ~sep:"; " (List.map k ~f:(fun (p, s) -> p ^ " := " ^ s))
  in
  printf "  off: %s\n  on:  %s\n" (show k_off) (show k_on);
  check "off: nothing skipped" (s_off = 0);
  check "off: the linearly implied atoms of P are kept"
    (mentions k_off "P" "(y)), (Int 1)" && mentions k_off "P" "(z)), (Int 1)");
  check "on: atoms dropped unasked after the timeout" (s_on > 0);
  check "on: fewer questions" (q_on < q_off);
  (* on is a subset of off: every atom of P kept with the switch on is kept off;
     here on keeps none of P's atoms, so the check is that the printed P of on
     names no atom off does not *)
  check "on: P keeps nothing the off run drops (subset)"
    (match (k_on, k_off) with
    | Some on, Some off ->
        let p_on = List.Assoc.find_exn on "P" ~equal:String.equal in
        let p_off = List.Assoc.find_exn off "P" ~equal:String.equal in
        List.for_all [ "(x)), (Int 1)"; "(Leq), (x)"; "(y)), (Int 1)"; "(z)), (Int 1)" ] ~f:(fun a ->
            (not (String.is_substring p_on ~substring:a))
            || String.is_substring p_off ~substring:a)
    | None, _ -> true
    | Some _, None -> false);
  check "on: a later clause in the same pass is still asked (Q kept)"
    (mentions k_on "Q" "(Geq), (u)" && mentions k_on "Q" "(Leq), (u)");
  check "off: Q kept" (mentions k_off "Q" "(Geq), (u)" && mentions k_off "Q" "(Leq), (u)");
  (* a problem whose questions all decide: the switch changes nothing *)
  let easy = PCSP.Problem.to_cnf @@ parse (problem ~hard:false) in
  let e_off, eq_off, _ = run ~skip:false easy in
  let e_on, eq_on, es_on = run ~skip:true easy in
  check "decided: nothing skipped" (es_on = 0);
  check "decided: same questions" (eq_on = eq_off);
  check "decided: same fixed point" (Stdlib.( = ) e_on e_off);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
