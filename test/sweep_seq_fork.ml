(* How the preprocessor's sweep of unknown-free clauses asks a question that
   has a quantifier and reads a sequence, under
   [unknown_free_clauses.sweep_fork_seq_unreturning]: its native check goes
   through [PCSatCommon.UnknownFreeSweep.native_in_copy], a forked copy with
   the same Z3 budget, killed a second after it.

   Z3 5.1.0 does not always honour the timeout of such a question (a sweep
   question with one universal over an integer index read by [seq.nth] grew a
   run from 0.45 GB to its 6 GB memory cap in about 25 s), so what must hold:
   - the selection ([Z3interface.may_ignore_timeout]) FIRES on that shape and
     not on a quantifier-free sequence question or a quantified question
     without a sequence, which are asked as before;
   - a native check that never returns is cut off and reads as [`Timeout],
     within the budget plus the kill margin, and is never asked in process;
   - every answer that is not a countermodel comes back from the copy as the
     copy gave it, with nothing asked in process;
   - a countermodel ([`Sat]) is asked again in process, under the same budget,
     so the refutation the sweep reads carries an in-process model;
   - the copy asks with the same budget as the in-process call (Z3 chooses
     its strategy by whether a timeout is set). *)

open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let report name ok detail =
  Int.incr checks;
  if ok then printf "ok    %-62s %s\n" name detail
  else (
    Int.incr failures;
    printf "FAIL  %-62s %s\n" name detail)

let budget_ms = 500
let kill_margin_ms = 1000

let () =
  let i = Ident.Tvar "i" and s = Ident.Tvar "s" and x = Ident.Tvar "x" in
  let int_ v = Term.mk_var v T_int.SInt in
  let seq_s = Term.mk_var s (T_seq.SSeq T_int.SInt) in
  (* the shape of the sweep question that ran away: a universal over an
     integer index read by [seq.nth] of a free sequence *)
  let runaway_shape =
    Formula.mk_forall
      [ (i, T_int.SInt) ]
      (Formula.mk_imply
         (Formula.and_of
            [
              Formula.leq (T_int.zero ()) (int_ i);
              Formula.lt (int_ i) (T_seq.mk_len T_int.SInt seq_s);
            ])
         (Formula.leq (T_int.zero ()) (T_seq.mk_nth T_int.SInt seq_s (int_ i))))
  in
  let qf_seq =
    Formula.leq (T_int.zero ()) (T_seq.mk_len T_int.SInt seq_s)
  in
  let quantified_int =
    Formula.mk_forall [ (i, T_int.SInt) ] (Formula.leq (int_ i) (int_ x))
  in
  let sel = Z3Smt.Z3interface.may_ignore_timeout in
  report "selected: a universal over an index read by seq.nth"
    (sel runaway_shape) "";
  report "not selected: a quantifier-free sequence question" (not (sel qf_seq))
    "";
  report "not selected: a quantified question without a sequence"
    (not (sel quantified_int)) "";
  let parent = Core_unix.getpid () in
  let in_copy () = not (Pid.equal (Core_unix.getpid ()) parent) in
  (* [here]: how many times the native check was asked in this process, and
     the budgets it was given there *)
  let here = ref 0 and here_budgets = ref [] in
  let native answer ~timeout =
    if in_copy () then answer timeout
    else (
      Int.incr here;
      here_budgets := timeout :: !here_budgets;
      answer timeout)
  in
  let run answer =
    here := 0;
    here_budgets := [];
    PCSatCommon.UnknownFreeSweep.native_in_copy ~budget_ms ~kill_margin_ms
      (native answer)
  in
  (* a native check that never returns in the copy *)
  let t0 = Time_float.now () in
  let r =
    run (fun _ ->
        let rec spin n = if n >= 0 then spin (n + 1) else n in
        ignore (spin 0 : int);
        `Unknown "returned")
  in
  let wall_ms =
    Time_float.Span.to_ms (Time_float.diff (Time_float.now ()) t0)
  in
  report "a check that never returns reads as `Timeout"
    (match r with `Timeout -> true | _ -> false)
    "";
  report "  within the budget plus the kill margin (and 1 s)"
    (let limit_ms = Float.of_int (budget_ms + kill_margin_ms + 1000) in
     Float.(wall_ms < limit_ms))
    (sprintf "%.0f ms" wall_ms);
  report "  and is never asked in process" (!here = 0)
    (sprintf "asked here %d" !here);
  (* a proof comes back from the copy *)
  let r = run (fun _ -> `Unsat) in
  report "a proof (`Unsat) comes back from the copy"
    (match r with `Unsat -> true | _ -> false)
    "";
  report "  with nothing asked in process" (!here = 0)
    (sprintf "asked here %d" !here);
  (* an undecided answer comes back from the copy, carrying the budget the
     copy was given *)
  let r =
    run (fun t ->
        `Unknown
          (match t with None -> "no budget" | Some ms -> Int.to_string ms))
  in
  report "an undecided answer comes back from the copy"
    (match r with `Unknown _ -> true | _ -> false)
    "";
  report "  and the copy asked with the in-process budget"
    (match r with
    | `Unknown m -> String.equal m (Int.to_string budget_ms)
    | _ -> false)
    (match r with `Unknown m -> m | _ -> "-");
  report "  with nothing asked in process" (!here = 0)
    (sprintf "asked here %d" !here);
  (* a countermodel is asked again in process for its model *)
  let r = run (fun _ -> `Sat "model") in
  report "a countermodel (`Sat) is returned"
    (match r with `Sat "model" -> true | _ -> false)
    "";
  report "  asked again in process once, under the same budget"
    (!here = 1
    && List.equal (Option.equal Int.equal) !here_budgets [ Some budget_ms ])
    (sprintf "asked here %d" !here);
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
