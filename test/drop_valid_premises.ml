(* With the point pin's residual question (coordinator field
 * zero_unknown.pins.scalars (Point_pin drop_valid_premises)), is a point reported only
 * when the conjuncts of its pinned negation that are not proved valid have a
 * model, and are the proved ones left out of that question?  The clause
 *   (forall s. len s >= 0)
 *   /\ (forall t. t != a \/ exists s. len s = 1 /\ 10 * nth s 0 = t)
 *   => a != 10
 * fails at a = 10, but the second premise holds there only by the witness
 * [unit 1], a term the clause never writes, so its validity proof fails and
 * the point pin alone does not refute.  Its twin with [t + 1] for [t] is
 * valid: at a = 10 no integer [s[0]] has [10 * s[0] = 11].  Checked below,
 * with the validity questions asked of Z3 only when quantifier-free (the
 * rest answered unknown) and the residual question asked of Z3:
 *   - without the residual question: the clause is not refuted;
 *   - with it: the clause is refuted at a = 10, the residual question is
 *     asked once, holds exactly the unproved premise (unskolemized: it is a
 *     sentence), and leaves out the proved one;
 *   - the valid twin is not refuted with it (the residual has no model),
 *     whether the point is Z3's guess or a stub insisting on a = 10;
 *   - a point at which a quantifier-free conjunct fails is rejected without
 *     the residual question;
 *   - a residual question that never answers a model refutes nothing.
 *
 * Build and run with
 *   dune build test/drop_valid_premises.exe && ./_build/default/test/drop_valid_premises.exe *)

open Core
open Ast
open Ast.LogicOld
module SP = PCSatCommon.ScalarPin

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let ssrt = T_seq.SSeq isrt
let int n = T_int.mk_int (Z.of_int n)
let ta = Ident.Tvar "a"
let a = Term.mk_var ta isrt
let fenv = Map.Poly.empty
let timeout = Some 5000

let len_nonneg =
  let s = Ident.Tvar "s1" in
  Formula.forall [ (s, ssrt) ]
    (Formula.geq (T_seq.mk_len isrt (Term.mk_var s ssrt)) (int 0))

(* forall t. t != a \/ exists s. len s = 1 /\ 10 * nth s 0 = t + off *)
let witness_premise off =
  let t = Ident.Tvar "t" and s = Ident.Tvar "s2" in
  let tv = Term.mk_var t isrt and sv = Term.mk_var s ssrt in
  Formula.forall [ (t, isrt) ]
    (Formula.or_of
       [
         Formula.neq tv a;
         Formula.exists [ (s, ssrt) ]
           (Formula.and_of
              [
                Formula.eq (T_seq.mk_len isrt sv) (int 1);
                Formula.eq
                  (T_int.mk_mul (int 10) (T_seq.mk_nth isrt sv (int 0)))
                  (T_int.mk_add tv (int off));
              ]);
       ])

let clause off =
  Formula.mk_imply
    (Formula.mk_and len_nonneg (witness_premise off))
    (Formula.neq a (int 10))

let c_refutable = clause 0
let c_valid = clause 1
let asks = ref 0

let ask phi =
  incr asks;
  if not (Formula.is_quantifier_free phi) then `Unknown "quantified"
  else
    match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
    | `Valid -> `Valid
    | `Invalid m -> `Invalid m
    | `Timeout -> `Timeout
    | `Unknown r -> `Unknown r
    | _ -> `Unknown "unexpected"

let z3_guess phi =
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

let insist v _ = Some [ ((ta, isrt), Some (int v)) ]
let residuals = ref []

let z3_residual phi =
  residuals := phi :: !residuals;
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

let never phi =
  residuals := phi :: !residuals;
  None

let refute ?residual_sat ~guess cs =
  asks := 0;
  residuals := [];
  SP.refute ~log:(fun l -> if Option.is_some (Sys.getenv "DVP_LOG") then print_endline (Lazy.force l)) ?residual_sat ~enabled:true ~already_valid:(fun _ -> false) ~guess
    ~ask cs

let at_10 = function
  | Some p ->
      List.exists p ~f:(fun ((x, _), t) ->
          Ident.tvar_equal x ta
          && Option.exists t ~f:(fun t ->
                 String.equal (Term.str_of t) (Term.str_of (int 10))))
  | None -> false

(* the premise proved valid binds [s1] and nothing else does *)
let mentions_len_nonneg phi =
  String.is_substring (Formula.str_of phi) ~substring:"s1"

let binds_int_at_top = function
  | Formula.Bind (Formula.Forall, senv, _, _) ->
      List.exists senv ~f:(fun (_, s) -> Stdlib.( = ) s isrt)
  | _ -> false

let () =
  print_endline "=== the residual question off";
  let r = refute ~guess:(insist 10) [ c_refutable ] in
  check "not refuted" (Option.is_none r);
  check "  (the point was tried)" (!asks > 0);

  print_endline "=== the residual question on";
  let r = refute ~residual_sat:z3_residual ~guess:(insist 10) [ c_refutable ] in
  check "refuted at a = 10" (at_10 r);
  check "the residual question asked once" (List.length !residuals = 1);
  (match !residuals with
  | [ res ] ->
      check "it is a sentence" (Set.is_empty (Formula.tvs_of res));
      printf "     residual: %s\n" (Formula.str_of res);
      check "it holds the unproved premise, unskolemized (a universal over t)"
        (binds_int_at_top res);
      check "it leaves out the premise proved valid"
        (not (mentions_len_nonneg res))
  | _ -> check "the residual question asked once (shape)" false);
  let r = refute ~residual_sat:z3_residual ~guess:z3_guess [ c_refutable ] in
  check "refuted at a = 10 with Z3 guessing the point" (at_10 r);

  print_endline "=== the valid twin";
  let r = refute ~residual_sat:z3_residual ~guess:(insist 10) [ c_valid ] in
  check "not refuted when the guess insists on a = 10" (Option.is_none r);
  check "  (the residual question was asked)" (not (List.is_empty !residuals));
  let r = refute ~residual_sat:z3_residual ~guess:z3_guess [ c_valid ] in
  check "not refuted with Z3 guessing" (Option.is_none r);

  print_endline "=== what asks no residual question";
  let r = refute ~residual_sat:z3_residual ~guess:(insist 3) [ c_refutable ] in
  check "a point at which the conclusion holds is rejected"
    (Option.is_none r && List.is_empty !residuals);
  let r = refute ~residual_sat:never ~guess:(insist 10) [ c_refutable ] in
  check "a residual question without a model refutes nothing"
    (Option.is_none r && not (List.is_empty !residuals));

  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
