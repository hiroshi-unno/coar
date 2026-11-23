(* Do the lemma route's resource bounds and its place before the cvc5 retry
 * keep their contracts?  ([zero_unknown.lemmas (Lemmas rlimits)],
 * [zero_unknown.lemmas (Lemmas before_cvc5)].)  Three parts.
 *
 * [PCSatCommon.LemmaApplication.z3_outcome], the route's question:
 *   - with counts, a valid linear fact is [`Valid] and an invalid one
 *     [`Invalid]: the counts change which questions are decided, never what a
 *     decision says;
 *   - a valid fact no solver proves (no sum of two positive cubes is a cube)
 *     asked under a 20 s wall clock and a small native count comes back
 *     [`Unknown] in a few seconds: the count stops it, not the clock;
 *   - a pointwise sequence law that native sequences do not decide and the
 *     sequence-axiom fallback proves is [`Valid] under a generous fallback
 *     count and [`Unknown] under a fallback count of one unit, so the
 *     fallback's count reaches the fallback; with no counts it is [`Valid] as
 *     before.
 *
 * [SeqInstantiation.prove_valid] over an [ask] that proves nothing, with
 * recording stand-ins for the cvc5 retry ([undecided_piece_prover]) and the
 * route ([lemma_application_prover]):
 *   - [lemma_before_retry] off: the retry is asked first, then the route; on:
 *     the route first, then the retry;
 *   - a prover that proves the piece stops the piece there, so the other is
 *     not asked;
 *   - for each of the four combinations of the two provers' answers the
 *     verdict is the same in both orders.
 *
 * Mutation check: reading [`Unknown] as a proof in [z3_outcome]'s caller
 * would prove the cubes; the test asserts [`Unknown] there.
 *
 * Build and run from the repository root with
 *   dune build --root . test/lemma_route_bounds.exe
 *   ./_build/default/test/lemma_route_bounds.exe
 * Expected output: per-check lines and "N ok, 0 failed"; exit status 1 on a
 * failure. *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module L = PCSatCommon.LemmaApplication

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let ii = T_int.SInt
let ivar n = Term.mk_var (Ident.Tvar n) ii
let int n = T_int.mk_int (Z.of_int n)

let linear ~valid =
  let x = ivar "x" in
  Formula.mk_imply (Formula.gt x (int 2))
    (Formula.gt x (int (if valid then 1 else 3)))

let fermat3 =
  let a = ivar "a" and b = ivar "b" and c = ivar "c" in
  let cube x = T_int.mk_mul x (T_int.mk_mul x x) in
  Formula.mk_imply
    (Formula.and_of
       [ Formula.gt a (int 0); Formula.gt b (int 0); Formula.gt c (int 0) ])
    (Formula.neq (T_int.mk_add (cube a) (cube b)) (cube c))

(* the pointwise law the fallback proves and native sequences do not decide *)
let law () =
  let es = T_int.SInt in
  let sq = T_seq.SSeq es in
  let v n = Term.mk_var (Ident.Tvar n) es in
  let sv n = Term.mk_var (Ident.Tvar n) sq in
  let len = T_seq.mk_len es and nth = T_seq.mk_nth es in
  let cat = T_seq.mk_concat es and unit_ = T_seq.mk_unit es in
  let s = sv "s" and s1 = sv "s1" and x = v "x" and y = v "y" and k = v "k" in
  let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ] in
  let kb = [ (Ident.Tvar "k", es) ] in
  Formula.mk_imply
    (Formula.and_of
       [
         Formula.eq (len s1) (len s);
         Formula.mk_forall kb
           (Formula.mk_imply (range (int 0) k (len s))
              (Formula.leq (nth s1 k) (nth s k)));
         Formula.leq x y;
       ])
    (Formula.mk_forall kb
       (Formula.mk_imply
          (range (int 0) k (T_int.mk_add (len s) (int 1)))
          (Formula.leq (nth (cat s1 (unit_ x)) k) (nth (cat s (unit_ y)) k))))

let show = function `Valid -> "valid" | `Invalid -> "invalid" | `Unknown -> "unknown"

let outcome_part () =
  let rl = (300_000, 5_000_000) in
  check "with counts, a valid fact is valid"
    (Stdlib.( = ) (L.z3_outcome ~ms:20_000 ~rlimits:rl (linear ~valid:true)) `Valid);
  check "with counts, an invalid fact is invalid"
    (Stdlib.( = ) (L.z3_outcome ~ms:20_000 ~rlimits:rl (linear ~valid:false)) `Invalid);
  let started = Time_float.now () in
  let r = L.z3_outcome ~ms:20_000 ~rlimits:(50_000, 50_000) fermat3 in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started) in
  printf "cubes under a 50,000-unit count and a 20 s clock: %s in %.1f s\n%!"
    (show r) secs;
  let started = Time_float.now () in
  let r0 = L.z3_outcome ~ms:3_000 fermat3 in
  let secs0 = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started) in
  printf "cubes with no count and a 3 s clock: %s in %.1f s\n%!" (show r0) secs0;
  check "with no count the cubes run to the clock (so the question is hard)"
    (Stdlib.( = ) r0 `Unknown && Float.(secs0 >= 2.5));
  check "the cubes are not proved, and the count, not the clock, stops them"
    (Stdlib.( = ) r `Unknown && Float.(secs < 2.))

let fallback_part () =
  Z3Smt.Z3interface.set_seq_axiom_fallback 500;
  let phi = law () in
  let free = L.z3_outcome ~ms:20_000 phi in
  printf "law, no counts: %s\n%!" (show free);
  check "the law is proved with no counts (fallback at its process-wide budget)"
    (Stdlib.( = ) free `Valid);
  let generous = L.z3_outcome ~ms:20_000 ~rlimits:(300_000, 5_000_000) phi in
  printf "law, generous fallback count: %s\n%!" (show generous);
  check "the law is proved under a generous fallback count"
    (Stdlib.( = ) generous `Valid);
  let starved = L.z3_outcome ~ms:20_000 ~rlimits:(300_000, 1) phi in
  printf "law, fallback count of one unit: %s\n%!" (show starved);
  check "the law is not proved under a fallback count of one unit"
    (Stdlib.( = ) starved `Unknown)

let order_part () =
  let clause = law () in
  let log = ref [] in
  let ask _ = `Undecided in
  let run ~before ~retry ~lemma =
    log := [];
    Inst.lemma_before_retry := before;
    Inst.undecided_piece_prover :=
      Some
        (fun _ ->
          log := "retry" :: !log;
          retry);
    Inst.lemma_application_prover :=
      Some
        (fun _ ->
          log := "lemma" :: !log;
          lemma);
    let r =
      Inst.prove_valid ~enabled:true ~already_valid:(fun _ -> false) ~ask
        [ clause ]
    in
    Inst.lemma_before_retry := false;
    Inst.undecided_piece_prover := None;
    Inst.lemma_application_prover := None;
    (r, List.rev !log)
  in
  let order ~before = snd (run ~before ~retry:false ~lemma:false) in
  check "off: the retry first, then the route"
    (Stdlib.( = ) (order ~before:false) [ "retry"; "lemma" ]);
  check "on: the route first, then the retry"
    (Stdlib.( = ) (order ~before:true) [ "lemma"; "retry" ]);
  check "on, the route proves: the retry is not asked"
    (Stdlib.( = ) (snd (run ~before:true ~retry:true ~lemma:true)) [ "lemma" ]);
  check "off, the retry proves: the route is not asked"
    (Stdlib.( = ) (snd (run ~before:false ~retry:true ~lemma:true)) [ "retry" ]);
  List.iter [ (false, false); (false, true); (true, false); (true, true) ]
    ~f:(fun (retry, lemma) ->
      let a = fst (run ~before:false ~retry ~lemma) in
      let b = fst (run ~before:true ~retry ~lemma) in
      check
        (sprintf "retry %b, route %b: the same verdict in both orders" retry lemma)
        (Stdlib.( = ) a b
        && Stdlib.( = ) a (if retry || lemma then `Valid else `Undecided)))

let () =
  outcome_part ();
  fallback_part ();
  order_part ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
