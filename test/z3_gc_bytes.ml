(* Does the byte trigger of the forced collection before a new Z3 context
 * ([z3.collections = By_bytes]) collect exactly when the major heap has
 * grown past its threshold since the last forced collection, leave the count
 * rule as it was when it is off, and leave answers alone?
 *
 * 1. [full_major_due_by_bytes] on hand readings: due with no last reading, and
 *    exactly at a growth of [threshold] bytes, not one word below it.
 * 2. With an 8 MB threshold, 40 new contexts made through both sites the
 *    switch governs (a fresh context, [lease_clean_instance], and a
 *    sequence-axiom fallback context, [seq_axiom_instance]) after a random
 *    allocation of 0, 1, 4, 16 or 32 MB into the major heap each: a context is
 *    collected for exactly when the growth since the last forced collection,
 *    read just before it, reaches 8 MB (steps whose predicted growth is within
 *    1 MB of the threshold are not judged, since making the context allocates
 *    a little itself).  Under a stage's every-2 override the byte rule still
 *    decides, and under the [Int.max_value] override nothing is collected.
 *    The first context of the process is not collected for (no context made
 *    before it can be waiting) and sets the byte rule's baseline, and
 *    writing the same threshold again keeps that baseline.
 * 3. With the switch off, every-1 collects before each context and every-3
 *    before exactly the contexts whose process-wide index is a multiple of 3.
 * 4. Twelve sequence-axiom fallback questions (six laws, six falsehoods) get
 *    the same outcomes with the switch off and at 8 MB.
 *
 *   dune build test/z3_gc_bytes.exe && ./_build/default/test/z3_gc_bytes.exe *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n%!" name)

let mb = 1_048_576
let words_of_bytes b = Float.of_int (b / (Stdlib.Sys.word_size / 8))

(* 1. the decision on hand readings *)
let () =
  let t = 8 * mb in
  check "no last reading is due"
    (Z3i.full_major_due_by_bytes ~threshold:t ~last:Float.nan ~now:5.);
  check "exactly the threshold is due"
    (Z3i.full_major_due_by_bytes ~threshold:t ~last:100.
       ~now:(100. +. words_of_bytes t));
  check "one word below is not due"
    (not
       (Z3i.full_major_due_by_bytes ~threshold:t ~last:100.
          ~now:(100. +. words_of_bytes t -. 1.)));
  check "no growth is not due"
    (not (Z3i.full_major_due_by_bytes ~threshold:t ~last:7. ~now:7.))

let keep = ref []

(* allocate [n] bytes directly in the major heap (a large array is), kept
   alive so that it is allocation rather than garbage that is measured *)
let allocate n =
  if n > 0 then
    keep := Array.create ~len:(n / (Stdlib.Sys.word_size / 8)) 0 :: !keep;
  if List.length !keep > 4 then keep := List.take !keep 2;
  (* [quick_stat] is sampled at the last minor collection *)
  Gc.minor ()

let fresh () =
  ignore (Z3i.lease_clean_instance ~arith:None None [ ("model", "false") ])

let seq_ctx () = ignore (Z3i.seq_axiom_instance None)

(* one context made by [mk]; did a forced collection happen before it? *)
let forced mk =
  let before = Atomic.get Z3i.new_context_full_majors in
  mk ();
  Atomic.get Z3i.new_context_full_majors - before

(* 2. the byte rule *)
let () =
  let t = 8 * mb in
  Z3i.set_new_context_full_major_bytes (Some t);
  (* the first context of the process: nothing made here before it can be
     waiting, so it is not collected for, and its reading is the baseline *)
  check "no context made before the first" (Atomic.get Z3i.new_contexts = 0);
  check "the first context of the process is not collected for"
    (forced fresh = 0);
  check "the first context sets the byte rule's baseline"
    (not (Float.is_nan (Atomic.get Z3i.major_words_at_last_full_major)));
  (* writing the rule it already has keeps the baseline (the solving entry and
     the solver both write the configured rule) *)
  let baseline = Atomic.get Z3i.major_words_at_last_full_major in
  Z3i.set_new_context_full_major_bytes (Some t);
  check "rewriting the same threshold keeps the baseline"
    (Float.equal baseline (Atomic.get Z3i.major_words_at_last_full_major));
  Z3i.set_seq_axiom_full_major_every 4;
  let rng = Random.State.make [| 20261010 |] in
  let sizes = [| 0; 1 * mb; 4 * mb; 16 * mb; 32 * mb |] in
  let judged = ref 0 and fired = ref 0 and skipped = ref 0 in
  for step = 1 to 40 do
    allocate sizes.(Random.State.int rng (Array.length sizes));
    let last = Atomic.get Z3i.major_words_at_last_full_major in
    let now = Z3i.current_major_words () in
    let growth = (now -. last) *. Float.of_int (Stdlib.Sys.word_size / 8) in
    let mk = if step % 2 = 0 then fresh else seq_ctx in
    let mk =
      if step % 5 = 0 then fun () -> Z3i.with_new_context_full_major_every 2 mk
      else mk
    in
    let n = forced mk in
    if Float.(abs (growth - of_int t) < of_int mb) then incr skipped
    else (
      incr judged;
      let expected = if Float.(growth >= of_int t) then 1 else 0 in
      if n = 1 then incr fired;
      check
        (sprintf "step %d: growth %.1f MB, forced %d, expected %d" step
           (growth /. Float.of_int mb) n expected)
        (n = expected))
  done;
  printf "byte rule: %d steps judged, %d collected for, %d near the threshold\n"
    !judged !fired !skipped;
  check "some steps collected and some not" (!fired > 0 && !fired < !judged);
  allocate (32 * mb);
  check "the Int.max_value override collects nothing"
    (forced (fun () ->
         Z3i.with_new_context_full_major_every Int.max_value fresh)
    = 0);
  Z3i.set_seq_axiom_full_major_every 1;
  Z3i.set_new_context_full_major_bytes None

(* 3. the count rule with the switch off *)
let () =
  Z3i.set_new_context_full_major_every 1;
  let all = List.init 5 ~f:(fun _ -> forced fresh) in
  check "every 1 collects before each context" (List.for_all all ~f:(( = ) 1));
  Z3i.set_new_context_full_major_every 3;
  for _ = 1 to 9 do
    let k = Atomic.get Z3i.new_contexts in
    let n = forced fresh in
    check (sprintf "every 3 at context %d" k) (n = if k % 3 = 0 then 1 else 0)
  done;
  allocate (32 * mb);
  Z3i.set_new_context_full_major_every 1

(* 4. answers *)
let es = T_int.SInt
let sq = T_seq.SSeq es
let v name = Term.mk_var (Ident.Tvar name) es
let sv name = Term.mk_var (Ident.Tvar name) sq
let i n = T_int.mk_int (Z.of_int n)
let cat = T_seq.mk_concat es
let unit_ = T_seq.mk_unit es
let nth = T_seq.mk_nth es
let len = T_seq.mk_len es
let a = sv "a"
let b = sv "b"
let x = v "x"
let k = v "k"
let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ]

let questions =
  [
    Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b));
    Formula.eq (len (cat a b)) (len a);
    Formula.mk_imply (range (i 0) k (len a))
      (Formula.eq (nth (cat a b) k) (nth a k));
    Formula.eq (nth (cat a b) k) (nth a k);
    Formula.eq (nth (unit_ x) (i 0)) x;
    Formula.eq (len (unit_ x)) (i 2);
    Formula.eq (len (unit_ x)) (i 1);
    Formula.eq (nth (unit_ x) (i 0)) (T_int.mk_add x (i 1));
    Formula.mk_imply
      (range (len a) k (T_int.mk_add (len a) (len b)))
      (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a))));
    Formula.geq (len a) (i 1);
    Formula.geq (len (cat a (unit_ x))) (i 1);
    Formula.eq (cat a b) (cat b a);
  ]

let outcome phi =
  match
    Z3i.prove_valid_by_seq_axioms ~timeout:10000 ~id:None Map.Poly.empty phi
  with
  | Z3i.SeqAxProved -> "proved"
  | Z3i.SeqAxNotProved _ -> "not proved"
  | Z3i.SeqAxDeclined r -> "declined: " ^ r

let () =
  Z3i.set_new_context_full_major_bytes None;
  let off = List.map questions ~f:outcome in
  Z3i.set_new_context_full_major_bytes (Some (8 * mb));
  let on = List.map questions ~f:outcome in
  Z3i.set_new_context_full_major_bytes None;
  check "fallback outcomes equal with the switch off and on"
    (List.equal String.equal off on);
  check "laws proved and falsehoods not"
    (List.for_alli off ~f:(fun j o ->
         if j % 2 = 0 then String.equal o "proved"
         else not (String.equal o "proved")));
  printf "z3_gc_bytes: %d checks, %d failed: %s\n" !checks !failures
    (if !failures = 0 then "ok" else "FAILED");
  if !failures > 0 then exit 1
