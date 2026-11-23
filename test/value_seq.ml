(* Does the evaluator's sequence value agree with the solver on ground sequence
   formulas, and does it leave alone exactly the reads the theory leaves open?

   A sequence operator is evaluated only behind a switch; with it on, a ground
   formula over [seq.empty], [seq.unit], [seq.++], [seq.len], [seq.nth],
   [seq.extract] and [seq.store] is decided by evaluation instead of by a
   solver call.  Nothing in the corpus states what those values should be, and
   the formulas a solving run evaluates come from models, so the oracle is the
   solver itself: each formula is asked for validity and for the validity of
   its negation, which gives three answers -- true, false, or OPEN, the last
   exactly when the formula reads a sequence outside its length (such a read is
   one value per model, and the solver is free to pick it either way).

   What is held, per formula:
     - where the solver says true or false, evaluation gives the same answer;
     - where the solver says open, evaluation RAISES -- a value there would be a
       choice the theory does not make;
     - where the formula contains no out-of-range read, evaluation decides it
       (anything else is a lost decision, reported apart);
     - with the switch off, evaluation raises on every one of them, which is
       the behaviour before the switch existed;
     - [Evaluator.check] on a decided formula does not call its validity
       function at all, which is the point of the value.

   The solver is always asked with the switch OFF, so the oracle does not pass
   through the code under test.

   Build and run with
     dune build test/value_seq.exe && ./_build/default/test/value_seq.exe
   Expected output ends with "0 violations". *)
open Core
open Ast
open Ast.LogicOld

(* As in the tool, Z3's [unsat] on a question over sequences of sequences is
   read only when cvc5 confirms it (Z3's sequence theory has answered [unsat]
   to satisfiable such questions); referencing [Cvc5Validity] links it, and
   its initialisation installs that confirmer.  Without it every such [unsat]
   is undecided here though the tool decides it. *)
let () = ignore (Cvc5.Cvc5Validity.nested_seq_ms : int)
let se = T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let empty () = T_seq.mk_empty se
let unit_ n = T_seq.mk_unit se (i n)
let cat a b = T_seq.mk_concat se a b
let store s k v = T_seq.mk_store se s (i k) (i v)
let extract s k n = T_seq.mk_extract se s (i k) (i n)
let len s = T_seq.mk_len se s
let nth s k = T_seq.mk_nth se s (i k)

(* the value's own length, read without the code under test: literals and
   stores keep their shape, extract is computed from its arguments *)
let rec length_of = function
  | Term.FunApp (T_seq.SqEmpty _, [], _) -> 0
  | Term.FunApp (T_seq.SqUnit _, [ _ ], _) -> 1
  | Term.FunApp (T_seq.SqConcat _, [ a; b ], _) -> length_of a + length_of b
  | Term.FunApp (T_seq.SqStore _, [ s; _; _ ], _) -> length_of s
  | Term.FunApp
      ( T_seq.SqExtract _,
        [
          s; Term.FunApp (T_int.Int k, [], _); Term.FunApp (T_int.Int n, [], _);
        ],
        _ ) ->
      let l = length_of s and k = Z.to_int k and n = Z.to_int n in
      if k < 0 || k >= l || n <= 0 then 0 else Int.min (k + n) l - k
  | _ -> assert false

let rand = Random.State.make [| 20260925 |]
let small () = Random.State.int rand 6 - 1 (* -1 .. 4 *)

let rec gen depth =
  if depth = 0 || Random.State.int rand 3 = 0 then
    if Random.State.bool rand then empty () else unit_ (Random.State.int rand 3)
  else
    match Random.State.int rand 3 with
    | 0 -> cat (gen (depth - 1)) (gen (depth - 1))
    | 1 -> store (gen (depth - 1)) (small ()) (Random.State.int rand 3)
    | _ -> extract (gen (depth - 1)) (small ()) (small ())

(* a formula and whether it reads outside a sequence *)
let gen_formula () =
  match Random.State.int rand 4 with
  | 0 ->
      let s = gen 3 in
      (Formula.eq (len s) (i (Random.State.int rand 5)), false)
  | 1 ->
      let s = gen 3 in
      let k = small () in
      ( Formula.eq (nth s k) (i (Random.State.int rand 3)),
        k < 0 || k >= length_of s )
  | 2 -> (Formula.eq (gen 3) (gen 3), false)
  | _ -> (Formula.neq (gen 3) (gen 3), false)

(* hand-written boundary shapes, among them the ones a random draw rarely
   reaches: equal lengths differing at one index, a store at the length, an
   extract running past the end and one stopping short of it, sequences of sequences, and a read at -1 *)
let fixed =
  let sse = T_seq.SSeq se in
  [
    (Formula.eq (cat (unit_ 1) (unit_ 2)) (cat (unit_ 1) (unit_ 2)), false);
    (Formula.eq (cat (unit_ 1) (unit_ 2)) (cat (unit_ 2) (unit_ 1)), false);
    (Formula.eq (cat (unit_ 1) (empty ())) (unit_ 1), false);
    (Formula.eq (unit_ 0) (empty ()), false);
    (Formula.eq (store (unit_ 1) 1 5) (unit_ 1), false);
    (Formula.eq (store (unit_ 1) 0 5) (unit_ 5), false);
    (Formula.eq (extract (cat (unit_ 1) (unit_ 2)) 1 9) (unit_ 2), false);
    (Formula.eq (extract (cat (unit_ 1) (unit_ 2)) 2 1) (empty ()), false);
    (* an extract that ends before the sequence does: the one shape where its
       length argument, not the sequence's end, decides the result *)
    (Formula.eq (extract (cat (unit_ 1) (unit_ 2)) 0 1) (unit_ 1), false);
    ( Formula.eq
        (len (extract (cat (cat (unit_ 1) (unit_ 2)) (unit_ 3)) 1 1))
        (i 1),
      false );
    (Formula.eq (nth (cat (unit_ 1) (unit_ 2)) 1) (i 2), false);
    (Formula.eq (nth (cat (unit_ 1) (unit_ 2)) 2) (i 0), true);
    (Formula.eq (nth (unit_ 1) (-1)) (i 1), true);
    (Formula.eq (nth (empty ()) 0) (i 0), true);
    ( Formula.eq
        (T_seq.mk_unit sse (unit_ 1))
        (T_seq.mk_unit sse (T_seq.mk_empty se)),
      false );
    ( Formula.eq (T_seq.mk_len sse (T_seq.mk_unit sse (T_seq.mk_empty se))) (i 1),
      false );
  ]

type oracle = True | False | Open

let oracle phi =
  Atomic.set Evaluator.evaluate_sequences false;
  let fenv = Map.Poly.empty in
  if Z3Smt.Z3interface.is_valid ~id:None fenv phi then True
  else if Z3Smt.Z3interface.is_valid ~id:None fenv (Formula.mk_neg phi) then
    False
  else Open

let eval_with switch phi =
  Atomic.set Evaluator.evaluate_sequences switch;
  match Evaluator.eval phi with
  | b -> Some b
  | exception exn_ when not (Common.Timer.is_async exn_) -> None

let () =
  let n_random = 600 in
  let cases = fixed @ List.init n_random ~f:(fun _ -> gen_formula ()) in
  let ok = ref 0 and violations = ref 0 and lost = ref 0 in
  let opened = ref 0 and decided = ref 0 and off_raised = ref 0 in
  let violation fmt =
    incr violations;
    printf ("VIOLATION: " ^^ fmt ^^ "\n")
  in
  List.iter cases ~f:(fun (phi, out_of_range) ->
      let str = Formula.str_of phi in
      let expected = oracle phi in
      (* switch off: exactly the behaviour before the switch existed *)
      (match eval_with false phi with
      | None -> incr off_raised
      | Some _ -> violation "switch off, yet evaluated: %s" str);
      let got = eval_with true phi in
      (match (expected, got) with
      | True, Some true | False, Some false ->
          incr ok;
          incr decided
      | Open, None ->
          incr ok;
          incr opened
      | (True | False), None ->
          if out_of_range then
            violation "the solver decides a read the test calls open: %s" str
          else (
            incr lost;
            printf "LOST: evaluation did not decide %s\n" str)
      | Open, Some b -> violation "open formula given the value %b: %s" b str
      | True, Some false | False, Some true ->
          violation "evaluation disagrees with the solver: %s" str);
      (match (expected, out_of_range) with
      | Open, false -> violation "open, but no out-of-range read: %s" str
      | (True | False), true -> violation "out-of-range read decided: %s" str
      | _ -> ());
      (* [check] must not reach its validity function on a decided formula *)
      match got with
      | Some _ ->
          Atomic.set Evaluator.evaluate_sequences true;
          let calls = ref 0 in
          let res =
            Evaluator.check
              (fun _ ->
                incr calls;
                false)
              phi
          in
          if !calls > 0 then
            violation "check called the solver %d times on %s" !calls str;
          if Stdlib.(res <> got) then
            violation "check answered differently from eval on %s" str
      | None -> ());
  printf
    "checked %d formulas (%d fixed, %d random): %d ok (%d decided, %d left \
     open), %d lost, %d violations; switch off raised on %d of %d\n"
    (List.length cases) (List.length fixed) n_random !ok !decided !opened !lost
    !violations !off_raised (List.length cases);
  if !violations > 0 || !lost > 0 then exit 1
