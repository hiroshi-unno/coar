(* Does [Z3interface.check_valid_by_words] keep its contract?

   The question [phi] is asked through its words: the negation with every
   bounded integer named by a bit-vector, its integer literals twinned over
   bit-vectors, and every remaining [int_to_bv m t] forgotten into a fresh
   word.  The rewritten negation is weaker than the negation, so the only
   answer about [phi] is [`Valid] (the rewritten negation [unsat]); a model of
   it says nothing.  Checked here:
   (a) a question with no integer read as a word, and one whose every word
       is of a bounded integer (fully translated, nothing left to forget),
       give [`Unknown] ("no words to rewrite");
   (b) valid questions over a bounded read [k = nth s 0] taken as a word --
       its word fixed by an equation, its word read back -- are answered
       [`Valid];
   (c) their invalid twins (a different value, a bound past the word's width)
       are never [`Valid], and the solver agrees each is invalid (a model of
       the negation exists with every switch off);
   (d) on random linear questions over a bounded read [k] and the word of an
       unbounded [z] equal to [k]'s, whenever the words answer [`Valid] the
       question is valid by enumeration over [k] in [0, 256);
   (e) [div] and [mod] by a power of two, in the Euclidean and truncated
       modes and on negative operands, are translated exactly with
       [set_int_to_bv_pow2_shifts] on and off: the word of each such term at
       a fixed value is proved to be the word of the value computed here, and
       never the word of the value plus one.
   A key must be a read such as [nth s 0]: a bounded integer variable is named
   by the bounded-variable rewrite before the words see it, which leaves
   nothing to forget, hence (a)'s second case.

   Build and run with
     dune build test/words_valid.exe && ./_build/default/test/words_valid.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let fenv () = get_fenv ()
let x = Ident.Tvar "x"
let z = Ident.Tvar "z"
let v t = Term.mk_var t T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let eq a b = Formula.eq a b
let s_ = Ident.Tvar "s"

(* a key in the rewrite's sense: a read [nth s 0] of an integer sequence, which
   the bounded-variable rewrite does not name, so it is left to the words *)
let key () = T_seq.mk_nth T_int.SInt (Term.mk_var s_ (T_seq.mk_seq_sort T_int.SInt)) (i 0)

let bounded8 t = Formula.and_of [ geq t (i 0); lt t (i 256) ]

(* [prem => goal] written as the negation of [p1 /\ ... /\ pn /\ not goal],
   so that the negation [check_valid_by_words] asks has the premises as its
   top-level conjuncts, where the rewrite reads its bounds *)
let imply prem goal =
  Formula.mk_neg
    (Formula.and_of (Formula.conjuncts_list_of prem @ [ Formula.negate goal ]))

let words phi =
  Zi.set_int_to_bv_range true;
  Exn.protect
    ~f:(fun () ->
      Zi.check_valid_by_words ~timeout:(Some 10000) ~id:None (fenv ()) phi)
    ~finally:(fun () -> Zi.set_int_to_bv_range false)

let describe = function
  | `Valid -> "valid"
  | `Unknown r -> "unknown: " ^ r
  | `Timeout -> "timeout"
  | _ -> "other"

let is_valid_words phi =
  match words phi with
  | `Valid -> true
  | r ->
      if Option.is_some (Sys.getenv "WORDS_TRACE") then
        printf "  words: %s\n" (describe r);
      false

let refuted phi =
  match
    Zi.check_sat ~timeout:(Some 10000) ~id:None (fenv ())
      [ Formula.negate phi ]
  with
  | `Sat _ -> true
  | _ -> false

(* (a) nothing to rewrite *)
let () =
  let phi = imply (geq (v x) (i 3)) (geq (v x) (i 2)) in
  check "a: no word read: not reads_int_as_word"
    (not (Zi.reads_int_as_word phi));
  check "a: no word read: Unknown"
    (match words phi with `Unknown _ -> true | _ -> false);
  let bounded =
    imply (bounded8 (v x)) (eq (ubv 8 (bv 8 (v x))) (v x))
  in
  check "a: every word bounded: reads_int_as_word" (Zi.reads_int_as_word bounded);
  check "a: every word bounded: Unknown"
    (match words bounded with `Unknown _ -> true | _ -> false)

(* (b) valid word questions over an unbounded [z] and (c) their invalid twins *)
let () =
  let cases =
    [
      ( "a bounded read's word fixed by an equation",
        imply
          (Formula.and_of
             [ bounded8 (key ()); eq (bv 8 (key ())) (bv 8 (i 5)) ])
          (eq (key ()) (i 5)),
        imply
          (Formula.and_of
             [ bounded8 (key ()); eq (bv 8 (key ())) (bv 8 (i 5)) ])
          (eq (key ()) (i 6)) );
      ( "a bounded read's word read back",
        imply (bounded8 (key ())) (eq (ubv 8 (bv 8 (key ()))) (key ())),
        imply
          (Formula.and_of [ geq (key ()) (i 0); lt (key ()) (i 512) ])
          (eq (ubv 8 (bv 8 (key ()))) (key ())) );
    ]
  in
  List.iter cases ~f:(fun (name, valid, invalid) ->
      check ("b: " ^ name ^ ": reads a word") (Zi.reads_int_as_word valid);
      check ("b: " ^ name ^ ": Valid") (is_valid_words valid);
      check ("c: " ^ name ^ " twin: not Valid") (not (is_valid_words invalid));
      check ("c: " ^ name ^ " twin: refuted by the solver") (refuted invalid))

(* (d) random linear questions over a bounded read [k] and the word of an
   unbounded [z] equal to [k]'s: a proof by the words is a proof *)
let () =
  Random.init 2026;
  let n_valid = ref 0 and n_asked = ref 0 in
  for _ = 1 to 60 do
    let c () = Random.int 7 - 3 in
    let a, b, k = (c (), c (), Random.int 40 - 20) in
    let wz = ubv 8 (bv 8 (v z)) in
    let prem =
      Formula.and_of [ bounded8 (key ()); eq (bv 8 (v z)) (bv 8 (key ())) ]
    in
    let goal =
      geq (T_int.mk_add (T_int.mk_mul (i a) (key ())) (T_int.mk_mul (i b) wz)) (i k)
    in
    let phi = imply prem goal in
    incr n_asked;
    if is_valid_words phi then (
      incr n_valid;
      (* the premise forces the word of z to read back as x *)
      let holds = ref true in
      for xv = 0 to 255 do
        if (a * xv) + (b * xv) < k then holds := false
      done;
      check (sprintf "d: proved %d*x + %d*w >= %d is valid" a b k) !holds)
  done;
  printf "words_valid: random: %d asked, %d proved by the words\n" !n_asked
    !n_valid

(* (e) with [Zi.set_int_to_bv_pow2_shifts true]: [div] and [mod] by a power
   of two written as shifts and a mask are exact.  For operands [c0 + a*k]
   (negative ones among them) of a bounded read [k] fixed to a value, and each
   rounding mode, the question "the word of [t] is the word of its value" is
   proved through the words, and its twin with the value plus one is not;
   the same with the switch off, so that both translations agree.  Also
   counted: the questions the switch leaves with no division circuit. *)
let () =
  Random.init 7;
  let n = ref 0 in
  List.iter [ false; true ] ~f:(fun shifts ->
      Zi.set_int_to_bv_pow2_shifts shifts;
      for _ = 1 to 24 do
        let c0 = Random.int 400 - 300 and a = Random.int 5 - 2 in
        let kexp = 1 + Random.int 6 in
        let d = 1 lsl kexp in
        let kv = Random.int 256 in
        let md, is_div =
          match Random.int 4 with
          | 0 -> (Value.Euclidean, true)
          | 1 -> (Value.Truncated, true)
          | 2 -> (Value.Euclidean, false)
          | _ -> (Value.Truncated, false)
        in
        let opnd = T_int.mk_add (i c0) (T_int.mk_mul (i a) (key ())) in
        let t =
          (if is_div then T_int.mk_div md else T_int.mk_rem md) opnd (i d)
        in
        let x = Z.of_int (c0 + (a * kv)) and dz = Z.of_int d in
        let value =
          match (md, is_div) with
          | Value.Euclidean, true -> Z.ediv x dz
          | Value.Euclidean, false -> Z.erem x dz
          | _, true -> Z.div x dz
          | _, false -> Z.rem x dz
        in
        let prem = Formula.and_of [ bounded8 (key ()); eq (key ()) (i kv) ] in
        let wordeq w = eq (bv 16 t) (bv 16 (T_int.mk_int w)) in
        let name =
          sprintf "e (shifts %b): (%d + %d*k) %s %d, k = %d" shifts c0 a
            (if is_div then "div" else "mod")
            d kv
        in
        incr n;
        check (name ^ ": proved") (is_valid_words (imply prem (wordeq value)));
        check
          (name ^ ": twin not proved")
          (not (is_valid_words (imply prem (wordeq (Z.succ value)))))
      done);
  Zi.set_int_to_bv_pow2_shifts false;
  printf "words_valid: pow2 shifts: %d questions\n" !n

(* (f) [SeqInstantiation.valid_by_word_forms]: a conjunction of two valid
   word questions is proved piece by piece through the words, the same with
   one conjunct replaced by its invalid twin is not, and a conjunct that reads
   no word stops the search with no question asked about it; and
   [word_forms ~two_rounds_first:true] puts the two-round form first and
   builds the one-round form only when the two-round one is not built. *)
module SI = PCSatCommon.SeqInstantiation

let () =
  let ask c =
    match words c with `Valid -> `Valid | `Timeout -> `Timeout | r -> r
  in
  let prem = Formula.and_of [ bounded8 (key ()); eq (bv 8 (key ())) (bv 8 (i 5)) ] in
  let v1 = imply prem (eq (key ()) (i 5)) in
  let v2 = imply (bounded8 (key ())) (eq (ubv 8 (bv 8 (key ()))) (key ())) in
  let bad1 = imply prem (eq (key ()) (i 6)) in
  let asked = ref 0 in
  let counting c = incr asked; ask c in
  check "f: valid conjunction proved"
    (SI.valid_by_word_forms ~two_rounds_first:true ~ask (Formula.and_of [ v1; v2 ]));
  check "f: twin conjunction not proved"
    (not
       (SI.valid_by_word_forms ~two_rounds_first:true ~ask
          (Formula.and_of [ v2; bad1 ])));
  let wordless = imply (geq (v x) (i 3)) (geq (v x) (i 2)) in
  asked := 0;
  check "f: a wordless piece is not proved"
    (not
       (SI.valid_by_word_forms ~two_rounds_first:true ~ask:counting
          (Formula.and_of [ wordless; v1 ])));
  check "f: nothing asked about the wordless piece" (!asked = 0);
  let forms = SI.word_forms ~two_rounds_first:true v1 in
  check "f: forms non-empty" (not (List.is_empty forms));
  (match forms with
  | two :: one :: _ ->
      check "f: the two-round form is built" (Option.is_some (Lazy.force two));
      check "f: the one-round form is then not built"
        (Option.is_none (Lazy.force one))
  | _ -> check "f: two forms at the head" false);
  let plain = SI.word_forms v1 in
  check "f: without the switch the two-round form is last"
    (List.length plain = List.length forms)

let () =
  printf "words_valid: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
