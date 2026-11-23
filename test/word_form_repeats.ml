(* Does the words route ask a quantifier-free piece's question once
   ([SeqInstantiation.word_forms_skip_repeats], on by default)?

   On a quantifier-free piece the matched-instance forms instantiate nothing,
   so the piece and its two- and one-round forms are one formula, which was
   asked three times under the full budget.  Checked here, with an [ask] that
   records each question and answers it through the words as the eliminator
   does:
   (a) with the switch on, no question is asked twice for one piece, and on an
       unproved quantifier-free question some repeat was skipped (so the check
       is not vacuous); with it off, that question is asked more than once
       (the repeats the switch removes are real);
   (b) the outcome of [valid_by_word_forms] and [words_by_pieces] is the same
       with the switch on and off, on valid, invalid and mixed questions
       (the [ask] is a function of its question, so the skip changes nothing
       but the number of asks), and an invalid question is never proved.

   Prints one line per violation and a tally; exits 1 on any violation.
     dune build test/word_form_repeats.exe && ./_build/default/test/word_form_repeats.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface
module SI = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let fenv () = get_fenv ()
let i n = T_int.mk_int (Z.of_int n)
let x = Ident.Tvar "x"
let v t = Term.mk_var t T_int.SInt
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let eq a b = Formula.eq a b
let s_ = Ident.Tvar "s"

let key () =
  T_seq.mk_nth T_int.SInt (Term.mk_var s_ (T_seq.mk_seq_sort T_int.SInt)) (i 0)

let bounded8 t = Formula.and_of [ geq t (i 0); lt t (i 256) ]

let imply prem goal =
  Formula.mk_neg
    (Formula.and_of (Formula.conjuncts_list_of prem @ [ Formula.negate goal ]))

let asked = ref []

(* answers are memoised by the question's text, so that [ask] is a function
   of its question and the outcomes with the switch on and off can be
   compared exactly *)
let answers = Hashtbl.create (module String)

let ask c =
  asked := c :: !asked;
  let k = Formula.str_of c in
  match Hashtbl.find answers k with
  | Some r -> r
  | None ->
      Zi.set_int_to_bv_range true;
      let r =
        Exn.protect
          ~f:(fun () ->
            match
              Zi.check_valid_by_words ~timeout:(Some 10000) ~id:None (fenv ()) c
            with
            | `Valid -> `Valid
            | _ -> `Unknown "not proved")
          ~finally:(fun () -> Zi.set_int_to_bv_range false)
      in
      Hashtbl.set answers ~key:k ~data:r;
      r

let prem = Formula.and_of [ bounded8 (key ()); eq (bv 8 (key ())) (bv 8 (i 5)) ]
let good n =
  if n = 0 then imply prem (eq (key ()) (i 5))
  else imply (bounded8 (key ())) (eq (ubv 8 (bv 8 (key ()))) (key ()))
let bad_ n = imply prem (eq (key ()) (i (5 + n)))
let wordless = imply (geq (v x) (i 3)) (geq (v x) (i 2))

let refuted phi =
  match
    Zi.check_sat ~timeout:(Some 10000) ~id:None (fenv ()) [ Formula.negate phi ]
  with
  | `Sat _ -> true
  | _ -> false

let has_repeat qs =
  let rec go = function
    | [] -> false
    | q :: rest -> List.exists rest ~f:(fun r -> Stdlib.( = ) q r) || go rest
  in
  go qs

(* the questions asked for one call, and its result *)
let run skip f =
  SI.word_forms_skip_repeats := skip;
  asked := [];
  let r = f () in
  (r, List.rev !asked)

let () =
  let saved = !SI.word_forms_skip_repeats in
  (* (a) *)
  let q = bad_ 1 in
  let skipped0 = !SI.word_forms_repeats_skipped in
  let r_on, asked_on =
    run true (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask q)
  in
  check "a: no question asked twice with the switch on" (not (has_repeat asked_on));
  check "a: some repeat skipped on an unproved quantifier-free question"
    (!SI.word_forms_repeats_skipped > skipped0);
  let r_off, asked_off =
    run false (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask q)
  in
  check "a: with the switch off the question is asked more than once"
    (has_repeat asked_off);
  check "a: same outcome on and off" (Bool.equal r_on r_off);
  check "a: the invalid question is not proved" (not r_on);
  printf "word_form_repeats: (a) %d asks on, %d off\n%!" (List.length asked_on)
    (List.length asked_off);
  (* (b) *)
  let fixed =
    [ good 0; good 1; bad_ 1; bad_ 2; wordless;
      Formula.and_of [ good 0; good 1 ];
      Formula.and_of [ good 0; bad_ 1; good 1 ];
      Formula.and_of [ good 1; wordless ] ]
  in
  Random.init 11;
  let random =
    List.init 30 ~f:(fun _ ->
        Formula.and_of
          (List.init (1 + Random.int 4) ~f:(fun _ ->
               match Random.int 4 with
               | 0 -> bad_ (1 + Random.int 3)
               | 1 -> wordless
               | n -> good (n - 2))))
  in
  List.iteri (fixed @ random) ~f:(fun k phi ->
      let a_on, qs_on =
        run true (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask phi)
      in
      let a_off, _ =
        run false (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask phi)
      in
      check (sprintf "b: #%d valid_by_word_forms same outcome" k) (Bool.equal a_on a_off);
      check (sprintf "b: #%d no repeated question per call" k)
        (* a repeat across pieces is allowed; one piece's forms are deduped,
           and every question here has one piece per conjunct at most *)
        (List.length qs_on <= List.length (snd (run false (fun () ->
             SI.valid_by_word_forms ~two_rounds_first:true ~ask phi))));
      if a_on then check (sprintf "b: #%d proved only when valid" k) (not (refuted phi));
      let w_on, _ = run true (fun () -> SI.words_by_pieces ~two_rounds_first:true ~ask phi) in
      let w_off, _ = run false (fun () -> SI.words_by_pieces ~two_rounds_first:true ~ask phi) in
      let same =
        match (w_on, w_off) with
        | `Proved, `Proved | `Ask_whole, `Ask_whole -> true
        | `Rest a, `Rest b -> Stdlib.( = ) a b
        | _ -> false
      in
      check (sprintf "b: #%d words_by_pieces same outcome" k) same);
  SI.word_forms_skip_repeats := saved;
  printf "word_form_repeats: %d ok, %d violations, %d repeats skipped\n%!" !ok !bad
    !SI.word_forms_repeats_skipped;
  if !bad > 0 then exit 1
