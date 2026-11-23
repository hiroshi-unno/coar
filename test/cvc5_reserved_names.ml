(* With [zero_unknown.external.cvc5_spelling.rename_reserved_symbols], is a datatype constructor the input
 * names like one of cvc5's own symbols ([tuple], the unit type of a
 * Rust-derived input) renamed uniformly before the text goes to cvc5, so
 * that cvc5 reads the question instead of refusing it?
 *
 * Without the switch the text keeps [tuple] and cvc5 answers with a parse
 * error (no proof); with it every occurrence (quoted or not, in the
 * declaration, a tester and a term) becomes one fresh name that no token of
 * the text spells, the rest of the text is unchanged, and cvc5 proves the
 * unsatisfiable question.  A text that declares no such symbol is unchanged
 * either way.  Needs [./cvc5] (or cvc5 on PATH), as the retries do.
 *
 * Build and run with
 *   dune build test/cvc5_reserved_names.exe && ./_build/default/test/cvc5_reserved_names.exe *)

open Core
module C = PCSatCommon.Cvc5Proof

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let text =
  "(set-logic ALL)\n\
   (declare-datatypes ((U 0)) (((tuple))))\n\
   (declare-fun s () (Seq U))\n\
   (declare-fun tuple_cvc5_0 () Int)\n\
   (assert (and (= (seq.len s) 1) ((_ is tuple) (seq.nth s 0)) (not (= \
   (seq.nth s 0) |tuple|)) (= tuple_cvc5_0 0)))\n"

let plain =
  "(set-logic ALL)\n(declare-fun x () Int)\n(assert (and (> x 0) (< x 0)))\n"

let () =
  C.rename_reserved := false;
  let off = C.cvc5_text text in
  check "off: the text is kept"
    (Option.equal String.equal off (Some (text ^ "(check-sat)\n")));
  (* cvc5 1.0.4 predefines [tuple] and refuses the text at parse; newer
     releases (1.4.2) read it, so without the renaming the question is proved
     exactly when this cvc5 does not predefine the symbol *)
  let accepts_tuple =
    C.unsat_within ~ms:5000
      (Option.value_exn
         (C.cvc5_text
            "(set-logic ALL)\n\
             (declare-datatypes ((U 0)) (((tuple))))\n\
             (declare-fun u () U)\n\
             (assert (not (= u tuple)))\n"))
  in
  printf "     this cvc5 %s the symbol tuple\n"
    (if accepts_tuple then "does not predefine" else "predefines");
  check "off: proved exactly when cvc5 does not predefine tuple"
    (Bool.equal accepts_tuple
       (C.unsat_within ~ms:5000 (Option.value_exn off)));
  C.rename_reserved := true;
  let on = Option.value_exn (C.cvc5_text text) in
  check "on: no token tuple left"
    (not
       (List.exists
          (String.split_on_chars on ~on:[ ' '; '('; ')'; '|'; '\n' ])
          ~f:(String.equal "tuple")));
  check "on: renamed to a name the text does not spell"
    (String.is_substring on ~substring:"tuple_cvc5_1"
    && not (String.is_substring on ~substring:"((_ is tuple_cvc5_0)"));
  check "on: cvc5 proves it"
    (C.unsat_within ~trace:(fun l -> printf "     cvc5: %s\n" l) ~ms:10000 on);
  check "on: a text without the symbol is unchanged"
    (Option.equal String.equal (C.cvc5_text plain)
       (Some (plain ^ "(check-sat)\n")));
  (* cvc5 1.4.2 refuses a constructor named like an operator of its nullable
     sorts ([nullable.some]) and a selector named [nullable.val]; 1.0.4 reads
     both.  On, both are renamed and the question is proved by either. *)
  let nullable =
    "(set-logic ALL)\n\
     (declare-datatypes ((N 0)) (((nullable.some (nullable.val Int)))))\n\
     (declare-fun u () N)\n\
     (assert (not (= u (nullable.some (nullable.val u)))))\n"
  in
  let on_n = Option.value_exn (C.cvc5_text nullable) in
  check "on: no token nullable.some or nullable.val left"
    (not
       (List.exists
          (String.split_on_chars on_n ~on:[ ' '; '('; ')'; '|'; '\n' ])
          ~f:(fun t ->
            String.equal t "nullable.some" || String.equal t "nullable.val")));
  check "on: cvc5 proves the nullable-named question"
    (C.unsat_within ~trace:(fun l -> printf "     cvc5: %s\n" l) ~ms:10000 on_n);
  C.rename_reserved := false;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
