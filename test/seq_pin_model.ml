(* Does the model-read length pin of the zero-unknown refutation path
 * ([zero_unknown.pins.seq_lengths (Length_pin from_model)]) keep its contract?  Beside the
 * fixed lengths 0, 1, 2 given to every free sequence at once, the refuter may
 * read one length per sequence from a model of the quantifier-free relaxation
 * of the negation and ask the negation strengthened by those length equations.
 * What must hold, each on hand-built clauses:
 *   - every length-pinned negation IMPLIES the negation of the clauses and the
 *     pinned lengths (asked of Z3 as validity);
 *   - the relaxation is implied by the negation (every countermodel is among
 *     its models), so the lengths of any countermodel are offered;
 *   - lengths are read clause by clause, so a valid clause whose relaxation
 *     every point satisfies does not hide the next clause's lengths;
 *   - a constraint refuted only at lengths that differ per sequence (5 and 6),
 *     or only at a length the quantified part needs and the quantifier-free
 *     part fixes (10), is refuted with the guess and not without it, and the
 *     countermodel returned falsifies the clauses;
 *   - a length above 32 is not pinned, and a valid constraint gets nothing even
 *     from a guess that claims a length: the guess is only ever read for
 *     lengths, and a wrong one costs a question, never an answer;
 *   - without a guess the refuter asks what it asked before.
 *
 * Build and run with
 *   dune build test/seq_pin_model.exe && ./_build/default/test/seq_pin_model.exe *)

open Core
open Ast
open Ast.LogicOld
module Pin = Coordination.Coordinator.NoUnknownSeqPin

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let check_valid name phi =
  match valid phi with
  | `Valid -> check name true
  | `Invalid -> check name false
  | `Undecided ->
      incr undecided;
      printf "UND  %s\n" name

let ask psi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) [ psi ]
  with
  | `Sat model -> Some model
  | _ -> None

let si = T_seq.SSeq T_int.SInt
let s = Term.mk_var (Ident.Tvar "s") si
let t = Term.mk_var (Ident.Tvar "t") si
let i = Ident.Tvar "i"
let len = T_seq.mk_len T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let falsifies clauses model =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.filter_map model ~f:(fun ((x, _), v) ->
        Option.map v ~f:(fun v -> (x, v)))
  in
  Stdlib.( = ) `Valid
    (valid (Formula.negate (Formula.subst sub (Formula.and_of clauses))))

(* the relaxation is implied by the negation, and the pinned negation built
   from the relaxation's model implies the negation and the lengths *)
let check_shapes name clauses =
  match Pin.length_guess_query clauses with
  | None -> check (name ^ ": has a sequence to pin") false
  | Some (q, named) -> (
      (* the fresh length names are existential in the relaxation; the
         negation implies it with them defined *)
      check_valid
        (name ^ ": negation => relaxation")
        (Formula.mk_imply
           (Formula.and_of
              (Formula.negate (Formula.and_of clauses)
              :: List.map named ~f:(fun (x, se, n) ->
                  Formula.eq
                    (Term.mk_var n T_int.SInt)
                    (T_seq.mk_len se (Term.mk_var x (T_seq.SSeq se))))))
           q);
      match ask q with
      | None -> ()
      | Some m -> (
          let pins = Pin.lengths_of_model named m in
          match Pin.length_pinned_negation pins clauses with
          | None -> ()
          | Some psi ->
              check_valid
                (name ^ ": pinned negation => negation")
                (Formula.mk_imply psi (Formula.negate (Formula.and_of clauses)));
              List.iter pins ~f:(fun (x, se, k) ->
                  check_valid
                    (sprintf "%s: pinned negation => len %s = %d" name
                       (Ident.name_of_tvar x) k)
                    (Formula.mk_imply psi
                       (Formula.eq
                          (T_seq.mk_len se (Term.mk_var x (T_seq.SSeq se)))
                          (int k))))))

let refuted name clauses =
  match Pin.refute ~guess:ask ~enabled:true ~ask clauses with
  | None -> check (name ^ ": refuted with the guess") false
  | Some m ->
      check (name ^ ": refuted with the guess") true;
      check (name ^ ": countermodel falsifies the clauses") (falsifies clauses m)

let () =
  (* 1: invalid only at len s = 5 and len t = 6 *)
  let c1 =
    [ Formula.or_of [ Formula.neq (len s) (int 5); Formula.neq (len t) (int 6) ] ]
  in
  check_shapes "5 and 6" c1;
  refuted "5 and 6" c1;
  check "5 and 6: nothing without the guess"
    (Option.is_none (Pin.refute ~enabled:true ~ask c1));
  (* 2: a quantified part and a length the quantifier-free part fixes:
     (forall i. 0 <= i < len s => s[i] >= 0) \/ len s <> 10 is refuted by a
     sequence of ten elements one of which is negative *)
  let iv = Term.mk_var i T_int.SInt in
  let c2 =
    [
      Formula.or_of
        [
          Formula.forall
            [ (i, T_int.SInt) ]
            (Formula.or_of
               [
                 Formula.lt iv (int 0);
                 Formula.geq iv (len s);
                 Formula.geq (nth s iv) (int 0);
               ]);
          Formula.neq (len s) (int 10);
        ];
    ]
  in
  check_shapes "ten, quantified" c2;
  refuted "ten, quantified" c2;
  check "ten, quantified: nothing without the guess"
    (Option.is_none (Pin.refute ~enabled:true ~ask c2));
  (* 2b: two clauses, the first valid with a relaxation every point satisfies
     (its negation is quantified through and through), the second the 5-and-6
     clause: a model of the conjunction's relaxation may take the first
     clause's disjunct and say nothing about s and t, so the lengths are read
     clause by clause *)
  let u = Term.mk_var (Ident.Tvar "u") si in
  let jv = Term.mk_var (Ident.Tvar "j") T_int.SInt in
  let c2b =
    [
      Formula.forall
        [ (Ident.Tvar "j", T_int.SInt) ]
        (Formula.or_of
           [
             Formula.lt jv (int 0);
             Formula.geq jv (len u);
             Formula.eq (nth u jv) (nth u jv);
           ]);
    ]
    @ c1
  in
  refuted "a valid clause first, then 5 and 6" c2b;
  (* 3: a length above the bound is not pinned *)
  let c3 = [ Formula.neq (len s) (int 40) ] in
  (match Pin.length_guess_query c3 with
  | None -> check "40: has a sequence" false
  | Some (q, named) ->
      check "40: not pinned"
        (match ask q with
        | None -> false
        | Some m -> List.is_empty (Pin.lengths_of_model named m)));
  check "40: nothing said"
    (Option.is_none (Pin.refute ~guess:ask ~enabled:true ~ask c3));
  (* 4: a valid constraint with a guess that claims len s = 3 (a model of
     something else entirely): the pinned negation is asked and says nothing *)
  let c4 = [ Formula.geq (len s) (int 0) ] in
  (* the guess claims 3 for the fresh length variable of the query it is
     given (its one free integer variable) *)
  let pinned_asked = ref false in
  let liar q =
    List.find_map (Set.to_list (Formula.term_sort_env_of q)) ~f:(function
      | n, T_int.SInt -> Some [ ((n, T_int.SInt), Some (int 3)) ]
      | _ -> None)
  in
  check "valid, lying guess: nothing said"
    (Option.is_none
       (Pin.refute ~guess:liar ~enabled:true
          ~ask:(fun psi ->
            (* the first question is the one pinned to the claimed length *)
            if
              Stdlib.( = ) `Valid
                (valid (Formula.mk_imply psi (Formula.eq (len s) (int 3))))
            then pinned_asked := true;
            ask psi)
          c4));
  check "valid, lying guess: the negation pinned to len s = 3 was asked"
    !pinned_asked;
  (* 5: no guess: exactly the fixed lengths are asked *)
  let calls = ref 0 in
  ignore
    (Pin.refute ~enabled:true
       ~ask:(fun psi ->
         incr calls;
         ask psi)
       c3);
  check "no guess: one question per fixed length"
    (!calls = List.length Pin.lengths);
  let calls = ref 0 in
  check "switch off: nothing asked, guess included"
    (Option.is_none
       (Pin.refute ~enabled:false
          ~guess:(fun q ->
            incr calls;
            ask q)
          ~ask:(fun psi ->
            incr calls;
            ask psi)
          c1)
    && !calls = 0);
  printf "%d ok, %d failed, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
