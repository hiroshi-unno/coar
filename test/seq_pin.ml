(* Does the sequence-length strengthening of the no-unknown refutation path
 * keep its contract?  When every predicate variable has been eliminated, the
 * remaining constraint is refuted by a model of its negation; the coordinator
 * may then fix each free sequence to a literal [unit c1 ++ ... ++ unit ck] of
 * length 0, 1 or 2 and look for a model of that stronger formula.  What must
 * hold, each checked below on hand-built clauses:
 *   - every strengthened negation IMPLIES the negation of the clauses, and
 *     implies [seq.len s = k] for each pinned [s] (asked of Z3 as validity; an
 *     undecided answer is reported apart and is not a pass);
 *   - a countermodel the refuter returns falsifies the clauses once its values
 *     are substituted;
 *   - the refuter says nothing ([None]) both on a valid constraint and on an
 *     invalid one whose countermodels all have a length it does not try, so
 *     its silence can never be read as validity;
 *   - a name used at a sequence sort in one clause and at another sort in
 *     another is not pinned, and a bound sequence is left bound;
 *   - with the switch off, nothing is asked at all.
 *
 * No benchmark can state this: the formulas are the residual constraints of a
 * problem whose every unknown preprocessing eliminated, which nothing prints,
 * so they are built here.
 *
 * Build and run with
 *   dune build test/seq_pin.exe && ./_build/default/test/seq_pin.exe *)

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
let i = Term.mk_var (Ident.Tvar "i") T_int.SInt
let len = T_seq.mk_len T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

(* the clauses' negation is implied by every strengthening, which also fixes
   the length of every sequence it pins *)
let check_strengthenings name ?(pinned = []) clauses =
  List.iter Pin.lengths ~f:(fun k ->
      match
        try Ok (Pin.strengthened_negation ~length:k clauses)
        with e -> Error (Exn.to_string e)
      with
      | Error e -> check (sprintf "%s k=%d raised %s" name k e) false
      | Ok None -> check (sprintf "%s k=%d has something to pin" name k) false
      | Ok (Some psi) ->
          check_valid
            (sprintf "%s k=%d: strengthening => negation" name k)
            (Formula.mk_imply psi (Formula.negate (Formula.and_of clauses)));
          List.iter pinned ~f:(fun v ->
              check_valid
                (sprintf "%s k=%d: strengthening => len %s = %d" name k
                   (Term.str_of v) k)
                (Formula.mk_imply psi (Formula.eq (len v) (int k)))))

(* the model's values, substituted into the clauses, falsify them *)
let falsifies clauses model =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.filter_map model ~f:(fun ((x, _), v) ->
        Option.map v ~f:(fun v -> (x, v)))
  in
  Stdlib.( = ) `Valid
    (valid (Formula.negate (Formula.subst sub (Formula.and_of clauses))))

let counting_ask calls psi =
  incr calls;
  ask psi

let () =
  (* 1: refuted at length 1 only *)
  let c1 = [ Formula.neq (len s) (int 1) ] in
  check_strengthenings "len s <> 1" ~pinned:[ s ] c1;
  (match Pin.refute ~enabled:true ~ask c1 with
  | None -> check "len s <> 1 is refuted" false
  | Some m -> check "len s <> 1: countermodel falsifies it" (falsifies c1 m));
  (* 2: invalid, but only at length 5, which is not tried *)
  let c2 = [ Formula.neq (len s) (int 5) ] in
  check "len s <> 5 (invalid at 5 only): nothing said"
    (Option.is_none (Pin.refute ~enabled:true ~ask c2));
  (* 3: valid *)
  let c3 = [ Formula.geq (len s) (int 0) ] in
  check_strengthenings "len s >= 0" ~pinned:[ s ] c3;
  check "len s >= 0 (valid): nothing said"
    (Option.is_none (Pin.refute ~enabled:true ~ask c3));
  (* 4: a read at a symbolic index; refuted by a one-element sequence holding a
     negative number *)
  let c4 =
    [
      Formula.or_of
        [
          Formula.lt i (int 0);
          Formula.geq i (len s);
          Formula.geq (nth s i) (int 0);
        ];
    ]
  in
  check_strengthenings "read of s at i" ~pinned:[ s ] c4;
  (match Pin.refute ~enabled:true ~ask c4 with
  | None -> check "read of s at i is refuted" false
  | Some m -> check "read of s at i: countermodel falsifies it" (falsifies c4 m));
  (* 5: two clauses sharing two sequences; refuted only when both are
     non-empty and different at 0 *)
  let c5 =
    [
      Formula.or_of [ Formula.eq (len s) (int 0); Formula.eq (len t) (int 0) ];
      Formula.or_of
        [
          Formula.eq (nth s (int 0)) (nth t (int 0));
          Formula.neq (len s) (len t);
        ];
    ]
  in
  check_strengthenings "two sequences, two clauses" ~pinned:[ s; t ] c5;
  (match Pin.refute ~enabled:true ~ask c5 with
  | None -> check "two sequences, two clauses: refuted" false
  | Some m ->
      check "two sequences, two clauses: countermodel falsifies them"
        (falsifies c5 m));
  (* 6: one name at two sorts is not pinned *)
  let x_seq = Term.mk_var (Ident.Tvar "x0") si in
  let x_int = Term.mk_var (Ident.Tvar "x0") T_int.SInt in
  let c6 = [ Formula.neq (len x_seq) (int 1); Formula.geq x_int (int 0) ] in
  check "a name at two sorts is not pinned"
    (match
       try Ok (Pin.strengthened_negation ~length:1 c6) with e -> Error e
     with
    | Ok None -> true
    | _ -> false);
  (* 7: a bound sequence stays bound; only the free one is pinned *)
  let u = Ident.Tvar "u" in
  let c7 =
    [
      Formula.or_of
        [
          Formula.forall
            [ (u, si) ]
            (Formula.geq (len (Term.mk_var u si)) (len t));
          Formula.eq (len t) (int 1);
        ];
    ]
  in
  check_strengthenings "bound u, free t" ~pinned:[ t ] c7;
  check "bound u, free t: only t is pinned"
    (List.equal
       (fun (x, _) (y, _) -> Ident.tvar_equal x y)
       (Pin.free_sequences (Formula.and_of c7))
       [ (Ident.Tvar "t", T_int.SInt) ]);
  (* 8: the switch *)
  let calls = ref 0 in
  check "switch off: nothing said"
    (Option.is_none (Pin.refute ~enabled:false ~ask:(counting_ask calls) c1));
  check "switch off: nothing asked" (!calls = 0);
  calls := 0;
  ignore (Pin.refute ~enabled:true ~ask:(counting_ask calls) c2);
  check "switch on: at most one query per length"
    (!calls = List.length Pin.lengths);
  calls := 0;
  ignore
    (Pin.refute ~enabled:true ~ask:(counting_ask calls)
       [ Formula.geq i (int 0) ]);
  check "no free sequence: nothing asked" (!calls = 0);
  (* 9: [askable]: a question it rejects is never handed to [ask], and a
     refutation that needs only questions it accepts is still found *)
  let seen = ref [] in
  let recording psi =
    seen := psi :: !seen;
    ask psi
  in
  let reject_all _ = false in
  check "askable rejecting everything: nothing said"
    (Option.is_none
       (Pin.refute ~enabled:true ~askable:reject_all ~ask:recording c1));
  check "askable rejecting everything: nothing asked" (List.is_empty !seen);
  seen := [];
  let accepted = ref 0 in
  let accept_all _ =
    incr accepted;
    true
  in
  (match Pin.refute ~enabled:true ~askable:accept_all ~ask:recording c1 with
  | Some m ->
      check "askable accepting everything: len s <> 1 still refuted"
        (falsifies c1 m)
  | None -> check "askable accepting everything: len s <> 1 still refuted" false);
  check "askable is consulted once per question asked"
    (!accepted = List.length !seen);
  (* a quantified question over a sequence, the shape the ladder's switch
     rejects ([may_not_return]), next to a quantifier-free clause: only the
     questions [askable] accepts reach [ask] *)
  seen := [];
  let w = Ident.Tvar "w" in
  let c9 =
    [
      Formula.or_of
        [
          Formula.exists [ (w, si) ] (Formula.lt (len (Term.mk_var w si)) (int 0));
          Formula.neq (len s) (int 2);
        ];
    ]
  in
  let shape q = not (Z3Smt.Z3interface.may_not_return q) in
  let r = Pin.refute ~enabled:true ~askable:shape ~ask:recording c9 in
  check "askable by shape: no rejected question asked"
    (List.for_all !seen ~f:shape);
  (* the clause is refuted at length 2, but each of its pinned negations
     binds [w] universally *)
  check "askable by shape: the quantified clause is not refuted" (Option.is_none r);
  check "without askable: the same clause is asked"
    (let calls = ref 0 in
     ignore (Pin.refute ~enabled:true ~ask:(counting_ask calls) c9);
     !calls > 0);
  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
