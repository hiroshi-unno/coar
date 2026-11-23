(* Does the sequence-binder instantiation of the no-unknown verdict keep its
 * contract?  When every predicate variable has been eliminated, the verdict is
 * whether the remaining constraint is valid, and a query whose quantifier binds
 * a sequence is not asked.  The coordinator may replace a premise's universal
 * over a sequence by the conjunction of its instances, and a positive
 * existential over one by the disjunction of its instances; either can only
 * make the question harder, so only a VALID answer may be read from it.  What
 * must hold, each checked below on hand-built clauses:
 *   - [instantiate c => c] is valid (asked of Z3; an undecided answer is
 *     reported apart and is not a pass), for every case including those where
 *     a binder must be left alone;
 *   - a binder at the wrong polarity (a conclusion's universal, a premise's
 *     existential) or under an [iff] is left bound;
 *   - where the instantiation applies, the result binds no sequence, so the
 *     solver interface's shape guard lets it through;
 *   - the exact split into pieces and the right-nesting of concatenations are
 *     equivalences, and the coordinator's head split ([ClausePieces]) reaches a
 *     clause's head past its premise's case splits, moves no binder, and its
 *     asker proves by all pieces, refutes by one piece's countermodel, falls
 *     back to the whole clause at an undecided piece and asks the clause whole
 *     with the switch off;
 *   - [prove_valid] answers [`Valid] only when every piece is answered valid,
 *     answers exactly [`Undecided] on an invalid clause (a countermodel of an
 *     instance is not one of the clause, so nothing refutes), skips a clause
 *     already shown valid, and asks nothing with the switch off;
 *   - the integer step: a premise's universal over integers is instantiated
 *     at the positions the clause reads (shifted by the operands in front of
 *     the read sequence) and at the elements of its unit sequences, a
 *     conclusion's universal is given a fresh variable and never instantiated,
 *     a premise no read reaches and an existential still bound after both
 *     rounds are dropped (read as false) and never assumed, every deep form
 *     implies its clause once its fresh variables are quantified, and it
 *     binds nothing;
 *   - a conclusion's sequence existential whose witness the clause never
 *     writes is proved through the partner variants;
 *   - under a node budget ([piece_max_nodes]) every form a piece gets still
 *     implies it, and no form is larger than without the budget; under a
 *     bound on the integer step's input ([piece_max_int_input_nodes]) a deep
 *     form past it is skipped and the forms built still imply the piece.
 *
 * No benchmark can state this: the formulas are the residual constraints of a
 * problem whose every unknown preprocessing eliminated, so they are built here.
 *
 * Build and run with
 *   dune build test/seq_premise_inst.exe && ./_build/default/test/seq_premise_inst.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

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

let check_invalid name phi =
  match valid phi with
  | `Invalid -> check name true
  | `Valid -> check name false
  | `Undecided ->
      incr undecided;
      printf "UND  %s\n" name

(* the asker the coordinator uses, less the budget's origin *)
let ask phi =
  if Z3Smt.Z3interface.may_not_return phi then `Unknown "not asked"
  else
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~fresh_solver:true
        ~id:None (get_fenv ())
        [ Formula.nnf_of (Formula.negate phi) ]
    with
    | `Unsat -> `Valid
    | `Sat model -> `Invalid model
    | res -> res

let binds_seq = Z3Smt.Z3interface.may_not_return
let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let t = var "t" si
let u = var "u" si
let s = var "s" si
let v = var "v" T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let fsort = T_array.mk_array_sort si T_bool.SBool
let f = var "F" fsort
let g = var "G" fsort

let read a i =
  Formula.eq (T_array.mk_select si T_bool.SBool a i) (T_bool.mk_true ())

let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b
let len = T_seq.mk_len T_int.SInt
let all_s body = Formula.mk_forall [ (Ident.Tvar "s", si) ] body
let ex_s body = Formula.mk_exists [ (Ident.Tvar "s", si) ] body

(* instantiation is a strengthening of the validity question *)
let sound name c =
  let c' = Inst.instantiate c in
  check_valid (name ^ ": instantiated => original") (Formula.mk_imply c' c);
  c'

let () =
  (* 1: a premise universal, written as an implication *)
  let c1 =
    Formula.mk_imply
      (Formula.mk_and (all_s (read f s)) (Formula.mk_true ()))
      (read f t)
  in
  let c1' = sound "premise forall (implication)" c1 in
  check "premise forall: instantiated binds no sequence" (not (binds_seq c1'));
  check_valid "premise forall: instantiated is valid" c1';
  (* 2: the same in the disjunctive form the clauses take *)
  let c2 = Formula.mk_or (ex_s (Formula.mk_neg (read f s))) (read f t) in
  let c2' = sound "premise forall (disjunctive form)" c2 in
  check "disjunctive form: binds no sequence" (not (binds_seq c2'));
  check_valid "disjunctive form: instantiated is valid" c2';
  (* 3: a conclusion universal must stay bound; instantiating it would turn
     an invalid clause into a valid one *)
  let c3 = Formula.mk_imply (read f t) (all_s (read f s)) in
  let c3' = sound "conclusion forall" c3 in
  check "conclusion forall: left bound" (binds_seq c3');
  (* 4: a premise existential must stay bound too *)
  let c4 = Formula.mk_imply (ex_s (read f s)) (read f t) in
  let c4' = sound "premise exists" c4 in
  check "premise exists: left bound" (binds_seq c4');
  (* 5: a positive existential with a witness among the clause's terms *)
  let c5 = ex_s (Formula.eq (len s) (len t)) in
  let c5' = sound "positive exists" c5 in
  check "positive exists: binds no sequence" (not (binds_seq c5'));
  check_valid "positive exists: instantiated is valid" c5';
  (* 6: under an iff, both polarities at once: left bound *)
  let c6 = Formula.mk_iff (all_s (read f s)) (read f t) in
  let c6' = sound "iff" c6 in
  check "iff: left bound" (binds_seq c6');
  (* 7: matching modulo associativity, which also binds the element variable:
     forall s v. F[s ++ unit v] => G[s], and F[(t ++ unit 1)] give G[t] *)
  let hyp =
    Formula.mk_forall
      [ (Ident.Tvar "s", si); (Ident.Tvar "v", T_int.SInt) ]
      (Formula.mk_imply (read f (cat s (unit v))) (read g s))
  in
  let c7 =
    Formula.mk_imply
      (Formula.and_of [ hyp; read f (cat t (unit (int 1))) ])
      (read g t)
  in
  let c7' = sound "matched premise" c7 in
  check "matched premise: binds no sequence" (not (binds_seq c7'));
  check_valid "matched premise: instantiated is valid" c7';
  (* 8: the same match against a differently nested chain *)
  let c8 =
    Formula.mk_imply
      (Formula.and_of
         [ hyp; read f (cat (unit (int 2)) (cat u (unit (int 1)))) ])
      (read g (cat (unit (int 2)) u))
  in
  let c8' = sound "matched premise, nested chain" c8 in
  check_valid "matched premise, nested chain: instantiated is valid"
    (Inst.right_nest_concats c8');
  (* 9: an invalid clause stays unproved, and the answer is exactly Undecided *)
  let c9 = Formula.mk_imply (all_s (read f s)) (read g t) in
  let c9' = sound "invalid clause" c9 in
  check_invalid "invalid clause: instantiated is invalid" c9';
  check "invalid clause: prove_valid says exactly Undecided"
    (Stdlib.( = ) `Undecided
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> false)
          ~ask [ c9 ]));
  check "valid clauses: prove_valid says Valid"
    (Stdlib.( = ) `Valid
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> false)
          ~ask [ c1; c7 ]));
  check "one invalid among valid: Undecided"
    (Stdlib.( = ) `Undecided
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> false)
          ~ask [ c1; c9 ]));
  (* 10: switch off, and a clause already shown valid: nothing is asked *)
  let calls = ref 0 in
  let counting phi =
    incr calls;
    ask phi
  in
  check "switch off: Undecided"
    (Stdlib.( = ) `Undecided
       (Inst.prove_valid ~enabled:false
          ~already_valid:(fun _ -> false)
          ~ask:counting [ c1 ]));
  check "switch off: nothing asked" (!calls = 0);
  check "already valid: Valid without asking"
    (Stdlib.( = ) `Valid
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> true)
          ~ask:counting [ c9 ]));
  check "already valid: nothing asked" (!calls = 0);
  (* 11: the split into pieces is an equivalence *)
  let p = read f t and q = read g t and r = read g u in
  let c11 =
    Formula.mk_or p (Formula.mk_and q (Formula.mk_and r (Formula.mk_neg p)))
  in
  let ps = Inst.pieces c11 in
  check "pieces: three pieces" (List.length ps = 3);
  check_valid "pieces: equivalent" (Formula.mk_iff (Formula.and_of ps) c11);
  (* 11b: the coordinator's head split ([ClausePieces]).  A clause
     [b /\ (p1 \/ p2) /\ ... /\ (p13 \/ p14) => c1 /\ ... /\ c5] in its
     disjunctive form, the head innermost: the premise's case splits take the
     all-or-nothing product past its bound before the head is reached, so
     [Inst.pieces] keeps the head joined in every piece, and the head split
     must still separate its five conjuncts. *)
  let module CP = Coordination.Coordinator.ClausePieces in
  let at n = read f (unit (int n)) in
  let head_atoms = List.init 5 ~f:(fun i -> at (100 + i)) in
  let head = Formula.and_of head_atoms in
  let cases =
    Formula.mk_neg (read g t)
    :: List.init 7 ~f:(fun i ->
        Formula.mk_and
          (Formula.mk_neg (at (2 * i)))
          (Formula.mk_neg (at ((2 * i) + 1))))
  in
  let c11b = List.fold_right cases ~init:head ~f:Formula.mk_or in
  let joined piece =
    List.for_all head_atoms ~f:(fun a ->
        String.is_substring (Formula.str_of piece) ~substring:(Formula.str_of a))
  in
  check "old pieces: the case splits keep the head joined"
    (List.for_all (Inst.pieces c11b) ~f:joined);
  let ps = CP.of_clause c11b in
  check "head split: no piece keeps the head joined"
    (not (List.exists ps ~f:joined));
  check "head split: at most max_pieces pieces"
    (List.length ps <= CP.max_pieces);
  check_valid "head split: equivalent" (Formula.mk_iff (Formula.and_of ps) c11b);
  check "head split: no piece has a variable the clause lacks"
    (List.for_all ps ~f:(fun p ->
         Set.is_subset (Formula.fvs_of p) ~of_:(Formula.fvs_of c11b)));
  (* a quantifier, a let and an iff are one piece each: the binder is never
     moved *)
  let kv = Ident.Tvar "k" in
  let under_forall =
    Formula.mk_forall [ (kv, T_int.SInt) ]
      (Formula.mk_and (read f t) (read g t))
  in
  check "head split: a quantified conjunction is one piece"
    (List.length (CP.of_clause under_forall) = 1);
  check "head split: an iff is one piece"
    (List.length
       (CP.of_clause (Formula.mk_iff (read f t) (Formula.mk_and (read g t) (read g u))))
    = 1);
  (* the asker: every piece valid proves, a piece invalid refutes with a
     model of the clause's negation, an undecided piece falls back to the
     whole clause, and the switch off asks the clause only, whole *)
  let asked = ref [] in
  let recording answer phi =
    asked := phi :: !asked;
    answer phi
  in
  let note _ = () in
  let valid_clause =
    Formula.mk_imply (read f t)
      (Formula.and_of [ read f t; Formula.mk_or (read f t) (read g u) ])
  in
  check "asker: valid by pieces"
    (match CP.ask_by_pieces ~enabled:true ~note ~ask:(recording ask) valid_clause
     with
    | `Valid -> true
    | _ -> false);
  check "asker: the pieces were asked, not the clause"
    (List.length !asked = 2
    && not (List.mem !asked valid_clause ~equal:Stdlib.( = )));
  asked := [];
  let invalid_clause =
    Formula.mk_imply (read f t) (Formula.and_of [ read f t; read g u ])
  in
  (match
     CP.ask_by_pieces ~enabled:true ~note ~ask:(recording ask) invalid_clause
   with
  | `Invalid model ->
      let pinned =
        Formula.and_of
        @@ List.filter_map model ~f:(fun ((x, sort), t) ->
            Option.map t ~f:(fun t -> Formula.eq (Term.mk_var x sort) t))
      in
      check_valid "asker: a piece's countermodel falsifies the clause"
        (Formula.mk_imply pinned (Formula.mk_neg invalid_clause))
  | _ -> check "asker: an invalid piece refutes" false);
  asked := [];
  (* every piece undecided: only the first is asked, then the clause *)
  let undecided_pieces phi =
    asked := phi :: !asked;
    if Stdlib.( = ) phi invalid_clause then ask phi else `Timeout
  in
  check "asker: an undecided piece falls back to the whole clause"
    (match
       CP.ask_by_pieces ~enabled:true ~note ~ask:undecided_pieces invalid_clause
     with
    | `Invalid _ ->
        List.length !asked = 2
        && Stdlib.( = ) (List.hd_exn !asked) invalid_clause
    | _ -> false);
  asked := [];
  check "asker: switch off asks the clause whole"
    (match
       CP.ask_by_pieces ~enabled:false ~note ~ask:(recording ask) valid_clause
     with
    | `Valid -> Stdlib.( = ) !asked [ valid_clause ]
    | _ -> false);
  (* 12: right-nesting is an equivalence *)
  let chain =
    cat (cat (cat (unit (int 1)) t) (T_seq.mk_empty T_int.SInt)) (unit v)
  in
  check_valid "right nesting: equivalent"
    (Formula.mk_iff (read f chain) (Inst.right_nest_concats (read f chain)));
  (* ---- the integer step and the forms asked first ---- *)
  let ivar n = var n T_int.SInt in
  let k = ivar "k" and x = ivar "x" and y = ivar "y" and a = ivar "a" in
  let a' = ivar "a'" in
  let b = var "b" si and b' = var "b'" si in
  let nth sq i = T_seq.mk_nth T_int.SInt sq i in
  let j = Ident.Tvar "j" in
  let jv = ivar "j" in
  let in_range i sq = Formula.and_of [ Formula.leq (int 0) i; Formula.lt i (len sq) ] in
  let all_j body = Formula.mk_forall [ (j, T_int.SInt) ] body in
  (* the deep form of a clause as the coordinator builds it, less the
     sequence step when the clause binds no sequence *)
  let deep c =
    Inst.instantiate_int (Evaluator.simplify (Formula.nnf_of c))
  in
  let binds_nothing phi =
    let rec go = function
      | Formula.Bind _ -> true
      | Formula.UnaryOp (_, p, _) -> go p
      | Formula.BinaryOp (_, p, q, _) -> go p || go q
      | _ -> false
    in
    not (go phi)
  in
  (* the fresh variables a deep form introduces are universal: the form
     proves the clause when it holds for every value of them *)
  let sound_deep name c c' =
    let fresh =
      Set.to_list (Set.diff (Formula.term_sort_env_of c') (Formula.term_sort_env_of c))
    in
    check_valid (name ^ ": deep form => original")
      (Formula.mk_imply (Formula.mk_forall_if_bounded fresh c') c)
  in
  (* 13: a premise universal over integers, instantiated at the conclusion's
     read after the conclusion's universal is given a fresh variable *)
  let c13 =
    Formula.mk_imply
      (all_j (Formula.mk_imply (in_range jv s) (Formula.eq (nth s jv) v)))
      (all_j (Formula.mk_imply (in_range jv s) (Formula.eq (nth s jv) v)))
  in
  let c13' = deep c13 in
  sound_deep "premise int forall" c13 c13';
  check "premise int forall: deep form binds nothing" (binds_nothing c13');
  check_valid "premise int forall: deep form is valid" c13';
  (* 14: a conclusion universal over integers must not be instantiated: the
     clause is invalid, and reading it at the premise's index 0 would make it
     look valid *)
  let c14 =
    Formula.mk_imply
      (Formula.eq (nth s (int 0)) v)
      (all_j (Formula.mk_imply (in_range jv s) (Formula.eq (nth s jv) v)))
  in
  let c14' = deep c14 in
  sound_deep "conclusion int forall" c14 c14';
  check_invalid "conclusion int forall: deep form stays invalid" c14';
  check "conclusion int forall: prove_valid says exactly Undecided"
    (Stdlib.( = ) `Undecided
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> false)
          ~ask [ c14 ]));
  (* 15: the relevance filter keeps the instance the proof needs (the
     premise over [s] at [k + 1]) and drops the premise over [t], which no
     read of the clause reaches *)
  let c15 =
    Formula.mk_imply
      (Formula.and_of
         [
           all_j (Formula.mk_imply (in_range jv s) (Formula.eq (nth s jv) v));
           all_j (Formula.mk_imply (in_range jv t) (Formula.eq (nth t jv) (int 1)));
         ])
      (Formula.mk_imply
         (in_range (T_int.mk_add k (int 1)) s)
         (Formula.eq (nth s (T_int.mk_add k (int 1))) v))
  in
  let c15' = deep c15 in
  sound_deep "relevance filter" c15 c15';
  check "relevance filter: deep form binds nothing" (binds_nothing c15');
  check_valid "relevance filter: deep form is valid" c15';
  (* 16: an index shifted by an operand in front, [nth (unit v ++ s) k] for
     [1 <= k], needs the premise at [k - len (unit v)] *)
  let c16 =
    Formula.mk_imply
      (all_j (Formula.mk_imply (in_range jv s) (Formula.eq (nth s jv) v)))
      (Formula.mk_imply
         (Formula.and_of
            [ Formula.leq (int 1) k; Formula.lt k (len (cat (unit v) s)) ])
         (Formula.eq (nth (cat (unit v) s) k) v))
  in
  let c16' = deep c16 in
  sound_deep "shifted index" c16 c16';
  check_valid "shifted index: deep form is valid"
    (Evaluator.rewrite_seq_read_over_concat c16');
  (* 17: an element variable, instantiated at the elements of the clause's
     unit sequences (read at a symbolic index, which the simplifier cannot
     fold away) *)
  let c17 =
    Formula.mk_imply
      (Formula.mk_forall
         [ (Ident.Tvar "e", T_int.SInt) ]
         (Formula.mk_imply
            (Formula.and_of
               [ Formula.eq k (int 0); Formula.eq (nth (unit (ivar "e")) k) x ])
            (Formula.lt (ivar "e") (int 100))))
      (Formula.mk_imply
         (Formula.and_of [ Formula.eq k (int 0); Formula.eq (nth (unit y) k) x ])
         (Formula.lt y (int 100)))
  in
  let c17' = deep c17 in
  sound_deep "element variable" c17 c17';
  check_valid "element variable: deep form is valid" c17';
  (* 19: a premise no read of the clause reaches has no instance, and it is
     then DROPPED (read as false in the disjunctive form), never assumed: the
     clause is invalid and its deep form must stay so *)
  let c19 =
    Formula.mk_imply
      (all_j (Formula.eq (nth t jv) (int 1)))
      (Formula.eq (nth s k) (int 1))
  in
  let c19' = deep c19 in
  sound_deep "unreached premise" c19 c19';
  check_invalid "unreached premise: deep form stays invalid" c19';
  (* 20: an existential still bound after both rounds (nested in a
     conclusion's existential) is dropped too, never read as true *)
  let c20 =
    Formula.mk_imply
      (Formula.eq (nth s k) (int 1))
      (Formula.mk_exists [ (j, T_int.SInt) ]
         (Formula.and_of
            [
              Formula.eq (nth s jv) (int 1);
              Formula.mk_exists
                [ (Ident.Tvar "i", T_int.SInt) ]
                (Formula.eq (nth s (ivar "i")) (int 6));
            ]))
  in
  let c20' = deep c20 in
  sound_deep "nested existential" c20 c20';
  check "nested existential: deep form binds nothing" (binds_nothing c20');
  (* 18: a conclusion existential over a sequence witnessed only by a term
     the clause never writes, [unit a' ++ b'], built from the partners of
     [a] and [b] *)
  let c18 =
    Formula.mk_imply
      (Formula.and_of
         [
           Formula.eq (len b) (len b');
           all_j
             (Formula.mk_imply (in_range jv b)
                (Formula.eq (nth b jv) (T_int.mk_mul (int 10) (nth b' jv))));
           Formula.eq a (T_int.mk_mul (int 10) a');
         ])
      (ex_s
         (Formula.and_of
            [
              Formula.eq (len s) (len (cat (unit a) b));
              Formula.mk_forall [ (Ident.Tvar "k2", T_int.SInt) ]
                (Formula.mk_imply
                   (in_range (ivar "k2") s)
                   (Formula.eq
                      (nth (cat (unit a) b) (ivar "k2"))
                      (T_int.mk_mul (int 10) (nth s (ivar "k2")))));
            ]))
  in
  check "partners: unit a' ++ b' is offered"
    (List.mem (Inst.partner_variants c18) (cat (unit a') b') ~equal:Stdlib.( = ));
  check "partners: prove_valid says Valid"
    (Stdlib.( = ) `Valid
       (Inst.prove_valid ~enabled:true
          ~already_valid:(fun _ -> false)
          ~ask [ c18 ]));
  check "partners: both deep forms bind nothing"
    (List.for_all (Inst.deep_forms c18) ~f:(fun form ->
         binds_nothing (Lazy.force form)));
  (* [piece_max_nodes] ([zero_unknown.seq_instantiation.max_nodes]): every form
     [piece_forms] builds under a node budget is still a strengthening of the
     piece, no budget builds the forms the unbounded call builds, and a budget
     never makes a form larger *)
  let size = Formula.ast_size in
  let forms_with budget c =
    Inst.piece_max_nodes := budget;
    let fs =
      List.filter_map (Inst.piece_forms c) ~f:(fun f -> Lazy.force f)
    in
    Inst.piece_max_nodes := None;
    fs
  in
  List.iteri [ c1; c7; c13; c18 ] ~f:(fun k c ->
      let unbounded = forms_with None c in
      (* up to the names of the fresh variables a deep form draws *)
      check
        (sprintf "node budget %d: no budget builds the unbounded forms" k)
        (List.equal Int.equal
           (List.map unbounded ~f:size)
           (List.map (forms_with None c) ~f:size));
      List.iter [ 1; 50 ] ~f:(fun n ->
          let bounded = forms_with (Some n) c in
          List.iteri bounded ~f:(fun i f ->
              sound_deep
                (sprintf "node budget %d, clause %d, form %d" n k i)
                c f);
          check
            (sprintf "node budget %d, clause %d: no form larger than unbounded"
               n k)
            (List.length bounded = List.length unbounded
            && List.for_all2_exn bounded unbounded ~f:(fun b u ->
                   size b <= size u))));
  (* [piece_max_int_input_nodes]: a deep form whose integer step's input is
     past the bound is skipped (forced to [None]), the other forms are built
     as without it, and no bound leaves every form built *)
  let forms_int budget c =
    Inst.piece_max_int_input_nodes := budget;
    let fs = List.map (Inst.piece_forms c) ~f:Lazy.force in
    Inst.piece_max_int_input_nodes := None;
    fs
  in
  List.iteri [ c13; c18 ] ~f:(fun k c ->
      let all = forms_int None c in
      let tiny = forms_int (Some 1) c in
      let large = forms_int (Some 1_000_000) c in
      check (sprintf "int-input bound, clause %d: same number of forms" k)
        (List.length tiny = List.length all && List.length large = List.length all);
      check (sprintf "int-input bound, clause %d: a tiny bound skips some form" k)
        (List.count tiny ~f:Option.is_none > List.count all ~f:Option.is_none);
      check
        (sprintf "int-input bound, clause %d: a large bound skips none extra" k)
        (List.count large ~f:Option.is_none = List.count all ~f:Option.is_none);
      List.iteri tiny ~f:(fun i f ->
          Option.iter f ~f:(fun f ->
              sound_deep (sprintf "int-input bound, clause %d, form %d" k i) c f)));
  printf "seq_premise_inst: %d ok, %d violations, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
