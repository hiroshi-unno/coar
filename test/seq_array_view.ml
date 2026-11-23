(* Is a positive existential over an array of sort [Int -> E] instantiated at
 * the array views [lambda k. seq.nth s k] of the piece's ground sequences of
 * sort [Seq E] exactly when the switch
 * (coordinator field zero_unknown.candidates.seq_array_view) is on, and
 * is every form built that way a strengthening of its piece?  The piece
 *   len x0 != 2 \/ nth x0 0 != c \/ nth x0 1 != c + 1
 *     \/ exists it : Int -> Int. it[0] = c /\ it[1] = c + 1
 * is valid with [it] the sequence [x0] read as an array, a term the piece
 * never writes.  Checked below:
 *   - switch off: the instantiated piece still binds [it], and the result is
 *     the same with the switch on for pieces with no such binder;
 *   - switch on: the instantiated piece binds no array, Z3 proves it valid,
 *     and Z3 proves it implies the piece (each instance implies the
 *     existential);
 *   - a view is a lambda of the binder's sort over a pool sequence, its
 *     binder fresh (not free and not bound anywhere else in the piece), and
 *     the instantiated piece reads it without the array (read over write
 *     and beta reduction, an equivalence Z3 confirms under a binder);
 *   - a piece whose existential the view does not witness ([it[0] = c + 5])
 *     is instantiated and not proved;
 *   - not instantiated: an array existential at negative polarity, a
 *     universal at either polarity, an index sort other than [Int], and an
 *     element sort no pool sequence has.
 *
 * Build and run with
 *   dune build test/seq_array_view.exe && ./_build/default/test/seq_array_view.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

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
let asrt = T_array.mk_array_sort isrt isrt
let int n = T_int.mk_int (Z.of_int n)
let x0 = Term.mk_var (Ident.Tvar "x0") ssrt
let c = Term.mk_var (Ident.Tvar "c") isrt
let tit = Ident.Tvar "it"
let it = Term.mk_var tit asrt
let rd a i = T_array.mk_select isrt isrt a i
let nth s i = T_seq.mk_nth isrt s i
let fenv = Map.Poly.empty
let timeout = Some 5000

let premise_disjuncts =
  [
    Formula.neq (T_seq.mk_len isrt x0) (int 2);
    Formula.neq (nth x0 (int 0)) c;
    Formula.neq (nth x0 (int 1)) (T_int.mk_add c (int 1));
  ]

let goal_body off =
  Formula.mk_and
    (Formula.eq (rd it (int 0)) (T_int.mk_add c (int off)))
    (Formula.eq (rd it (int 1)) (T_int.mk_add c (int 1)))

let piece_of goal = Formula.or_of (premise_disjuncts @ [ goal ])
let piece = piece_of (Formula.mk_exists [ (tit, asrt) ] (goal_body 0))
let wrong = piece_of (Formula.mk_exists [ (tit, asrt) ] (goal_body 5))

(* whether [phi] binds a variable of an array sort *)
let binds_array phi =
  let rec go = function
    | Formula.Bind (_, senv, body, _) ->
        List.exists senv ~f:(fun (_, s) -> T_array.is_sarray s) || go body
    | Formula.UnaryOp (_, p, _) -> go p
    | Formula.BinaryOp (_, p, q, _) -> go p || go q
    | _ -> false
  in
  go phi

let lambdas phi =
  Set.to_list (Formula.filtered_terms_of phi ~f:T_array.is_lambda)

let valid phi =
  match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
  | `Valid -> true
  | _ -> false

let inst ~switch phi =
  Inst.seq_array_view_candidates := switch;
  let r = Inst.instantiate phi in
  Inst.seq_array_view_candidates := false;
  r

let () =
  print_endline "=== switch off";
  let off = inst ~switch:false piece in
  check "the array existential stays bound" (binds_array off);
  let plain = piece_of (Formula.eq (nth x0 (int 0)) c) in
  check "a piece without an array binder: the same form on and off"
    (String.equal
       (Formula.str_of (inst ~switch:false plain))
       (Formula.str_of (inst ~switch:true plain)));

  print_endline "=== switch on";
  let on = inst ~switch:true piece in
  check "no array binder is left" (not (binds_array on));
  check "the reads of the view are written without the array"
    (List.is_empty (lambdas on));
  let views = Inst.array_view_candidates ~pool:[ x0 ] isrt in
  check "a view is offered" (not (List.is_empty views));
  check "every view is a lambda of the binder's sort over a pool sequence"
    (List.for_all views ~f:(function
      | Term.FunApp (T_array.ALambda ((k, si), se), [ body ], _) as v ->
          Stdlib.( = ) si isrt && Stdlib.( = ) se isrt
          && Stdlib.( = ) (Term.sort_of v) asrt
          && Stdlib.( = ) body (nth x0 (Term.mk_var k isrt))
      | _ -> false));
  check "every view's binder is fresh"
    (List.for_all views ~f:(function
      | Term.FunApp (T_array.ALambda ((k, _), _), _, _) ->
          (not (Set.mem (Formula.tvs_of piece) k))
          && not (String.equal (Ident.name_of_tvar k) "it")
      | _ -> false));
  (* read over write and beta reduction keep the meaning, under a binder too *)
  let ti = Ident.Tvar "i" in
  let iv = Term.mk_var ti isrt in
  List.iter views ~f:(fun v ->
      let stored = T_array.mk_store isrt isrt v (int 0) c in
      let phi =
        Formula.mk_forall [ (ti, isrt) ]
          (Formula.or_of
             [
               Formula.eq (rd stored iv) (nth x0 iv);
               Formula.eq (rd stored (T_int.mk_add iv (int 1))) c;
             ])
      in
      let r = Inst.reduce_view_reads phi in
      check "the rewritten reads have no array left" (List.is_empty (lambdas r));
      check "the rewrite is an equivalence (Z3)"
        (valid (Formula.mk_iff phi r)));
  check "the instantiated piece is proved valid" (valid on);
  check "the instantiated piece implies the piece"
    (valid (Formula.mk_imply on piece));

  print_endline "=== a view that does not witness the existential";
  let w = inst ~switch:true wrong in
  check "instantiated" (not (binds_array w));
  check "not proved" (not (valid w));
  check "and still implies its piece" (valid (Formula.mk_imply w wrong));

  print_endline "=== what is not instantiated";
  let neg =
    Formula.or_of
      (premise_disjuncts
      @ [ Formula.mk_neg (Formula.mk_exists [ (tit, asrt) ] (goal_body 0)) ])
  in
  check "an existential at negative polarity" (binds_array (inst ~switch:true neg));
  let univ = piece_of (Formula.mk_forall [ (tit, asrt) ] (goal_body 0)) in
  check "a universal at positive polarity" (binds_array (inst ~switch:true univ));
  let premise =
    Formula.or_of
      (premise_disjuncts
      @ [ Formula.mk_neg (Formula.mk_forall [ (tit, asrt) ] (goal_body 0)) ])
  in
  check "a universal at negative polarity (a premise; only existentials are offered views)"
    (binds_array (inst ~switch:true premise));
  let bsrt = T_array.mk_array_sort T_bool.SBool isrt in
  let tb = Ident.Tvar "ib" in
  let bidx =
    piece_of
      (Formula.mk_exists [ (tb, bsrt) ]
         (Formula.eq
            (T_array.mk_select T_bool.SBool isrt (Term.mk_var tb bsrt)
               (T_bool.mk_true ()))
            c))
  in
  check "an index sort other than Int" (binds_array (inst ~switch:true bidx));
  let rsrt = T_array.mk_array_sort isrt T_bool.SBool in
  let tr = Ident.Tvar "ir" in
  let relt =
    piece_of
      (Formula.mk_exists [ (tr, rsrt) ]
         (Formula.eq
            (T_array.mk_select isrt T_bool.SBool (Term.mk_var tr rsrt) (int 0))
            (T_bool.mk_true ())))
  in
  check "an element sort no pool sequence has"
    (binds_array (inst ~switch:true relt));

  (* a view reads its sequence at every index, and the axioms of the array
     theory do not make every function an array (the arrays differing from a
     constant at finitely many indices are a model), so a view is offered
     only guarded by a bounded range the body reads the binder in, with a
     fresh array outside it *)
  print_endline "=== views only over a bounded range";
  let ti = Ident.Tvar "i" in
  let iv = Term.mk_var ti isrt in
  let everywhere =
    Formula.mk_exists [ (tit, asrt) ]
      (Formula.mk_forall [ (ti, isrt) ] (Formula.eq (rd it iv) (nth x0 iv)))
  in
  let u = inst ~switch:true (piece_of everywhere) in
  check "read at every index: the existential stays bound" (binds_array u);
  check "read at every index: not proved" (not (valid u));
  let in_range =
    Formula.mk_exists [ (tit, asrt) ]
      (Formula.mk_forall [ (ti, isrt) ]
         (Formula.or_of
            [
              Formula.lt iv (int 0);
              Formula.geq iv (T_seq.mk_len isrt x0);
              Formula.eq (rd it iv) (nth x0 iv);
            ]))
  in
  let b = inst ~switch:true in_range in
  check "read over [0, len x0): instantiated" (not (binds_array b));
  check "read over [0, len x0): proved" (valid b);

  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
