(* Do the four rewrites and forms behind
   zero_unknown.rewrites.surjective_pairing (Nested_pairing), zero_unknown.rewrites.lift_spine_blocks,
   zero_unknown.matched_instances.collections_only and
   zero_unknown.chains.join.focused keep their contracts?
   (Evaluator.surjective_pairing_nested, Evaluator.lift_spine_blocks,
   SeqInstantiation.matched_instance_form ~collections_only,
   SeqInstantiation.rank_by_ground_agreement and the focused branch of
   SeqInstantiation.chain_join_forms_of.)
 *
 * Held here:
 *   - nested pairing: [exists c. u = ((c, d), e) /\ c > 0] loses its binder
 *     [c] with the switch on and keeps it with the switch off (with the plain
 *     pairing on in both), and the rewrite is equivalent to its input;
 *   - spine blocks: [exists w. 0 < len w /\ exists s. w = a ++ s /\ len s = 1]
 *     becomes one block from which the one-point rule removes [w], equivalent
 *     to its input; a block whose variable occurs free in a sibling part is
 *     left where it is; off, the outer block keeps [w];
 *   - collections only: on a piece whose goal names a witness sequence and
 *     a per-index property, and whose premise is a universal over indices,
 *     the form instantiates the goal, keeps the premise's existential as it
 *     was, implies the piece and is valid, while the plain matched form,
 *     whose premise instance is chosen before the goal's index exists, is
 *     not valid;
 *   - the ranking: substitutions ordered by distinct ground terms written,
 *     a [prefer] hit first, stable among equals, and nothing added or lost;
 *   - the focused chain-join form: on a two-halves chain with a per-index
 *     order property, the form implies the piece and is valid;
 *   - the bound of zero_unknown.chains.join.max_focus_size
 *     (SeqInstantiation.max_chain_join_focus_size): below the focused
 *     formula's size it skips every chain-join form, above it the forms are
 *     those built without it.
 * Build and run with
 *   dune build test/seq_focused_forms.exe && ./_build/default/test/seq_focused_forms.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" what)

let valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

(* a validity the solver leaves undecided is counted apart, one it refutes
   is a violation *)
let holds what phi =
  match valid phi with
  | Some true -> incr ok
  | Some false ->
      incr bad;
      printf "VIOLATION: %s\n" what
  | None ->
      incr undecided;
      printf "undecided: %s\n" what

let int = T_int.SInt
let si = T_seq.SSeq int
let v n s = Term.mk_var (Ident.Tvar n) s
let i n = T_int.mk_int (Z.of_int n)
let nth s k = T_seq.mk_nth int s k
let len s = T_seq.mk_len int s
let eq a b = Formula.eq a b
let neq a b = Formula.neq a b

let rec binders_of = function
  | Formula.Bind (_, senv, body, _) -> List.map senv ~f:fst @ binders_of body
  | Formula.BinaryOp (_, p, q, _) -> binders_of p @ binders_of q
  | Formula.UnaryOp (_, p, _) -> binders_of p
  | _ -> []

let has_binder x phi = List.exists (binders_of phi) ~f:(Ident.tvar_equal x)

let onepoint phi =
  Evaluator.elim_onepoint_and_split_binders phi

let () =
  Evaluator.surjective_pairing := true;
  (* nested pairing *)
  let pair = T_tuple.STuple [ int; int ] in
  let triple = T_tuple.STuple [ pair; int ] in
  let u = v "u" triple and d = v "d" int and e = v "e" int in
  let cx = Ident.Tvar "c" in
  let c = Term.mk_var cx int in
  let nested =
    Formula.exists [ (cx, int) ]
      (Formula.and_of
         [
           eq u
             (T_tuple.mk_tuple_cons [ pair; int ]
                [ T_tuple.mk_tuple_cons [ int; int ] [ c; d ]; e ]);
           Formula.gt c (i 0);
         ])
  in
  Evaluator.surjective_pairing_nested := false;
  let off = onepoint nested in
  check "nested pairing off: the binder stays" (has_binder cx off);
  Evaluator.surjective_pairing_nested := true;
  let on = onepoint nested in
  check "nested pairing on: the binder is removed" (not (has_binder cx on));
  holds "nested pairing on: equivalent to the input" (Formula.mk_iff nested on);
  Evaluator.surjective_pairing_nested := false;
  (* spine blocks *)
  let wx = Ident.Tvar "w" and sx = Ident.Tvar "s" in
  let w = Term.mk_var wx si and s = Term.mk_var sx si and a = v "a" si in
  let blocks =
    Formula.exists [ (wx, si) ]
      (Formula.and_of
         [
           Formula.lt (i 0) (len w);
           Formula.exists [ (sx, si) ]
             (Formula.and_of [ eq w (T_seq.mk_concat int a s); eq (len s) (i 1) ]);
         ])
  in
  Evaluator.lift_spine_blocks := false;
  check "spine blocks off: the outer binder stays" (has_binder wx (onepoint blocks));
  Evaluator.lift_spine_blocks := true;
  let lifted = onepoint blocks in
  check "spine blocks on: the outer binder is removed" (not (has_binder wx lifted));
  holds "spine blocks on: equivalent to the input" (Formula.mk_iff blocks lifted);
  (* the inner block's variable occurs free in a sibling: not lifted *)
  let shadow =
    Formula.exists [ (wx, si) ]
      (Formula.and_of
         [
           Formula.lt (i 0) (len s);
           Formula.exists [ (sx, si) ] (eq w (T_seq.mk_concat int a s));
         ])
  in
  let r = Evaluator.lift_spine_blocks_of (ref false) Formula.Exists [ (wx, si) ]
      (match shadow with Formula.Bind (_, _, b, _) -> b | _ -> assert false)
  in
  check "spine blocks: a block whose variable is free in a sibling is kept"
    (List.length (fst r) = 1);
  Evaluator.lift_spine_blocks := false;
  (* collections only *)
  let x = v "x" si in
  let kx = Ident.Tvar "k" and jx = Ident.Tvar "j" in
  let k = Term.mk_var kx int and j = Term.mk_var jx int in
  let premise =
    Formula.exists [ (kx, int) ]
      (Formula.and_of
         [ Formula.leq (i 0) k; Formula.lt k (len x); neq (nth x k) (i 1) ])
  in
  let goal =
    Formula.exists [ (wx, si) ]
      (Formula.and_of
         [
           eq (len w) (len x);
           Formula.forall [ (jx, int) ]
             (Formula.or_of
                [
                  Formula.lt j (i 0);
                  Formula.leq (len w) j;
                  Formula.leq (i 1) (nth w j);
                ]);
           eq (nth w (i 0)) (nth x (i 0));
         ])
  in
  let piece = Formula.or_of [ premise; goal ] in
  let plain = Inst.matched_instance_form piece in
  check "collections only: the plain matched form is not valid"
    (Stdlib.( <> ) (valid plain) (Some true));
  let co = Inst.matched_instance_form ~collections_only:true piece in
  holds "collections only: the form is valid" co;
  holds "collections only: the form implies the piece" (Formula.mk_imply co piece);
  check "collections only: the premise's existential over an index is kept"
    (List.exists (Formula.disjuncts_list_of co) ~f:(function
      | Formula.Bind (Formula.Exists, [ (_, T_int.SInt) ], _, _) -> true
      | _ -> false));
  check "plain matched form: the premise's existential is not kept"
    (not
       (List.exists (Formula.disjuncts_list_of plain) ~f:(function
         | Formula.Bind (Formula.Exists, [ (_, T_int.SInt) ], _, _) -> true
         | _ -> false)));
  check "collections only: the goal's sequence binder is instantiated"
    (not (has_binder wx co));
  Inst.matched_instance_collections_only := false;
  check "collections only off: matched_forms asks two forms"
    (List.length (Inst.matched_forms ~earlier:[] piece) = 2);
  Inst.matched_instance_collections_only := true;
  check "collections only on: matched_forms asks a third"
    (List.length (Inst.matched_forms ~earlier:[] piece) = 3);
  Inst.matched_instance_collections_only := false;
  (* the ranking *)
  let y = v "y" si and z = v "z" si in
  let body = Formula.and_of [ eq (len w) (i 3); eq (nth w (i 0)) (i 7) ] in
  let ground = [ len x; nth y (i 0); len y ] in
  let sub t = Map.Poly.singleton wx t in
  let subs = [ sub z; sub x; sub y ] in
  let ranked = Inst.rank_by_ground_agreement ~ground [ (wx, si) ] body subs in
  check "ranking: most distinct ground terms first, nothing lost"
    (List.equal (Map.Poly.equal Stdlib.( = )) ranked [ sub y; sub x; sub z ]);
  let prefer t = Set.mem (Term.tvs_of t) (Ident.Tvar "x") in
  let ranked' = Inst.rank_by_ground_agreement ~prefer ~ground [ (wx, si) ] body subs in
  check "ranking: a preferred hit first"
    (List.equal (Map.Poly.equal Stdlib.( = )) ranked' [ sub x; sub y; sub z ]);
  let tied = [ sub y; sub (v "q" si); sub z ] in
  check "ranking: stable among equals"
    (List.equal (Map.Poly.equal Stdlib.( = ))
       (Inst.rank_by_ground_agreement ~ground [ (wx, si) ] body tied)
       [ sub y; sub (v "q" si); sub z ]);
  (* the focused chain-join form *)
  let fab = v "fab" si and fbc = v "fbc" si in
  let la = v "la" int and lb = v "lb" int and b = v "b" int in
  let fsx = Ident.Tvar "fs" in
  let fs = Term.mk_var fsx si in
  let step_fails q m =
    Formula.exists [ (kx, int) ]
      (Formula.and_of
         [
           Formula.leq (i 0) k;
           Formula.lt k m;
           Formula.lt (nth q (T_int.mk_add k (i 1))) (nth q k);
         ])
  in
  let jgoal =
    Formula.exists [ (fsx, si) ]
      (Formula.and_of
         [
           eq (len fs) (T_int.mk_add (T_int.mk_add la lb) (i 1));
           eq (nth fs (i 0)) (nth fab (i 0));
           Formula.forall [ (jx, int) ]
             (Formula.or_of
                [
                  Formula.lt j (i 0);
                  Formula.leq (T_int.mk_add la lb) j;
                  Formula.leq (nth fs j) (nth fs (T_int.mk_add j (i 1)));
                ]);
         ])
  in
  let jpiece =
    Formula.or_of
      [
        neq (nth fab la) b;
        neq (nth fbc (i 0)) b;
        neq (len fab) (T_int.mk_add la (i 1));
        neq (len fbc) (T_int.mk_add lb (i 1));
        Formula.lt la (i 0);
        Formula.lt lb (i 0);
        step_fails fab la;
        step_fails fbc lb;
        jgoal;
      ]
  in
  Inst.matched_instance_chain_join_candidates := true;
  Inst.chain_join_focused := true;
  (match Inst.chain_join_forms_of jpiece with
  | [] -> check "focused: a chain-join form is built" false
  | f :: _ ->
      let f = Lazy.force f in
      holds "focused: the chain-join form implies the piece" (Formula.mk_imply f jpiece);
      holds "focused: the chain-join form is valid" f);
  (* zero_unknown.chains.join.max_focus_size: a bound below the focused
     formula's size skips the form (the matched forms' list holds [None] for
     it, as for an undecided form), a bound above it builds the same form, up
     to the fresh names its skolemization draws (compared by size) *)
  let built () =
    List.map (Inst.chain_join_forms_of jpiece) ~f:(fun f ->
        try Some (Formula.ast_size (Lazy.force f))
        with Inst.Matched_form_too_large -> None)
  in
  let unbounded = built () in
  Inst.max_chain_join_focus_size := Some 1;
  let tight = built () in
  Inst.max_chain_join_focus_size := Some 1_000_000;
  let loose = built () in
  Inst.max_chain_join_focus_size := None;
  check "bound: a bound below the focused size skips every chain-join form"
    ((not (List.is_empty tight)) && List.for_all tight ~f:Option.is_none);
  check "bound: a bound above it builds the forms built without one"
    (List.equal (Option.equal Int.equal) unbounded loose);
  Inst.chain_join_focused := false;
  Inst.matched_instance_chain_join_candidates := false;
  printf "seq_focused_forms: %d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
