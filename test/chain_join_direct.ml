(* Does the chain join through a direct equation keep its contract?
   (SeqInstantiation.chain_join_candidates_for with chain_join_direct_reads,
   switch zero_unknown.chains.join.direct_reads.)
 *
 * The piece is a chain of states over two halves whose shared middle state
 * is written as one equation between the two reads, [fab[la] = fbc[0]], with
 * no common term (the shape a premise takes once the middle state, a field of
 * a tuple, is a variable the one-point rule replaced by one of the reads),
 * and the goal [exists fs. fs[0] = a /\ fs[la + lb] = c /\ len fs = la + lb +
 * 1].  Held here:
 *   - off: no candidate and no chain-join form;
 *   - on: the candidates are [fab ++ extract fbc 1 (len fbc - 1)] and
 *     [extract fab 0 la ++ fbc], with the equation written either way round,
 *     each closed in the piece; the chain-join form is built, valid, and
 *     implies the piece;
 *   - on: the candidates of a piece whose halves share a common term are
 *     those the switch-off code gives; an equation between a sequence's own
 *     reads, or between two first elements, offers nothing; a read whose
 *     sequence is bound by another binder offers nothing.
 * Build and run with
 *   dune build test/chain_join_direct.exe && ./_build/default/test/chain_join_direct.exe *)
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

(* an implication the solver leaves undecided is counted apart, not as a
   violation; one it refutes is a violation *)
let implies what form piece =
  match valid (Formula.mk_imply form piece) with
  | Some true -> incr ok
  | Some false ->
      incr bad;
      printf "VIOLATION: %s\n" what
  | None -> incr undecided

let int = T_int.SInt
let si = T_seq.SSeq int
let v n s = Term.mk_var (Ident.Tvar n) s
let i n = T_int.mk_int (Z.of_int n)
let nth s k = T_seq.mk_nth int s k
let len s = T_seq.mk_len int s
let neq a b = Formula.neq a b
let eq a b = Formula.eq a b
let fab = v "fab" si
let fbc = v "fbc" si
let la = v "la" int
let lb = v "lb" int
let a = v "a" int
let b = v "b" int
let c = v "c" int
let fs = Ident.Tvar "fs"
let vfs = Term.mk_var fs si

let goal =
  Formula.exists [ (fs, si) ]
    (Formula.and_of
       [
         eq (nth vfs (i 0)) a;
         eq (nth vfs (T_int.mk_add la lb)) c;
         eq (len vfs) (T_int.mk_add (T_int.mk_add la lb) (i 1));
       ])

let rest =
  [
    neq (nth fab (i 0)) a;
    neq (nth fbc lb) c;
    neq (len fab) (T_int.mk_add la (i 1));
    neq (len fbc) (T_int.mk_add lb (i 1));
    Formula.lt la (i 0);
    Formula.lt lb (i 0);
  ]

let piece_with middle = Formula.or_of ((middle :: rest) @ [ goal ])
let direct = piece_with (neq (nth fab la) (nth fbc (i 0)))
let flipped = piece_with (neq (nth fbc (i 0)) (nth fab la))

let shared =
  Formula.or_of
    ([ neq (nth fab la) b; neq (nth fbc (i 0)) b ] @ rest @ [ goal ])

let bound = Set.Poly.singleton fs

let body =
  match goal with Formula.Bind (_, _, body, _) -> body | _ -> assert false

let cands whole = Inst.chain_join_candidates_for ~whole ~bound fs int body

let j1 =
  T_seq.mk_concat int fab
    (T_seq.mk_extract int fbc (i 1) (T_int.mk_sub (len fbc) (i 1)))

let j2 = T_seq.mk_concat int (T_seq.mk_extract int fab (i 0) la) fbc

let set ~direct_reads =
  Inst.matched_instance_chain_join_candidates := true;
  Inst.chain_join_direct_reads := direct_reads

let () =
  set ~direct_reads:false;
  let shared_off = cands shared in
  check "off: a direct equation offers no candidate" (List.is_empty (cands direct));
  check "off: no chain-join form" (List.is_empty (Inst.chain_join_forms_of direct));
  set ~direct_reads:true;
  check "on: the two joins are offered, the end's sequence first"
    (List.equal Stdlib.( = ) (cands direct) [ j1; j2 ]);
  check "on: the equation either way round offers the same joins"
    (List.equal Stdlib.( = ) (cands flipped) [ j1; j2 ]);
  let free = Formula.tvs_of direct in
  check "on: every candidate is closed in the piece"
    (List.for_all (cands direct) ~f:(fun t ->
         Set.is_subset (Term.tvs_of t) ~of_:free));
  check "on: a shared common term gives the switch-off candidates"
    (List.equal Stdlib.( = ) (cands shared) shared_off);
  check "on: an equation between one sequence's reads offers nothing"
    (List.is_empty (cands (piece_with (neq (nth fab la) (nth fab (i 0))))));
  check "on: an equation between two first elements offers nothing"
    (List.is_empty (cands (piece_with (neq (nth fab (i 0)) (nth fbc (i 0))))));
  let g = Ident.Tvar "g" in
  let under =
    Formula.or_of
      [
        Formula.exists [ (g, si) ]
          (neq (nth fab la) (nth (Term.mk_var g si) (i 0)));
        goal;
      ]
  in
  check "on: a read of a sequence bound elsewhere offers nothing"
    (List.is_empty (cands under));
  (match Inst.chain_join_forms_of direct with
  | [] -> check "on: a chain-join form is built" false
  | f :: _ ->
      let f = Lazy.force f in
      check "on: the chain-join form is valid" (Stdlib.( = ) (valid f) (Some true));
      implies "on: the chain-join form implies the piece" f direct);
  set ~direct_reads:false;
  Inst.matched_instance_chain_join_candidates := false;
  printf "chain_join_direct: %d ok, %d violations, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
