(* The conjunction split behind zero_unknown.pieces.uncapped_conjunctions
 * ([SeqInstantiation.uncapped_conjunction_pieces], read by
 * [SeqInstantiation.pieces]).  Checked:
 *
 *   - the shape it was built for: a conjunction of two conjunctions of 42 and
 *     32 atoms is one piece with the switch off (their 74 pieces pass the
 *     bound of 64) and 74 pieces with it on, the atoms themselves in order;
 *     the same conjunction beside a premise disjunct, as a clause reads, is
 *     74 pieces [premise \/ atom] on and one piece off;
 *   - on 1200 random And/Or trees over atoms [x_i >= 1] (some with more than
 *     64 conjunction leaves), with [pointwise_concat_candidates] off and on:
 *     the conjunction of the pieces is equivalent to the formula, evaluated
 *     at every 0/1 assignment of its variables, under both settings of the
 *     switch; with the switch off the pieces are those of a copy of the old
 *     definition (so off is today's split); with it on there are never fewer
 *     pieces than off, and the count is at most [max_pieces] times the number of
 *     conjunction leaves (a conjunction adds its sides' counts, and a
 *     disjunction's split is bounded by [max_pieces] or one side's count,
 *     the switch splitting along one side also with
 *     [pointwise_concat_candidates] off).
 *
 * Mutation check: ignoring the switch in [pieces] fails the shape group.
 *
 *   dune build test/uncapped_conjunction_pieces.exe && \
 *   ./_build/default/test/uncapped_conjunction_pieces.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let nvars = 6
let x i = Term.mk_var (Ident.Tvar (sprintf "x%d" i)) T_int.SInt
let atom i = Formula.geq (x i) (T_int.one ())

(* the definition of [pieces] before the switch, kept here as the reference
   for the switch-off behaviour *)
let rec old_pieces phi =
  match phi with
  | Formula.BinaryOp (Formula.And, p, q, _) -> (
      let ps = old_pieces p and qs = old_pieces q in
      match List.length ps + List.length qs with
      | n when n <= Inst.max_pieces -> ps @ qs
      | _ -> [ phi ])
  | Formula.BinaryOp (Formula.Or, p, q, _) ->
      let ps = old_pieces p and qs = old_pieces q in
      if List.length ps * List.length qs <= Inst.max_pieces then
        List.concat_map ps ~f:(fun p ->
            List.map qs ~f:(fun q -> Formula.mk_or p q))
      else if !Inst.pointwise_concat_candidates then
        Inst.one_side_pieces p ps q qs
      else [ phi ]
  | _ -> [ phi ]

let with_switch b f =
  let saved = !Inst.uncapped_conjunction_pieces in
  Inst.uncapped_conjunction_pieces := b;
  Exn.protect ~f ~finally:(fun () -> Inst.uncapped_conjunction_pieces := saved)

let pieces_off phi = with_switch false (fun () -> Inst.pieces phi)
let pieces_on phi = with_switch true (fun () -> Inst.pieces phi)

(* every 0/1 assignment of x0 .. x{nvars-1} *)
let assignments =
  List.init (1 lsl nvars) ~f:(fun m ->
      Map.Poly.of_alist_exn
        (List.init nvars ~f:(fun i ->
             ( Ident.Tvar (sprintf "x%d" i),
               T_int.from_int ((m lsr i) land 1) ))))

let value sub phi = Evaluator.eval (Evaluator.simplify (Formula.subst sub phi))

let equivalent phi ps =
  let conj = Formula.and_of ps in
  List.for_all assignments ~f:(fun sub ->
      Bool.equal (value sub phi) (value sub conj))

let rec and_leaves = function
  | Formula.BinaryOp (Formula.And, p, q, _) -> and_leaves p + and_leaves q
  | Formula.BinaryOp (Formula.Or, p, q, _) -> and_leaves p + and_leaves q
  | _ -> 1

(* a random tree; [wide] makes long conjunction chains likely *)
let rec random_formula ~depth ~wide =
  if depth = 0 || Random.int 5 = 0 then
    let a = atom (Random.int nvars) in
    if Random.bool () then a else Formula.negate a
  else
    match Random.int (if wide then 4 else 3) with
    | 0 ->
        Formula.mk_or
          (random_formula ~depth:(depth - 1) ~wide)
          (random_formula ~depth:(depth - 1) ~wide)
    | 3 ->
        Formula.and_of
          (List.init (20 + Random.int 40) ~f:(fun _ ->
               random_formula ~depth:(min 1 (depth - 1)) ~wide:false))
    | _ ->
        Formula.mk_and
          (random_formula ~depth:(depth - 1) ~wide)
          (random_formula ~depth:(depth - 1) ~wide)

let shape_checks () =
  let conj n = Formula.and_of (List.init n ~f:(fun k -> atom (k mod nvars))) in
  let phi = Formula.mk_and (conj 42) (conj 32) in
  check "42+32 off: one piece" (List.length (pieces_off phi) = 1);
  let on = pieces_on phi in
  check "42+32 on: 74 pieces" (List.length on = 74);
  check "42+32 on: the atoms in order"
    (List.equal Stdlib.( = ) on
       (List.init 42 ~f:(fun k -> atom (k mod nvars))
       @ List.init 32 ~f:(fun k -> atom (k mod nvars))));
  let premise = Formula.negate (atom 0) in
  let clause = Formula.mk_or premise phi in
  check "premise \\/ (42+32) off: one piece"
    (List.length (pieces_off clause) = 1);
  let on = pieces_on clause in
  check "premise \\/ (42+32) on: 74 pieces" (List.length on = 74);
  check "premise \\/ (42+32) on: each piece premise \\/ atom"
    (List.for_all on ~f:(function
      | Formula.BinaryOp (Formula.Or, p, _, _) -> Stdlib.( = ) p premise
      | _ -> false));
  check "premise \\/ (42+32) on: equivalent"
    (equivalent clause on)

let random_checks () =
  Random.init 20261008;
  let n = 1200 in
  let wide_seen = ref 0 in
  for t = 1 to n do
    Inst.pointwise_concat_candidates := t % 2 = 0;
    let phi = random_formula ~depth:(3 + Random.int 5) ~wide:(t % 3 = 0) in
    let off = pieces_off phi and on = pieces_on phi in
    if List.length on > Inst.max_pieces then incr wide_seen;
    let name s = sprintf "random %d (pointwise %b): %s" t
        !Inst.pointwise_concat_candidates s in
    check (name "off is the old split")
      (List.equal Stdlib.( = ) off (old_pieces phi));
    check (name "off equivalent") (equivalent phi off);
    check (name "on equivalent") (equivalent phi on);
    check (name "on never fewer") (List.length on >= List.length off);
    check (name "on bounded")
      (List.length on <= Inst.max_pieces * and_leaves phi)
  done;
  Inst.pointwise_concat_candidates := false;
  printf "random formulas with more than %d pieces on: %d of %d\n"
    Inst.max_pieces !wide_seen n

let () =
  shape_checks ();
  random_checks ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
