(* The coarse split of a residual clause behind
 * zero_unknown.pieces.bound ([ClausePieces.pieces ~max],
 * [ClausePieces.ask_by_pieces ~max]).  Checked:
 *
 * [pieces ~max]:
 *   - a clause whose disjunctive form has k two-way case splits (k = 6) is
 *     split into 64 pieces by default, and into at most [m] pieces for every
 *     bound m in 1..64 (the largest power of two not above m, the splits
 *     being two-way); a bound of 64 or more gives the default pieces;
 *   - for m in 2, 4, 8, 16, the conjunction of the pieces is equivalent to the
 *     clause (asked of Z3), and no piece has a free variable the clause lacks;
 *
 * [ask_by_pieces ~max]:
 *   - with no bound, or a bound of 64 or more, the questions asked are
 *     exactly those asked without [max];
 *   - with the bound 8 on a valid clause, 8 questions prove it;
 *   - with the bound 8 and a solver that leaves every question of more than
 *     the coarse pieces' size undecided, each coarse piece is refined into
 *     its sub-pieces and the clause is still proved, never the whole clause
 *     asked; and a sub-piece refuted refutes the clause;
 *   - over valid and invalid clauses (premises dropped from none, one, five
 *     and all six of the case splits) and the bounds None, 2, 4, 8, 16: [`Valid] exactly on
 *     the valid clauses and [`Invalid] exactly on the invalid ones, with
 *     every question answered by Z3; and with the coarse questions left
 *     undecided, never a wrong answer.
 *
 * [early_question] (the early rewritten pass's bound on a clause's pieces and
 * its refutation-only question for a skipped clause): see its block below.
 *
 * Mutation checks: ignoring [max] in [pieces] fails the counts; not forcing
 * the refinement under a bound below the default fails the "refined" group.
 *
 *   dune build test/clause_piece_bound.exe && ./_build/default/test/clause_piece_bound.exe *)

open Core
open Ast
open Ast.LogicOld
module Pieces = Coordination.Coordinator.ClausePieces

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let z3 phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ())
      [ Formula.nnf_of (Formula.negate phi) ]
  with
  | `Unsat -> `Valid
  | `Sat model -> `Invalid model
  | res -> res

let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let k = 6

(* the case split i: x_i in [0, 10] as a conjunction of two atoms, the
   disjunct the default split distributes, beside the premises x_i < 0 and
   x_i > 10; the clause is valid while some i keeps both premises, and
   [drop] lists the i whose premise x_i < 0 is removed, so dropping all of
   them makes it invalid (every x_i = -1) *)
let clause ?(drop = []) () =
  let x i = ivar (sprintf "x%d" i) in
  let is_i = List.mem drop ~equal:Int.equal in
  Formula.or_of
    (List.filter_map (List.range 0 k) ~f:(fun i ->
         if is_i i then None else Some (Formula.lt (x i) (T_int.zero ())))
    @ List.map (List.range 0 k) ~f:(fun i ->
          Formula.gt (x i) (T_int.from_int 10))
    @ List.map (List.range 0 k) ~f:(fun i ->
          Formula.and_of
            [
              Formula.geq (x i) (T_int.zero ());
              Formula.leq (x i) (T_int.from_int 10);
            ]))

let size phi = String.length (Formula.str_of phi)

let () =
  let c = clause () in
  let fvs = Formula.tvs_of c in
  check "default: 64 pieces" (List.length (Pieces.of_clause c) = 64);
  List.iter (List.range 1 65) ~f:(fun m ->
      let n = List.length (Pieces.of_clause ~max:m c) in
      check (sprintf "bound %d: at most %d pieces" m m) (n <= m && n >= 1));
  check "bound 64: the default pieces"
    (List.equal Stdlib.( = ) (Pieces.of_clause ~max:64 c) (Pieces.of_clause c));
  List.iter [ 2; 4; 8; 16 ] ~f:(fun m ->
      let ps = Pieces.of_clause ~max:m c in
      check (sprintf "bound %d: exactly %d pieces" m m) (List.length ps = m);
      check
        (sprintf "bound %d: no new free variable" m)
        (List.for_all ps ~f:(fun p -> Set.is_subset (Formula.tvs_of p) ~of_:fvs));
      match z3 (Formula.mk_iff (Formula.and_of ps) c) with
      | `Valid -> incr ok
      | `Invalid _ -> check (sprintf "bound %d: equivalent" m) false
      | _ -> incr undecided)

(* [ask_by_pieces] with a recording [ask] *)
let run ?max ~ask c =
  let asked = ref [] in
  let ask phi =
    asked := phi :: !asked;
    ask phi
  in
  let r = Pieces.ask_by_pieces ?max ~enabled:true ~note:(fun _ -> ()) ~ask c in
  (r, List.rev !asked)

let is_valid = function `Valid -> true | _ -> false
let is_invalid = function `Invalid _ -> true | _ -> false

let () =
  let c = clause () in
  let _, q0 = run ~ask:z3 c in
  List.iter [ None; Some 64; Some 100 ] ~f:(fun max ->
      let _, q = run ?max ~ask:z3 c in
      check "no bound or a large one: the same questions"
        (List.equal Stdlib.( = ) q q0));
  let r, q = run ~max:8 ~ask:z3 c in
  check "bound 8: valid" (is_valid r);
  check "bound 8: 8 questions" (List.length q = 8);
  (* questions as large as a coarse piece left undecided *)
  let coarse = List.map (Pieces.of_clause ~max:8 c) ~f:size in
  let small = List.fold coarse ~init:Int.max_value ~f:Int.min in
  let fine_only phi = if size phi >= small then `Timeout else z3 phi in
  let r, q = run ~max:8 ~ask:fine_only c in
  check "refined: valid" (is_valid r);
  check "refined: the whole clause never asked"
    (not (List.mem q c ~equal:Stdlib.( = )));
  check "refined: 8 coarse and 64 fine questions" (List.length q = 72);
  let r, _ = run ~max:8 ~ask:fine_only (clause ~drop:(List.range 0 k) ()) in
  check "refined: a refuted sub-piece refutes" (is_invalid r)

let () =
  List.iter
    [ ([], true); ([ 0 ], true); ([ 0; 1; 2; 3; 4 ], true); (List.range 0 k, false) ]
    ~f:(fun (drop, truly_valid) ->
      let c = clause ~drop () in
      List.iter [ None; Some 2; Some 4; Some 8; Some 16 ] ~f:(fun max ->
          let name =
            sprintf "drop %s, bound %s"
              (String.concat ~sep:"," (List.map drop ~f:Int.to_string))
              (Option.value_map max ~default:"-" ~f:Int.to_string)
          in
          let r, _ = run ?max ~ask:z3 c in
          check (name ^ ": decided rightly")
            (if truly_valid then is_valid r else is_invalid r);
          let coarse =
            List.map (Pieces.of_clause ?max c) ~f:size
            |> List.fold ~init:Int.max_value ~f:Int.min
          in
          let r, _ =
            run ?max
              ~ask:(fun phi -> if size phi >= coarse then `Timeout else z3 phi)
              c
          in
          check (name ^ ": undecided coarse questions, never wrong")
            (match r with
            | `Valid -> truly_valid
            | `Invalid _ -> not truly_valid
            | _ -> true)))

(* [ClausePieces.leaf_count] (the gate of
   [zero_unknown.early_stage.rewritten.max_pieces]): the pieces of [of_clause]
   each counted by its own pieces; at least the piece count, equal to it on a
   clause whose pieces do not split again, and the sum over the bounded split
   of the case-split clause *)
let () =
  List.iter [ None; Some 4; Some 16; Some 64 ] ~f:(fun max ->
      let c = clause () in
      let ps = Pieces.of_clause ?max c in
      let n = Pieces.leaf_count ?max c in
      check "leaf_count: at least the piece count" (n >= List.length ps);
      check "leaf_count: the sum of each piece's own pieces"
        (n
        = List.sum (module Int) ps ~f:(fun p ->
              Int.max 1 (List.length (Pieces.pieces p)))));
  let atoms = List.init 7 ~f:(fun i -> Formula.lt (ivar (sprintf "y%d" i)) (T_int.zero ())) in
  check "leaf_count: a conjunction of 7 atoms counts 7"
    (Pieces.leaf_count (Formula.and_of atoms) = 7);
  check "leaf_count: one atom counts 1" (Pieces.leaf_count (List.hd_exn atoms) = 1)

(* [ClausePieces.early_question] (the early rewritten pass with
   [zero_unknown.early_stage.rewritten.max_pieces] and
   [zero_unknown.early_stage.rewritten.refute_skipped]): the case-split clause
   counts 64 pieces, so a bound of 32 skips it.  Switch off: a skipped clause
   is asked nothing.  Switch on: a skipped invalid clause is refuted by
   exactly one question, the whole clause, whose model falsifies the clause;
   a skipped valid clause costs exactly that one question, is not refuted,
   and is still proved by the pieces a later stage asks.  Within the bound
   the pieces are asked, with the same questions either way. *)
let () =
  let early ~refute_skipped ~max_pieces c =
    let whole = ref [] and by_pieces = ref [] in
    let r =
      Pieces.early_question ~max_pieces ~refute_skipped
        ~ask_whole:(fun phi ->
          whole := phi :: !whole;
          z3 phi)
        ~ask_pieces:(fun c ->
          fst
            (run
               ~ask:(fun phi ->
                 by_pieces := phi :: !by_pieces;
                 z3 phi)
               c))
        c
    in
    (r, List.rev !whole, List.rev !by_pieces)
  in
  let valid = clause () and invalid = clause ~drop:(List.range 0 k) () in
  check "early: the clauses pass the bound of 32"
    (Pieces.leaf_count valid > 32 && Pieces.leaf_count invalid > 32);
  List.iter [ valid; invalid ] ~f:(fun c ->
      match early ~refute_skipped:false ~max_pieces:(Some 32) c with
      | `Skipped None, [], [] -> incr ok
      | _ -> check "early, switch off: skipped and nothing asked" false);
  (match early ~refute_skipped:true ~max_pieces:(Some 32) invalid with
  | `Skipped (Some model), [ q ], [] ->
      check "early, switch on: the one question is the whole clause"
        (Stdlib.( = ) q invalid);
      let falsified =
        Evaluator.simplify (Formula.subst (Map.Poly.of_alist_exn
          (List.filter_map model ~f:(fun ((x, _), v) ->
               Option.map v ~f:(fun v -> (x, v))))) invalid)
      in
      check "early, switch on: the model falsifies the clause"
        (Formula.is_false falsified)
  | _ -> check "early, switch on: an invalid skipped clause refuted by one question" false);
  (match early ~refute_skipped:true ~max_pieces:(Some 32) valid with
  | `Skipped None, [ q ], [] ->
      check "early, switch on: the valid clause's one question is the clause"
        (Stdlib.( = ) q valid);
      check "early, switch on: the valid skipped clause still proved later"
        (is_valid (fst (run ~ask:z3 valid)))
  | _ ->
      check "early, switch on: a valid skipped clause costs one question, not refuted"
        false);
  List.iter [ None; Some 64 ] ~f:(fun max_pieces ->
      List.iter [ (valid, is_valid); (invalid, is_invalid) ] ~f:(fun (c, good) ->
          let r_off, w_off, p_off = early ~refute_skipped:false ~max_pieces c in
          let r_on, w_on, p_on = early ~refute_skipped:true ~max_pieces c in
          check "early, within the bound: nothing asked whole"
            (List.is_empty w_off && List.is_empty w_on);
          check "early, within the bound: the same piece questions"
            (List.equal Stdlib.( = ) p_off p_on);
          check "early, within the bound: decided rightly"
            (match (r_off, r_on) with
            | `Asked a, `Asked b -> good a && good b
            | _ -> false)))

let () =
  printf "clause_piece_bound: %d ok, %d failed, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
