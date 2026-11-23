(* A validity question asked by its pieces before it is asked whole: the
 * predicate eliminator's [pvar_elim_pieces_first] and the zero-unknown
 * ladder's [zero_unknown.pieces.pieces_first], both on
 * [ClausePieces.prove_pieces].  Checked:
 *
 * [prove_pieces] (an [ask] recording its questions):
 *   - a clause of one piece is [`Unsplit] and nothing is asked;
 *   - on a clause whose disjunctive form has six two-way case splits (64
 *     pieces), with Z3 as [ask]: valid clauses (premises dropped from none,
 *     one or five of the splits) are [`Valid], the invalid one (all dropped)
 *     [`Invalid], each piece asked at most once and the whole clause never;
 *   - with an [ask] that leaves a fixed subset of the pieces undecided,
 *     [`Rest (r, proved, total)] has [total] the piece count, [proved] plus
 *     the undecided count equal to it, [r] implied by the clause and valid
 *     exactly when the clause is (both asked of Z3), and on the invalid
 *     clause the result is never [`Valid];
 *   - an [ask] that answers [`Valid] for every piece makes [prove_pieces]
 *     answer [`Valid] on the invalid clause: only [ask] decides (the check
 *     can fail).
 *
 * The eliminator's [check_valid] with [pieces_first] (sequence-axiom
 * fallback off, so that only the route under test decides):
 *   - [P /\ Q] with [P] a question the shape test refuses (a quantifier
 *     binding a sequence) that cvc5 proves, and [Q] an integer case split:
 *     valid with [Some (1000, Some 3000)], undecided with the switch off and
 *     with [Some (1000, None)];
 *   - the same with [P] false at the empty sequence is never valid;
 *   - [x > 0 /\ P] is invalid under the switch (its first piece refuted).
 *
 * Prints one line per failure and a tally; exits 1 on a failure.
 *   dune build test/pieces_first.exe && ./_build/default/test/pieces_first.exe *)

open Core
open Ast
open Ast.LogicOld
module Pieces = PCSatCommon.ClausePieces
module Z = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let z3 phi =
  match
    Z.check_sat ~timeout:(Some 20000) ~fresh_solver:true ~id:None (get_fenv ())
      [ Formula.nnf_of (Formula.negate phi) ]
  with
  | `Unsat -> `Valid
  | `Sat model -> `Invalid model
  | _ -> `Unknown

let z3_valid phi = match z3 phi with `Valid -> true | _ -> false
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let k = 6

(* case split i: x_i in [0, 10], beside the premises x_i < 0 and x_i > 10;
   valid while some i keeps both premises; [drop] removes x_i < 0 *)
let clause ?(drop = []) () =
  let x i = ivar (sprintf "pf_x%d" i) in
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

let run ~ask c =
  let asked = ref [] in
  let ask phi =
    asked := phi :: !asked;
    ask phi
  in
  let r = Pieces.prove_pieces ~ask c in
  (r, List.rev !asked)

let () =
  let atom = Formula.lt (ivar "pf_y") (T_int.zero ()) in
  let r, q = run ~ask:z3 atom in
  check "one piece: unsplit"
    (match r with `Unsplit -> true | _ -> false);
  check "one piece: nothing asked" (List.is_empty q);
  let cases =
    [ ([], true); ([ 0 ], true); ([ 0; 1; 2; 3; 4 ], true); (List.range 0 k, false) ]
  in
  List.iter cases ~f:(fun (drop, truly_valid) ->
      let c = clause ~drop () in
      let name =
        sprintf "drop [%s]" (String.concat ~sep:"," (List.map drop ~f:Int.to_string))
      in
      let ps = Pieces.of_clause c in
      let r, q = run ~ask:z3 c in
      check (name ^ ": decided rightly")
        (match r with
        | `Valid -> truly_valid
        | `Invalid _ -> not truly_valid
        | _ -> false);
      check (name ^ ": the whole clause never asked")
        (not (List.mem q c ~equal:Stdlib.( = )));
      check (name ^ ": at most one question per piece")
        (List.length q <= List.length ps);
      (* every third piece left undecided *)
      let skip = List.filteri ps ~f:(fun i _ -> i % 3 = 0) in
      let ask phi =
        if List.mem skip phi ~equal:Stdlib.( = ) then `Unknown else z3 phi
      in
      let r, _ = run ~ask c in
      match r with
      | `Rest (rest, proved, total) ->
          check (name ^ ": total is the piece count") (total = List.length ps);
          check (name ^ ": proved and left add up")
            (proved + List.length skip = total);
          check (name ^ ": the rest is implied by the clause")
            (z3_valid (Formula.mk_imply c rest));
          check (name ^ ": the rest valid exactly when the clause is")
            (Bool.equal (z3_valid rest) truly_valid)
      | `Invalid _ -> check (name ^ ": refuted only when invalid") (not truly_valid)
      | `Valid -> check (name ^ ": never valid with pieces left") false
      | `Unsplit -> check (name ^ ": splits") false);
  let r, _ = run ~ask:(fun _ -> `Valid) (clause ~drop:(List.range 0 k) ()) in
  check "a lying ask decides: valid on the invalid clause"
    (match r with `Valid -> true | _ -> false)

(* the eliminator *)
module E =
  Preprocessing.PvarEliminator.Make
    ((val Common.Debug.Config.disable))
    (struct
      let resolution_threshold = 0
      let resolution_complete_max_clauses = Int.max_value
      let resolution_complete_prebound = false
      let resolution_complete_early_exit = false
      let resolution_complete_budget_ms = None
      let resolution_complete_skip_recursive = false
      let propagate_lb_ub = false
      let fp_arith_bound_questions = true
      let condense_resolvents = false
      let condense_resolvents_by_predicate = false
      let condense_pure_resolvents = false
      let condense_pure_min_side_size = None
      let condense_pure_unknown_free_resolvents = false
      let condense_pure_max_checks = 20_000
      let condense_pure_shape_candidates = false
      let condense_pure_shape_commutative = false
      let condense_pure_inclusion_candidates = false
      let condense_pure_memo_failures = false
      let condense_pure_max_search_nodes = None
      let split_seq_reads = true
      let valid_timeout = 3000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      let valid_memo = false
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_fresh_quantified = false
      let valid_defer_pure_min_disjuncts = None
      let seq_axiom_fallback_ms = Some 0
      let seq_axiom_fallback_once = false
      let seq_axiom_fallback_after_refusal_only = false
      let seq_axiom_fallback_charge_build = false
      let split_seq_prefix_over_concat = false
      let guarded_length_only_sequences = false
      let fork_refused_ms = None
      let cvc5_retry_ms = None
      let cvc5_retry_when_no_unknown_left = false
      let subsume_clauses = false
      let tautology_test = false
      let assign_before_cnf = false
      let merge_definitions = false
    end)

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

let () =
  E.id () := Some 7511;
  let si = T_seq.SSeq T_int.SInt in
  let s = Term.mk_var (Ident.Tvar "pf_s") si in
  let v = Ident.Tvar "pf_v" in
  let vt = Term.mk_var v si in
  let len t = T_seq.mk_len T_int.SInt t in
  let cat = T_seq.mk_concat T_int.SInt s vt in
  let p_valid = Formula.forall [ (v, si) ] (Formula.geq (len cat) (len s)) in
  let p_invalid = Formula.forall [ (v, si) ] (Formula.gt (len cat) (len s)) in
  let x = ivar "pf_z" in
  let q =
    Formula.or_of [ Formula.lt x (T_int.zero ()); Formula.geq x (T_int.zero ()) ]
  in
  check "the sequence piece is refused by the shape test"
    (Z.may_not_return p_valid && Z.may_not_return p_invalid);
  let with_switch v f =
    Atomic.set Preprocessing.PvarEliminator.pieces_first v;
    Exn.protect ~f ~finally:(fun () ->
        Atomic.set Preprocessing.PvarEliminator.pieces_first None)
  in
  let ask name v phi expect =
    let r = with_switch v (fun () -> E.check_valid phi) in
    check (sprintf "%s (got %s)" name (show r)) (expect r)
  in
  let valid_q = Formula.and_of [ p_valid; q ] in
  let invalid_q = Formula.and_of [ p_invalid; q ] in
  ask "on with cvc5: valid" (Some (1000, Some 3000)) valid_q (Poly.equal `Valid);
  ask "off: undecided" None valid_q (Poly.equal `Unknown);
  ask "on without cvc5: undecided" (Some (1000, None)) valid_q
    (Poly.equal `Unknown);
  ask "on with cvc5, a false piece: never valid" (Some (1000, Some 3000))
    invalid_q
    (fun r -> not (Poly.equal r `Valid));
  ask "on, a refuted first piece: invalid" (Some (1000, Some 3000))
    (Formula.and_of [ Formula.gt x (T_int.zero ()); p_valid ])
    (Poly.equal `Invalid);
  printf "pieces first: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
