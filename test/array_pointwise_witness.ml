(* Two switches of the zero-unknown verdict built for a call-site clause in
 * the array-and-length encoding of sequences, checked on a small copy of its
 * shape.  With [n] and [a] free integers and [arr], [ta] arrays Int -> Int,
 *   L = forall arr. arr[0] != a \/ exists ta. n = 4
 *         /\ (forall k. k < 0 \/ k >= n \/ ta[k] = k)
 *         /\ (forall k. k < 3 \/ k >= n \/ ta[k] = arr[k - 3])
 * (the item [a] produced after three skipped ones of a range from 0), and
 * the clauses [L => a = 3] (valid) and [L => a = 4] (refuted at a = 3,
 * n = 4, where [ta] is the identity).
 *
 * zero_unknown.candidates.pointwise_array
 * ([SeqInstantiation.pointwise_array_witnesses]):
 *   - the candidates read off the existential's body are lambdas of the
 *     binder's sort, one per distinct pointwise definition ([lambda k. k],
 *     [lambda k. arr[k - 3]]), each binder fresh; none for a definition
 *     mentioning a variable bound below the binder, a read at a non-variable
 *     index, or a sort other than [Int -> E];
 *   - switch off: the piece [arr[0] != 3 \/ n != 4 \/ G] keeps its array
 *     binder and a piece with no array existential is instantiated the same
 *     on and off; switch on: no array binder is left, Z3 proves the form
 *     valid, and Z3 proves it implies the piece;
 *   - the twin [arr[0] != 2 \/ ...] (no witness exists) is instantiated, not
 *     proved, and its form still implies it;
 *   - an existential at negative polarity and a universal are not
 *     instantiated.
 * zero_unknown.pins.scalars (Point_pin binder_free_relaxation)
 * ([ScalarPin.binder_free_relaxation], [refute ~binder_free_relaxation]):
 *   - the relaxation of [L => a = 4] is quantifier-free, holds at the
 *     countermodel (a = 3, n = 4) and has no model with a != 3 or n != 4
 *     (Z3), where the quantifier-dropping relaxation leaves [a] open;
 *   - [refute] with both switches and Z3 guessing finds the point a = 3,
 *     n = 4; with the pointwise witnesses off the insisted point is not
 *     proved; the valid clause [L => a = 3] is refuted by no setting.
 *
 * Build and run with
 *   dune build test/array_pointwise_witness.exe && ./_build/default/test/array_pointwise_witness.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module SP = PCSatCommon.ScalarPin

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
let asrt = T_array.mk_array_sort isrt isrt
let int n = T_int.mk_int (Z.of_int n)
let var name s = (Ident.Tvar name, Term.mk_var (Ident.Tvar name) s)
let tn, n = var "n" isrt
let ta_, a = var "a" isrt
let tarr, arr = var "arr" asrt
let tta, ta = var "ta" asrt
let tk, k = var "k" isrt
let rd x i = T_array.mk_select isrt isrt x i
let fenv = Map.Poly.empty
let timeout = Some 5000

let valid phi =
  match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
  | `Valid -> true
  | _ -> false

let sat phi =
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat _ -> true
  | _ -> false

(* the body of [exists ta. ...] over [arr], free here *)
let g_body =
  Formula.and_of
    [
      Formula.eq n (int 4);
      Formula.mk_forall [ (tk, isrt) ]
        (Formula.or_of
           [
             Formula.lt k (int 0);
             Formula.geq k n;
             Formula.eq (rd ta k) k;
           ]);
      Formula.mk_forall [ (tk, isrt) ]
        (Formula.or_of
           [
             Formula.lt k (int 3);
             Formula.geq k n;
             Formula.eq (rd ta k) (rd arr (T_int.mk_sub k (int 3)));
           ]);
    ]

let g = Formula.mk_exists [ (tta, asrt) ] g_body
let piece_at v = Formula.or_of [ Formula.neq (rd arr (int 0)) (int v); Formula.neq n (int 4); g ]
let piece = piece_at 3
let wrong = piece_at 2

let lpremise =
  Formula.mk_forall [ (tarr, asrt) ]
    (Formula.mk_or (Formula.neq (rd arr (int 0)) a) g)

let clause v = Formula.mk_imply lpremise (Formula.eq a (int v))

let binds_array phi =
  let rec go = function
    | Formula.Bind (_, senv, body, _) ->
        List.exists senv ~f:(fun (_, s) -> T_array.is_sarray s) || go body
    | Formula.UnaryOp (_, p, _) -> go p
    | Formula.BinaryOp (_, p, q, _) -> go p || go q
    | _ -> false
  in
  go phi

let inst ~switch phi =
  Inst.pointwise_array_witnesses := switch;
  let r = Inst.instantiate phi in
  Inst.pointwise_array_witnesses := false;
  r

let ask phi =
  match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
  | `Valid -> `Valid
  | `Invalid m -> `Invalid m
  | `Timeout -> `Timeout
  | `Unknown r -> `Unknown r
  | _ -> `Unknown "unexpected"

let z3_guess phi =
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

let insist _ = Some [ ((ta_, isrt), Some (int 3)); ((tn, isrt), Some (int 4)) ]

let refute ~pointwise ~binder_free ~guess c =
  Inst.pointwise_array_witnesses := pointwise;
  let r =
    SP.refute
      ~log:(fun l ->
        if Option.is_some (Sys.getenv "APW_LOG") then
          print_endline (Lazy.force l))
      ~binder_free_relaxation:binder_free ~enabled:true
      ~already_valid:(fun _ -> false)
      ~guess ~ask [ c ]
  in
  Inst.pointwise_array_witnesses := false;
  r

let value_of x = function
  | Some p ->
      List.find_map p ~f:(fun ((y, _), t) ->
          if Ident.tvar_equal x y then Option.map t ~f:Term.str_of else None)
  | None -> None

let at_point r =
  Option.equal String.equal (value_of ta_ r) (Some (Term.str_of (int 3)))
  && Option.equal String.equal (value_of tn r) (Some (Term.str_of (int 4)))

(* [piece] with its existential replaced by the disjunction of the bodies at
   [cands], substituted without any rewriting *)
let instances_of cands v =
  Formula.or_of
    [
      Formula.neq (rd arr (int 0)) (int v);
      Formula.neq n (int 4);
      Formula.or_of
        (List.map cands ~f:(fun c ->
             Formula.subst (Map.Poly.singleton tta c) g_body));
    ]

let () =
  (* the one-point rewrite of a bound array fixed at one index, as the
     coordinator sets it by default *)
  Ast.Evaluator.onepoint_array_reads := true;
  print_endline "=== the candidates";
  let free = Formula.tvs_of g in
  let cands = Inst.pointwise_witness_candidates ~free tta asrt g_body in
  check "two distinct definitions are offered" (List.length cands = 2);
  check "each is a lambda of the binder's sort with a fresh binder"
    (List.for_all cands ~f:(function
      | Term.FunApp (T_array.ALambda ((kb, si), se), [ _ ], _) as t ->
          Stdlib.( = ) si isrt && Stdlib.( = ) se isrt
          && Stdlib.( = ) (Term.sort_of t) asrt
          && (not (Set.mem (Formula.tvs_of g_body) kb))
          && not (Ident.tvar_equal kb tk)
      | _ -> false));
  check "the identity and the shifted read are among them"
    (List.length
       (List.filter cands ~f:(fun t ->
            valid
              (Formula.mk_forall [ (tk, isrt) ]
                 (Formula.or_of
                    [
                      Formula.eq (rd t k) k;
                      Formula.eq (rd t k) (rd arr (T_int.mk_sub k (int 3)));
                    ]))))
    = 2);
  let tm, m = var "m" isrt in
  let inner =
    Formula.mk_forall [ (tk, isrt) ]
      (Formula.mk_forall [ (tm, isrt) ] (Formula.eq (rd ta k) m))
  in
  check "none mentioning a variable bound below"
    (List.is_empty
       (Inst.pointwise_witness_candidates ~free:(Formula.tvs_of inner) tta asrt
          inner));
  let at0 = Formula.eq (rd ta (int 0)) (int 5) in
  check "none for a read at a non-variable index"
    (List.is_empty
       (Inst.pointwise_witness_candidates ~free:Set.Poly.empty tta asrt at0));
  check "none for a binder of another sort"
    (List.is_empty
       (Inst.pointwise_witness_candidates ~free tta isrt g_body));

  print_endline "=== instantiation, switch off";
  let off = inst ~switch:false piece in
  check "the array existential stays bound" (binds_array off);
  let plain = Formula.or_of [ Formula.neq n (int 4); Formula.eq a (int 1) ] in
  check "a piece without an array existential: the same form on and off"
    (String.equal
       (Formula.str_of (inst ~switch:false plain))
       (Formula.str_of (inst ~switch:true plain)));

  print_endline "=== instantiation, switch on";
  let on = inst ~switch:true piece in
  check "no array binder is left" (not (binds_array on));
  check "the instantiated piece is proved valid" (valid on);
  check "the instantiated piece implies the piece with the candidates substituted"
    (valid (Formula.mk_imply on (instances_of cands 3)));
  let w = inst ~switch:true wrong in
  check "the twin with no witness: instantiated" (not (binds_array w));
  check "  not proved" (not (valid w));
  check "  and its form implies it with the candidates substituted"
    (valid (Formula.mk_imply w (instances_of cands 2)));
  let neg = Formula.or_of [ Formula.neq n (int 4); Formula.mk_neg g ] in
  check "an existential at negative polarity is not instantiated"
    (binds_array (inst ~switch:true neg));
  let univ =
    Formula.or_of [ Formula.neq n (int 4); Formula.mk_forall [ (tta, asrt) ] g_body ]
  in
  check "a universal is not instantiated" (binds_array (inst ~switch:true univ));

  print_endline "=== the binder-free relaxation";
  let refuted = clause 4 in
  (match SP.binder_free_relaxation refuted with
  | None -> check "the relaxation is built" false
  | Some r ->
      check "the relaxation is quantifier-free" (Formula.is_quantifier_free r);
      check "it holds at the countermodel a = 3, n = 4"
        (sat (Formula.and_of [ r; Formula.eq a (int 3); Formula.eq n (int 4) ]));
      check "it has no model with a != 3"
        (not (sat (Formula.mk_and r (Formula.neq a (int 3)))));
      check "it has no model with n != 4"
        (not (sat (Formula.mk_and r (Formula.neq n (int 4))))));
  let dropped =
    SP.drop_quantified (Formula.nnf_of (Formula.mk_neg refuted))
  in
  check "the quantifier-dropping relaxation leaves a open"
    (sat (Formula.mk_and dropped (Formula.eq a (int 7))));

  print_endline "=== the point pin";
  let r = refute ~pointwise:true ~binder_free:true ~guess:z3_guess refuted in
  check "both switches, Z3 guessing: refuted at a = 3, n = 4" (at_point r);
  let r = refute ~pointwise:false ~binder_free:true ~guess:insist refuted in
  check "the pointwise witnesses off: the insisted point is not proved"
    (Option.is_none r);
  let r = refute ~pointwise:true ~binder_free:false ~guess:insist refuted in
  check "the pointwise witnesses on: the insisted point is proved" (at_point r);
  List.iter
    [ (true, true); (true, false); (false, true); (false, false) ]
    ~f:(fun (pointwise, binder_free) ->
      check
        (sprintf "the valid clause is not refuted (pointwise %b, binder-free %b)"
           pointwise binder_free)
        (Option.is_none (refute ~pointwise ~binder_free ~guess:z3_guess (clause 3))));
  check "the valid clause is not refuted at the insisted point"
    (Option.is_none
       (refute ~pointwise:true ~binder_free:true ~guess:insist (clause 3)));

  (* the identity array: true over the full function space, false in the
     model of the array axioms whose arrays differ from a constant at
     finitely many indices, so no proof may come from [lambda k. k]; the
     witness is offered only over a bounded range the body reads [ta] in *)
  print_endline "=== an unbounded pointwise definition";
  let identity =
    Formula.mk_exists [ (tta, asrt) ]
      (Formula.mk_forall [ (tk, isrt) ] (Formula.eq (rd ta k) k))
  in
  let on = inst ~switch:true identity in
  check "identity array: the existential stays bound" (binds_array on);
  check "identity array: not proved" (not (valid on));
  let bounded =
    Formula.mk_exists [ (tta, asrt) ]
      (Formula.mk_forall [ (tk, isrt) ]
         (Formula.or_of
            [ Formula.lt k (int 0); Formula.geq k n; Formula.eq (rd ta k) k ]))
  in
  let on = inst ~switch:true bounded in
  check "identity over [0, n): instantiated" (not (binds_array on));
  check "identity over [0, n): proved" (valid on);
  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
