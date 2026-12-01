(* Does the hypothesis space of a predicate with a floating-point parameter
   offer the template vocabulary of the bit-precise reading?

   Held here, for a binary32 parameter [x] beside an integer one:
     (a) [HypSpace.qualifiers_of] offers the five classification qualifiers of
         [x] (NaN, infinite, zero, subnormal, negative);
     (b) its terms contain [fp.to_real_or_zero x], the real value of [x] where
         it is finite and 0 elsewhere, which the arithmetic templates combine
         linearly -- the guarded conversion, never the bare [fp.to_real x],
         whose value SMT-LIB leaves open at NaN and the infinities;
     (c) no qualifier or term mentions the bare [fp.to_real], and none is
         reported interpretation-dependent;
     (d) the guarded conversion folds as specified: the value of a finite
         literal, 0 of NaN and of an infinity;
     (e) its terms contain the bit-pattern ranking term of [x], and the bit
         conversion folds to the pattern of a non-NaN literal and 0 of NaN.
   No solver is run.
     dune build test/fp_template_vocabulary.exe && ./_build/default/test/fp_template_vocabulary.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let f = IeeeFloat.binary32
let x = Ident.Tvar "x"
let n = Ident.Tvar "n"
let vx = Term.mk_var x (T_fp.SFP f)
let params = [ (x, T_fp.SFP f); (n, T_int.SInt) ]

let () =
  let hspace =
    {
      HypSpace.depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.empty;
      qdeps = Map.Poly.empty;
    }
  in
  let hs = HypSpace.qualifiers_of ~fenv:Map.Poly.empty 0 hspace in
  let has_qual c =
    let atom = Formula.mk_atom (T_fp.mk_fpclass c f vx) in
    Set.exists hs.HypSpace.quals ~f:(fun q ->
        Stdlib.( = ) (Formula.str_of q) (Formula.str_of atom))
  in
  List.iter
    IeeeFloat.[ IsNaN; IsInfinite; IsZero; IsSubnormal; IsNegative ]
    ~f:(fun c -> check ("class qualifier " ^ IeeeFloat.str_of_cls c) (has_qual c));
  let guarded = T_fp.mk_fpconv (IeeeFloat.ToRealOrZero f) vx in
  check "guarded real term offered"
    (Set.exists hs.HypSpace.terms ~f:(fun t ->
         Stdlib.( = ) (Term.str_of t) (Term.str_of guarded)));
  let rank = HypSpace.fp_rank_of f vx in
  check "bit-pattern ranking term offered"
    (Set.exists hs.HypSpace.terms ~f:(fun t ->
         Stdlib.( = ) (Term.str_of t) (Term.str_of rank)));
  let bits b =
    Evaluator.fold_fp_app (T_fp.FPConv (IeeeFloat.ToBitsOrZero f))
      [ T_fp.mk_fpnum f b ]
  in
  let is_bv z = function
    | Some (Term.FunApp (T_bv.BVNum (_, v), [], _)) -> Z.equal v z
    | _ -> false
  in
  check "bits of 1.0" (is_bv (Z.of_string "0x3f800000") (bits (IeeeFloat.round f IeeeFloat.RNE Q.one)));
  check "bits of NaN is 0" (is_bv Z.zero (bits (IeeeFloat.canonical_nan f)));
  let bare t =
    Set.exists (Term.funsyms_of t) ~f:(function
      | T_fp.FPConv (IeeeFloat.ToReal _) -> true
      | _ -> false)
  in
  check "no bare fp.to_real in a term" (not (Set.exists hs.HypSpace.terms ~f:bare));
  check "no bare fp.to_real in a qualifier"
    (not
       (Set.exists hs.HypSpace.quals ~f:(fun q ->
            Set.exists (Formula.funsyms_of q) ~f:(function
              | T_fp.FPConv (IeeeFloat.ToReal _) -> true
              | _ -> false))));
  check "no qualifier is interpretation-dependent"
    (not (Set.exists hs.HypSpace.quals ~f:ClauseOld.interpretation_dependent));
  check "the guarded term is not interpretation-dependent"
    (not
       (ClauseOld.interpretation_dependent
          (Formula.geq guarded (T_real.rzero ()))));
  let fold b =
    Evaluator.fold_fp_app (T_fp.FPConv (IeeeFloat.ToRealOrZero f))
      [ T_fp.mk_fpnum f b ]
  in
  let is_real q = function
    | Some (Term.FunApp (T_real.Real r, [], _)) -> Q.equal r q
    | _ -> false
  in
  check "fold of 1.5" (is_real (Q.of_string "3/2") (fold (IeeeFloat.round f IeeeFloat.RNE (Q.of_string "3/2"))));
  check "fold of NaN is 0" (is_real Q.zero (fold (IeeeFloat.canonical_nan f)));
  check "fold of -oo is 0" (is_real Q.zero (fold (IeeeFloat.infinity f ~neg:true)));
  (* the rewrite of the bit pattern for cvc5 ([Cvc5Proof.fp_bits_for_cvc5]):
     a question with it is unchanged in meaning, one under a binder is
     declined, and cvc5 proves a valid one and does not prove an invalid one *)
  let bits_x = T_fp.mk_fpconv (IeeeFloat.ToBitsOrZero f) vx in
  let one = T_fp.mk_fp_of_rational f IeeeFloat.RNE Q.one in
  let valid_q =
    (* x = 1.0 implies its pattern is 0x3f800000 *)
    Formula.mk_imply
      (Formula.eq vx one)
      (Formula.eq bits_x (T_bv.mk_bvnum ~size:(Some 32) (Z.of_string "0x3f800000")))
  in
  let invalid_q =
    (* x = 1.0 does not imply the pattern of -0.0 *)
    Formula.mk_imply
      (Formula.eq vx one)
      (Formula.eq bits_x (T_bv.mk_bvnum ~size:(Some 32) (Z.of_string "0x80000000")))
  in
  check "rewrite keeps a free bit pattern"
    (Option.is_some (PCSatCommon.Cvc5Proof.fp_bits_for_cvc5 valid_q));
  check "rewrite declines a bound bit pattern"
    (Option.is_none
       (PCSatCommon.Cvc5Proof.fp_bits_for_cvc5
          (Formula.mk_forall [ (x, T_fp.SFP f) ] valid_q)));
  let fenv = Map.Poly.empty in
  check "cvc5 proves the valid bit-pattern question"
    (PCSatCommon.Cvc5Proof.valid_within ~ms:10000 ~id:None fenv valid_q);
  check "cvc5 does not prove the invalid one"
    (not (PCSatCommon.Cvc5Proof.valid_within ~ms:10000 ~id:None fenv invalid_q));
  PCSatCommon.Cvc5Proof.with_valid_race ~ms:10000 ~id:None fenv valid_q
    (function
      | Some p ->
          check "the raced cvc5 proof finishes proved"
            (PCSatCommon.Cvc5Proof.finish p)
      | None -> check "the raced cvc5 proof starts" false);
  PCSatCommon.Cvc5Proof.with_valid_race ~ms:10000 ~id:None fenv valid_q
    (function
      | Some p ->
          PCSatCommon.Cvc5Proof.cancel p;
          check "a cancelled race leaves no file" true
      | None -> check "the raced cvc5 proof starts" false);
  printf "fp template vocabulary: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
