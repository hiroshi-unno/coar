(* Does offering an integer binder the positions [t - len u] and [t + len u]
 * in the sequence instantiation of the zero-unknown verdict instantiate a
 * prefix lemma where the goal needs it, and change nothing with the switch off
 * or where there is no such term?  The clause is shaped like a use of a lemma
 * over prefixes of a concatenation:
 *   (forall k. !(0 <= k <= len x) \/ h ++ (x ++ y)[0..k] = h ++ x[0..k])
 *     => nth (ab ++ c) i = nth c (i - len ab)
 * whose premise, after negation normal form, is an integer existential over
 * [k], a bound of two extractions; no other rule offers [k] anything.  With
 * the switch on it is instantiated at [i - len ab], the goal's read index less
 * the length the goal mentions.  Checked below, with every form the verdict
 * would ask recorded and nothing asked of a solver:
 *   - switch on: the integer instantiation holds [x[0 .. i - len ab]], and
 *     some form [prove_valid] asks holds an extraction at a bound over [i]
 *     and [ab];
 *   - switch off: neither, and the forms are the ones built without the
 *     switch having been touched;
 *   - a clause whose binder is a read index but which mentions no length,
 *     and one that mentions a length but whose binder is no position, get
 *     the same forms on and off;
 *   - where the other rules offer candidates, the switch keeps every one of
 *     them;
 *   - with [offset_int_candidates_chain_only] as well, only the lengths of
 *     chain operands are used: on a clause with the chained premises
 *     [q(a, x0, b)], [q(b, x1, c)] and a lemma over prefixes of [x0 ++ x1],
 *     the lemma is instantiated at [i - len x0] and not at [i - len ab], and
 *     a clause with no chained pair gets the forms it gets with the offset
 *     rule off.
 *
 * Build and run with
 *   dune build test/seq_offset_int.exe && ./_build/default/test/seq_offset_int.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let si = T_seq.SSeq T_int.SInt
let svar n = Term.mk_var (Ident.Tvar n) si
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let cat a b = T_seq.mk_concat T_int.SInt a b
let len = T_seq.mk_len T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let prefix s k = T_seq.mk_extract T_int.SInt s (int 0) k

let forall_int ns body =
  Formula.mk_forall (List.map ns ~f:(fun n -> (Ident.Tvar n, T_int.SInt))) body

let k = ivar "k"
let i = ivar "i"

let lemma =
  forall_int [ "k" ]
    (Formula.mk_or
       (Formula.mk_neg
          (Formula.and_of
             [ Formula.leq (int 0) k; Formula.leq k (len (svar "x")) ]))
       (Formula.eq
          (cat (svar "h") (prefix (cat (svar "x") (svar "y")) k))
          (cat (svar "h") (prefix (svar "x") k))))

let goal =
  Formula.eq
    (nth (cat (svar "ab") (svar "c")) i)
    (nth (svar "c") (T_int.mk_sub i (len (svar "ab"))))

let clause = Formula.mk_imply lemma goal

(* the binder is a read index, but no length occurs outside it *)
let clause_no_len =
  Formula.mk_imply
    (forall_int [ "k" ] (Formula.geq (nth (svar "x") k) (int 0)))
    (Formula.geq (nth (svar "x") i) (int 0))

(* a length occurs, but the binder is no position *)
let clause_no_pos =
  Formula.mk_imply (forall_int [ "k" ] (Formula.geq k (len (svar "ab")))) goal

(* the binder is a read index of an operand of a concatenation the goal reads,
   so the read rule already offers [i - len ab] and more *)
let clause_existing =
  Formula.mk_imply
    (forall_int [ "k" ] (Formula.geq (nth (svar "c") k) (int 0)))
    (Formula.geq (nth (cat (svar "ab") (svar "c")) i) (int 0))

let norm t =
  Ast.AffineTerm.mk_int_term
    (Ast.Normalizer.linear_int_monomials_of (Ast.Value.Int Z.one) t)

let piece c = Ast.Evaluator.simplify (Formula.nnf_of c)

let int_inst ~switch c =
  Inst.offset_int_candidates := switch;
  let r = Inst.instantiate_int (piece c) in
  Inst.offset_int_candidates := false;
  r

let forms_asked ~switch c =
  Inst.offset_int_candidates := switch;
  let asked = ref [] in
  let r =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.offset_int_candidates := false;
  (r, List.rev !asked)

let terms_of phi = Formula.filtered_terms_of phi ~f:(fun _ -> true)

let has_exact_instance phi =
  let want = prefix (svar "x") (norm (T_int.mk_sub i (len (svar "ab")))) in
  Set.mem (terms_of phi) want

let names t = Set.Poly.map (Term.tvs_of t) ~f:Ident.name_of_tvar

(* an extraction whose bounds mention both [i] and [ab] *)
let has_offset_extract phi =
  Set.exists (terms_of phi) ~f:(function
    | Term.FunApp (T_seq.SqExtract _, [ _; o; l ], _) ->
        let ns = Set.union (names o) (names l) in
        Set.mem ns "i" && Set.mem ns "ab"
    | _ -> false)

(* chained premises q(a, x0, b), q(b, x1, c) beside a prefix lemma over
   x0 ++ x1 and a goal that also mentions [len ab], a non-chain length *)
let q =
  Term.mk_var (Ident.Tvar "q")
    (T_array.mk_array_sort T_int.SInt
       (T_array.mk_array_sort si (T_array.mk_array_sort T_int.SInt T_bool.SBool)))

let holds a s b =
  Formula.eq (T_array.mk_select_app q [ a; s; b ]) (T_bool.mk_true ())

let clause_chain =
  let x0 = svar "x0" and x1 = svar "x1" in
  Formula.mk_imply
    (Formula.and_of
       [
         holds (ivar "a") x0 (ivar "b");
         holds (ivar "b") x1 (ivar "c");
         forall_int [ "k" ]
           (Formula.mk_or
              (Formula.mk_neg
                 (Formula.and_of [ Formula.leq (int 0) k; Formula.leq k (len x0) ]))
              (Formula.eq (prefix (cat x0 x1) k) (prefix x0 k)));
       ])
    (Formula.and_of
       [
         Formula.eq (nth (cat x0 x1) i) (nth x1 (T_int.mk_sub i (len x0)));
         Formula.geq (len (svar "ab")) (int 0);
       ])

let int_inst_chain ~chain_only c =
  Inst.offset_int_candidates_chain_only := chain_only;
  let r = int_inst ~switch:true c in
  Inst.offset_int_candidates_chain_only := false;
  r

let has_prefix_at s bound phi =
  Set.mem (terms_of phi) (prefix (svar s) (norm bound))

let atoms phi =
  let p, n = Formula.atoms_of phi in
  Set.union p n

let () =
  let on_int = int_inst ~switch:true clause in
  let off_int = int_inst ~switch:false clause in
  check "on: the lemma is instantiated at k := i - len ab"
    (has_exact_instance on_int);
  check "off: the lemma is not instantiated there"
    (not (has_exact_instance off_int));
  check "off: the integer instantiation is as before the switch was touched"
    (Stdlib.( = ) off_int (Inst.instantiate_int (piece clause)));
  let r_on, on = forms_asked ~switch:true clause in
  let r_off, off = forms_asked ~switch:false clause in
  let _, fresh = forms_asked ~switch:false clause in
  check "on: answer is Undecided (nothing proved)"
    (Stdlib.( = ) r_on `Undecided);
  check "off: answer is Undecided (nothing proved)"
    (Stdlib.( = ) r_off `Undecided);
  check "on: some form holds an extraction at a bound over i and ab"
    (List.exists on ~f:has_offset_extract);
  check "off: no form does" (not (List.exists off ~f:has_offset_extract));
  check "off: the forms are the same as a second run off"
    (List.equal Stdlib.( = ) off fresh);
  List.iter
    [
      ("no length outside the binder", clause_no_len);
      ("binder is no position", clause_no_pos);
    ]
    ~f:(fun (name, c) ->
      check
        (name ^ ": integer instantiation the same on and off")
        (Stdlib.( = ) (int_inst ~switch:true c) (int_inst ~switch:false c));
      let _, on = forms_asked ~switch:true c in
      let _, off = forms_asked ~switch:false c in
      check
        (name ^ ": forms the same on and off")
        (List.equal Stdlib.( = ) on off));
  let on_e = int_inst ~switch:true clause_existing in
  let off_e = int_inst ~switch:false clause_existing in
  check "other rules' candidates: some are offered with the switch off"
    (not (Formula.is_false off_e));
  check "other rules' candidates: every atom off is still there on"
    (Set.is_subset (atoms off_e) ~of_:(atoms on_e));
  let on_c = int_inst_chain ~chain_only:false clause_chain in
  let only_c = int_inst_chain ~chain_only:true clause_chain in
  let ilen s = T_int.mk_sub i (len (svar s)) in
  check "chain: unrestricted offers k := i - len x0"
    (has_prefix_at "x0" (ilen "x0") on_c);
  check "chain: unrestricted also offers k := i - len ab"
    (has_prefix_at "x0" (ilen "ab") on_c);
  check "chain only: k := i - len x0 is kept"
    (has_prefix_at "x0" (ilen "x0") only_c);
  check "chain only: k := i - len ab is not offered"
    (not (has_prefix_at "x0" (ilen "ab") only_c));
  check "chain only, no chained pair: same as the offset rule off"
    (Stdlib.( = )
       (int_inst_chain ~chain_only:true clause)
       (int_inst ~switch:false clause));
  printf "seq_offset_int: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
