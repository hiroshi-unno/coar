(* What does [Qual.extract_terms_from_quals ~skip_non_numeric:true] drop?

   With the switch, a qualifier that mentions the result parameter is not
   handed to quantifier elimination when the result sort is not an integer,
   a real or a bit-vector; it is dropped.  Off, [qelim (exists r. q)] is
   asked and its answer kept when it has no binder and is not ground.  Held
   here, with the real [Z3interface.qelim]:
     (a) over an [Int] result the switch changes nothing (the affine
         extraction answers, or [qelim] is asked as before);
     (b) over a [Seq Int] result, the switch keeps exactly the qualifiers
         that do not mention the result, and the switch-off result is that
         plus the answers [qelim] kept: the switch drops exactly those;
     (c) for single-atom qualifiers over the result -- [r = s ++ s],
         [len r > len s], [r[0] = x], [len r = x + len s], [r <> s],
         [x < len r] -- the switch-off run keeps nothing either (Z3 5.1's
         [qe] leaves a sequence binder in place, and the simplifier after it
         removes only an equation's binder, giving [true]), so for them the
         switch is exact; a change of Z3 that answers one of them with a
         qualifier over the arguments makes this check fail;
     (d) a conjunction [r = unit x /\ x > 0] is answered [x > 0] by the
         one-point rule, which the switch drops: the switch is not exact in
         general, and this records the shape that shows it.
     dune build test/skip_non_numeric_qelim.exe && ./_build/default/test/skip_non_numeric_qelim.exe *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let sq = T_seq.SSeq int
let s = Ident.Tvar "s"
let x = Ident.Tvar "x"
let r = Ident.Tvar "r"
let vs = Term.mk_var s sq
let vx = Term.mk_var x int
let vr = Term.mk_var r sq
let len t = T_seq.mk_len int t
let qelim = Z3Smt.Z3interface.qelim ~id:None ~fenv:Map.Poly.empty
let rest = Formula.geq vx (T_int.mk_int Z.zero)

let run skip params quals =
  Qual.extract_terms_from_quals ~skip_non_numeric:skip ~qelim params quals

let str_set qs = String.concat_map_set ~sep:", " ~f:Formula.str_of qs

let () =
  (* (a) *)
  let ri = Ident.Tvar "ri" in
  let vri = Term.mk_var ri int in
  let params_i = [ (s, sq); (x, int); (ri, int) ] in
  let quals_i =
    Set.Poly.of_list
      [
        Formula.eq vri (T_int.mk_add vx (len vs));
        Formula.gt vri (T_seq.mk_nth int vs (T_int.mk_int Z.zero));
        rest;
      ]
  in
  let qa, ta = run false params_i quals_i and qb, tb = run true params_i quals_i in
  check "(a) Int result: qualifiers unchanged by the switch" (Set.equal qa qb);
  check "(a) Int result: terms unchanged by the switch" (Set.equal ta tb);
  (* (b), (c) *)
  let params = [ (s, sq); (x, int); (r, sq) ] in
  let atoms =
    [
      ("r = s ++ s", Formula.eq vr (T_seq.mk_concat int vs vs));
      ("len r > len s", Formula.gt (len vr) (len vs));
      ( "r[0] = x",
        Formula.eq (T_seq.mk_nth int vr (T_int.mk_int Z.zero)) vx );
      ("len r = x + len s", Formula.eq (len vr) (T_int.mk_add vx (len vs)));
      ("r <> s", Formula.neq vr vs);
      ("x < len r", Formula.lt vx (len vr));
    ]
  in
  List.iter atoms ~f:(fun (name, q) ->
      let quals = Set.Poly.of_list [ q; rest ] in
      let off, _ = run false params quals and on, _ = run true params quals in
      check ("(b) " ^ name ^ ": the switch keeps the other qualifier")
        (Set.equal on (Set.Poly.singleton rest));
      check ("(b) " ^ name ^ ": switch-on is within switch-off")
        (Set.is_subset on ~of_:off);
      let kept = Set.diff off on in
      printf "%s: off keeps {%s}\n" name (str_set kept);
      check ("(c) " ^ name ^ ": qelim keeps nothing, the switch is exact")
        (Set.is_empty kept));
  (* (d) *)
  let conj =
    Formula.and_of
      [
        Formula.eq vr (T_seq.mk_unit int vx);
        Formula.gt vx (T_int.mk_int Z.zero);
      ]
  in
  let quals = Set.Poly.of_list [ conj; rest ] in
  let off, _ = run false params quals and on, _ = run true params quals in
  let kept = Set.diff off on in
  printf "r = unit x /\\ x > 0: off keeps {%s}\n" (str_set kept);
  check "(d) switch-on keeps only the other qualifier"
    (Set.equal on (Set.Poly.singleton rest));
  check "(d) the one-point answer over the arguments is what the switch drops"
    (Set.length kept = 1
    && Set.for_all kept ~f:(fun q ->
        Set.is_subset (Formula.tvs_of q) ~of_:(Set.Poly.singleton x)));
  printf "skip_non_numeric_qelim: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
