(* Do the two candidate rules of the zero-unknown verdict's integer
 * instantiation for index maps keep their contracts?
 *
 * [array_read_int_candidates]: an integer existential read only as an array
 * index, [a[x + d]], is offered [u - d] for every read [a[u]] of the same
 * array outside every binder.  The clause is the shape of a filter's index
 * map joined from two:
 *   0 <= p /\ 0 <= q
 *   /\ (i < m => exists k. 0 <= k < p /\ f1[k] = i)
 *   /\ (i >= m => exists k. 0 <= k < q /\ f2[k] = i - m)
 *   => exists j. 0 <= j < p + q /\ ite (j < p) f1[j] (f2[j - p] + m) = i
 * whose witness is the premise's [k] (first case) or [k + p] (second); the
 * premises' existentials become fresh variables in the first round, and only
 * the reads [f1[k]], [f2[k]] name them.
 *
 * [index_map_shift_candidates] (with [instantiate_element_binders]): an
 * existential over an array [Int -> Int] is offered the shifts [lambda k. k +
 * len u] by the proper prefixes of a concatenation the clause mentions, and
 * the identity.  The clause is a filter's index map after one accepted item
 * [e] following refused items [t]:
 *   exists f. forall i. !(0 <= i < 1) \/ nth (t ++ [e]) f[i] = nth [e] i
 *
 * [index_map_join_candidates] (with [instantiate_element_binders]): an
 * existential over an array [Int -> Int] is offered the joins of two free
 * index maps at the length of a prefix of one concatenation of its body, the
 * second shifted by the length of a prefix of another:
 *   maps(f1, s1, ab) /\ maps(f2, s2, bc)
 *   => exists f. forall i. 0 <= i < len (ab ++ bc) => (s1 ++ s2)[f[i]] = (ab ++ bc)[i]
 *
 * [literal_range_int_candidates]: an integer existential is offered the few
 * integers its own one-variable conjuncts allow:
 *   g[0] = i => exists j. 0 <= j < 1 /\ g[j] = i
 * (the array-read rule would offer 0 here too, so it is left off).
 *
 * [element_candidates_through_constructors] (with [instantiate_element_binders]):
 * an element binder that is a constructor's argument at an array index is
 * offered the argument at that place of a read outside the quantifier:
 *   (forall c d. post[mk c d] => hm[mk c d]) /\ post[mk a b] => hm[mk a b]
 *
 * [instantiate_index_map_binders]: the index-map binder of the shift clause
 * is instantiated with [instantiate_element_binders] off, and the element
 * binders of the constructor clause are left as they are.
 *
 * [bool_binder_candidates]: an existential that binds a [Bool] is
 * instantiated at both values:
 *   (forall b. pb[b] => q) /\ pb[true] => q
 *
 * Not checked here: [nested_focus_forms], which only passes [~equated
 * ~nested ~keep_first] to the focused forms' integer instantiation.
 *
 * Checked, with Z3 deciding validity:
 *   - each switch on: the instantiated form is valid (it proves the clause);
 *   - each switch off: it is not, and it is the form built before the switch
 *     was touched;
 *   - a clause with no array read (resp. no index-map binder) gets the same
 *     form on and off.
 *
 * Build and run with
 *   dune build test/index_map_witness.exe && ./_build/default/test/index_map_witness.exe *)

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
let asrt = T_array.mk_array_sort isrt isrt
let si = T_seq.SSeq isrt
let int n = T_int.mk_int (Z.of_int n)
let ivar n = Term.mk_var (Ident.Tvar n) isrt
let avar n = Term.mk_var (Ident.Tvar n) asrt
let svar n = Term.mk_var (Ident.Tvar n) si
let rd a i = T_array.mk_select isrt isrt a i
let fenv = Map.Poly.empty

let valid phi =
  match Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None fenv phi with
  | `Valid -> true
  | `Invalid _ -> false
  | `Unknown r ->
      printf "  (Z3: unknown, %s)\n" r;
      false
  | _ ->
      printf "  (Z3: timeout)\n";
      false

let between lo x hi = Formula.and_of [ Formula.leq lo x; Formula.lt x hi ]

let i = ivar "i"
let m = ivar "m"
let p = ivar "p"
let q = ivar "q"
let f1 = avar "f1"
let f2 = avar "f2"

let exists_int n body = Formula.mk_exists [ (Ident.Tvar n, isrt) ] body

let joined_clause =
  let k = ivar "k" and j = ivar "j" in
  Formula.mk_imply
    (Formula.and_of
       [
         Formula.leq (int 0) p;
         Formula.leq (int 0) q;
         Formula.mk_imply (Formula.lt i m)
           (exists_int "k"
              (Formula.and_of [ between (int 0) k p; Formula.eq (rd f1 k) i ]));
         Formula.mk_imply (Formula.geq i m)
           (exists_int "k"
              (Formula.and_of
                 [ between (int 0) k q; Formula.eq (rd f2 k) (T_int.mk_sub i m) ]));
       ])
    (exists_int "j"
       (Formula.and_of
          [
            between (int 0) j (T_int.mk_add p q);
            Formula.eq
              (T_bool.ifte (Formula.lt j p) (rd f1 j)
                 (T_int.mk_add (rd f2 (T_int.mk_sub j p)) m))
              i;
          ]))

(* no array is read: the switch has nothing to offer *)
let no_read_clause =
  let k = ivar "k" in
  Formula.mk_imply
    (Formula.geq i (int 0))
    (exists_int "k" (Formula.and_of [ between (int 0) k p; Formula.eq k i ]))

let shift_clause =
  let t = svar "t" and e = ivar "e" in
  let s = T_seq.mk_concat isrt t (T_seq.mk_unit isrt e) in
  let f = avar "f" and ix = ivar "ix" in
  Formula.mk_exists
    [ (Ident.Tvar "f", asrt) ]
    (Formula.mk_forall
       [ (Ident.Tvar "ix", isrt) ]
       (Formula.mk_or
          (Formula.mk_neg (between (int 0) ix (int 1)))
          (Formula.eq
             (T_seq.mk_nth isrt s (rd f ix))
             (T_seq.mk_nth isrt (T_seq.mk_unit isrt e) ix))))

(* [index_map_join_candidates]: the index map of [ab ++ bc] over [s1 ++ s2]
   is [f1] and [f2] joined at [len ab], the second shifted by [len s1]:
     (forall i. 0 <= i < len ab => 0 <= f1[i] < len s1 /\ s1[f1[i]] = ab[i])
     /\ (forall i. 0 <= i < len bc => 0 <= f2[i] < len s2 /\ s2[f2[i]] = bc[i])
     => exists f. forall i. 0 <= i < len (ab ++ bc) =>
          (s1 ++ s2)[f[i]] = (ab ++ bc)[i] *)
let join_clause =
  let ab = svar "ab" and bc = svar "bc" and s1 = svar "s1" and s2 = svar "s2" in
  let ix = ivar "ix" and f = avar "f" in
  let maps fm s v =
    Formula.mk_forall
      [ (Ident.Tvar "ix", isrt) ]
      (Formula.mk_imply
         (between (int 0) ix (T_seq.mk_len isrt v))
         (Formula.and_of
            [
              between (int 0) (rd fm ix) (T_seq.mk_len isrt s);
              Formula.eq (T_seq.mk_nth isrt s (rd fm ix)) (T_seq.mk_nth isrt v ix);
            ]))
  in
  let cat a b = T_seq.mk_concat isrt a b in
  Formula.mk_imply
    (Formula.and_of [ maps f1 s1 ab; maps f2 s2 bc ])
    (Formula.mk_exists
       [ (Ident.Tvar "f", asrt) ]
       (Formula.mk_forall
          [ (Ident.Tvar "ix", isrt) ]
          (Formula.mk_imply
             (between (int 0) ix (T_seq.mk_len isrt (cat ab bc)))
             (Formula.eq
                (T_seq.mk_nth isrt (cat s1 s2) (rd f ix))
                (T_seq.mk_nth isrt (cat ab bc) ix)))))

(* an existential over a Bool-valued array is no index map *)
let not_index_map_clause =
  let b = Term.mk_var (Ident.Tvar "b") (T_array.mk_array_sort isrt T_bool.SBool) in
  Formula.mk_exists
    [ (Ident.Tvar "b", T_array.mk_array_sort isrt T_bool.SBool) ]
    (Formula.eq (T_array.mk_select isrt T_bool.SBool b (int 0)) (T_bool.mk_true ()))

(* printed with every fresh name made the same: the skolem constants of two
   calls are drawn from one counter *)
let shape phi =
  Str.global_replace (Str.regexp "#tvar[0-9]+") "#v" (Formula.str_of phi)

let piece c = Ast.Evaluator.simplify (Formula.nnf_of c)

let with_switch r v f =
  let old = !r in
  r := v;
  Exn.protect ~f ~finally:(fun () -> r := old)

let inst c = Inst.instantiate_int (piece c)

let () =
  (* array_read_int_candidates *)
  let before = inst joined_clause in
  let on = with_switch Inst.array_read_int_candidates true (fun () -> inst joined_clause) in
  let off = with_switch Inst.array_read_int_candidates false (fun () -> inst joined_clause) in
  check "array reads on: the instantiated form is valid" (valid on);
  check "array reads off: the instantiated form is not valid" (not (valid off));
  check "array reads off: the form built before the switch was touched"
    (String.equal (shape off) (shape before));
  let nr_on =
    with_switch Inst.array_read_int_candidates true (fun () -> inst no_read_clause)
  in
  let nr_off = inst no_read_clause in
  check "no array read: same form on and off"
    (String.equal (shape nr_on) (shape nr_off));
  (* index_map_shift_candidates, beside instantiate_element_binders *)
  with_switch Inst.instantiate_element_binders true (fun () ->
      let before = inst shift_clause in
      let on =
        with_switch Inst.index_map_shift_candidates true (fun () ->
            inst shift_clause)
      in
      let off = inst shift_clause in
      check "shift maps on: the instantiated form is valid" (valid on);
      check "shift maps off: the instantiated form is not valid" (not (valid off));
      check "shift maps off: the form built before the switch was touched"
        (String.equal (shape off) (shape before));
      let nm_on =
        with_switch Inst.index_map_shift_candidates true (fun () ->
            inst not_index_map_clause)
      in
      let nm_off = inst not_index_map_clause in
      check "no index-map binder: same form on and off"
        (String.equal (shape nm_on) (shape nm_off));
      (* a shift read at every index is no witness in every model of the
         array axioms (the arrays differing from a constant at finitely many
         indices are one, and hold no [lambda k. k + len t]), so it is not
         offered; read over a bounded range it is, guarded *)
      let t = svar "t" and f = avar "f" and ix = ivar "ix" in
      let shifted =
        Formula.eq (rd f ix) (T_int.mk_add ix (T_seq.mk_len isrt t))
      in
      let ex body =
        Formula.mk_exists [ (Ident.Tvar "f", asrt) ]
          (Formula.mk_forall [ (Ident.Tvar "ix", isrt) ] body)
      in
      let everywhere = ex shifted in
      let in_range =
        ex (Formula.mk_or (Formula.mk_neg (between (int 0) ix (int 3))) shifted)
      in
      let ev_on =
        with_switch Inst.index_map_shift_candidates true (fun () ->
            inst everywhere)
      in
      check "shift read at every index: not proved" (not (valid ev_on));
      let ir_on =
        with_switch Inst.index_map_shift_candidates true (fun () ->
            inst in_range)
      in
      check "shift read over [0, 3): proved" (valid ir_on));
  (* index_map_join_candidates, beside instantiate_element_binders *)
  with_switch Inst.instantiate_element_binders true (fun () ->
      let before = inst join_clause in
      let on =
        with_switch Inst.index_map_join_candidates true (fun () ->
            inst join_clause)
      in
      let off = inst join_clause in
      (* as the deep form asks it: reads of a concatenation split by index
         (exact), then simplified *)
      let split phi =
        Ast.Evaluator.simplify (Ast.Evaluator.rewrite_seq_read_over_concat phi)
      in
      check "join maps on: the instantiated form, reads split, is valid"
        (valid (split on));
      check "join maps off: the same, not valid" (not (valid (split off)));
      check "join maps off: the instantiated form is not valid" (not (valid off));
      check "join maps off: the form built before the switch was touched"
        (String.equal (shape off) (shape before));
      (* the shift clause mentions one concatenation: no cut and shift from
         two different ones, so nothing to join *)
      let sh_on =
        with_switch Inst.index_map_join_candidates true (fun () ->
            inst shift_clause)
      in
      let sh_off = inst shift_clause in
      check "one concatenation only: same form on and off"
        (String.equal (shape sh_on) (shape sh_off)));
  (* literal_range_int_candidates: exists j. 0 <= j < 1 /\ g[j] = i, with
     g[0] = i known *)
  let g = avar "g" and j = ivar "j" in
  let lit_clause =
    Formula.mk_imply
      (Formula.eq (rd g (int 0)) i)
      (exists_int "j" (Formula.and_of [ between (int 0) j (int 1); Formula.eq (rd g j) i ]))
  in
  let before = inst lit_clause in
  let on =
    with_switch Inst.literal_range_int_candidates true (fun () -> inst lit_clause)
  in
  let off = inst lit_clause in
  check "literal range on: the instantiated form is valid" (valid on);
  check "literal range off: the form built before the switch was touched"
    (String.equal (shape off) (shape before));
  (* element_candidates_through_constructors (with element binders): a law
     over a closure's states read at [mut c d] *)
  let usort = T_dt.SUS ("U", []) in
  let mdt =
    let dt = Datatype.make "M" [ Datatype.mk_dt "M" [] ] Datatype.FDt in
    Datatype.add_cons dt
      (Datatype.mk_cons "mk"
         ~sels:[ Datatype.mk_sel "mk.0" usort; Datatype.mk_sel "mk.1" usort ])
  in
  let msort = T_dt.SDT mdt in
  let post = Term.mk_var (Ident.Tvar "post") (T_array.mk_array_sort msort T_bool.SBool) in
  let uv n = Term.mk_var (Ident.Tvar n) usort in
  let holds_post c d =
    Formula.eq (T_array.mk_select msort T_bool.SBool post (T_dt.mk_cons mdt "mk" [ c; d ]))
      (T_bool.mk_true ())
  in
  (* the law's conclusion reads its binders only through [mk c d], so that
     the plain rule (a binder that is an index itself) offers nothing *)
  let hist_of c d =
    Formula.eq
      (T_array.mk_select msort T_bool.SBool
         (Term.mk_var (Ident.Tvar "hm") (T_array.mk_array_sort msort T_bool.SBool))
         (T_dt.mk_cons mdt "mk" [ c; d ]))
      (T_bool.mk_true ())
  in
  let law_clause =
    Formula.mk_imply
      (Formula.and_of
         [
           Formula.mk_forall
             [ (Ident.Tvar "c", usort); (Ident.Tvar "d", usort) ]
             (Formula.mk_imply (holds_post (uv "c") (uv "d")) (hist_of (uv "c") (uv "d")));
           holds_post (uv "a") (uv "b");
         ])
      (hist_of (uv "a") (uv "b"))
  in
  with_switch Inst.instantiate_element_binders true (fun () ->
      let before = inst law_clause in
      let on =
        with_switch Inst.element_candidates_through_constructors true (fun () ->
            inst law_clause)
      in
      let off = inst law_clause in
      check "constructor elements on: the instantiated form is valid" (valid on);
      check "constructor elements off: the instantiated form is not valid"
        (not (valid off));
      check "constructor elements off: the form built before the switch was touched"
        (String.equal (shape off) (shape before)));
  (* instantiate_index_map_binders: an index map instantiated with the
     element binders off, and an element binder of an uninterpreted sort
     still replaced by [false] *)
  with_switch Inst.index_map_shift_candidates true (fun () ->
      let off = inst shift_clause in
      let on =
        with_switch Inst.instantiate_index_map_binders true (fun () ->
            inst shift_clause)
      in
      check "index-map binders on, element binders off: shift form valid"
        (valid on);
      check "index-map binders off, element binders off: shift form not valid"
        (not (valid off)));
  with_switch Inst.element_candidates_through_constructors true (fun () ->
      let off = inst law_clause in
      let on =
        with_switch Inst.instantiate_index_map_binders true (fun () ->
            inst law_clause)
      in
      check "index-map binders on: an element binder's form is unchanged"
        (String.equal (shape on) (shape off)));
  (* bool_binder_candidates: (forall b. !p[b] \/ q) /\ p[true] => q *)
  let pb = Term.mk_var (Ident.Tvar "pb") (T_array.mk_array_sort T_bool.SBool T_bool.SBool) in
  let q = Formula.eq (Term.mk_var (Ident.Tvar "qb") T_bool.SBool) (T_bool.mk_true ()) in
  let pat t = Formula.eq (T_array.mk_select T_bool.SBool T_bool.SBool pb t) (T_bool.mk_true ()) in
  let bool_clause =
    Formula.mk_imply
      (Formula.and_of
         [
           Formula.mk_forall [ (Ident.Tvar "bb", T_bool.SBool) ]
             (Formula.mk_imply (pat (Term.mk_var (Ident.Tvar "bb") T_bool.SBool)) q);
           pat (T_bool.mk_true ());
         ])
      q
  in
  let before = inst bool_clause in
  let on = with_switch Inst.bool_binder_candidates true (fun () -> inst bool_clause) in
  let off = inst bool_clause in
  check "Bool binders on: the instantiated form is valid" (valid on);
  check "Bool binders off: the instantiated form is not valid" (not (valid off));
  check "Bool binders off: the form built before the switch was touched"
    (String.equal (shape off) (shape before));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
