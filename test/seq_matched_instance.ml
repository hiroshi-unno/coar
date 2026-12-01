(* The matched-instance form of the zero-unknown verdict's sequence
 * instantiation (SeqInstantiation.matched_instance_form, switch
 * zero_unknown.matched_instances.forms) and the earlier-pieces hypotheses
 * (SeqInstantiation.with_earlier_pieces).
 *
 * Each piece below is written in the negation normal form the verdict asks,
 * a premise lemma appearing as a positive existential over its negation.
 * Checked, each validity or satisfiability question asked of Z3:
 *   - history: a goal about [h0 ++ extract (a ++ b) 0 k0] beside the negated
 *     lemma [forall h x y k. 0 <= k <= len x => h ++ extract (x ++ y) 0 k =
 *     h ++ extract x 0 k]; the form binds nothing, is valid, and implies the
 *     piece; the piece with the lemma dropped is not valid (so the instance
 *     the matching found is what proves it); and a goal that never writes
 *     the lemma's left-hand side gets no instance and a form that is not
 *     valid (the matching invents no term);
 *   - rounds: a goal [exists w. len w = len t /\ forall k. ... w[k] = t[k]]
 *     beside the negated pointwise premise [forall i. ... s[i] = t[i]] and
 *     [len s = len t]: one round leaves the premise with no instance (the
 *     goal's index is still bound) and the form is not valid; two rounds
 *     instantiate the goal at [s], skolemize its index, match the premise
 *     at it, and the form is valid and implies the piece;
 *   - earlier pieces: a clause [G \/ (A /\ B)] whose piece for [B] needs
 *     [A] (a universal over a variable only [A]'s piece has) as a lemma; the
 *     hypothesis added to [B]'s piece binds exactly that variable, does not
 *     repeat the disjuncts the two pieces share, and with it the matched form
 *     of [B]'s piece is valid where [B]'s piece alone is not; the pieces are
 *     returned unchanged when there is nothing earlier;
 *   - element candidates (zero_unknown.matched_instances.element):
 *     a goal [exists w. len w = 1 /\ w[0] = e0] and a chain step [exists w.
 *     len w = n0 + 1 /\ e0 = w[n0] /\ forall k < n0. w[k] = f0[k]] get no
 *     instance, and a form that is not valid, with the switch off; on, the
 *     forms are valid and bind nothing, the unit [seq.unit e0] is the first
 *     candidate, [f0 ++ seq.unit e0] is offered, every candidate is closed in
 *     the piece, and an element naming a binder of the block gives none;
 *   - pointwise-definition candidates (same switch): a concatenation stated
 *     pointwise ([len v = len a + len b], [v[k] = a[k]] below [len a], [v[k]
 *     = b[k - len a]] above) gets [a ++ b] first and [a] beside it, and the
 *     form is valid where, off, it is not;
 *   - the switch: off, the forms of a piece are those of the run before;
 *     on, the matched forms are asked first and the others follow in order;
 *   - the size bound (zero_unknown.matched_instances.max_form_size): a form whose
 *     estimate is at the bound is the unbounded form, one past it is not
 *     built; in [prove_valid] and [prove_valid_deep] a form past the bound
 *     is skipped and the others are still asked, and at the bound the asks
 *     are those without it.
 *
 * Build and run with
 *   dune build test/seq_matched_instance.exe && ./_build/default/test/seq_matched_instance.exe
 * Expected output: "N ok, 0 violations, 0 undecided". *)
open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let violation fmt =
  Printf.ksprintf
    (fun s ->
      incr bad;
      printf "VIOLATION: %s\n" s)
    fmt

let check what cond = if cond then incr ok else violation "%s" what

let sat q =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ q ]
  with
  | `Unsat -> Some false
  | `Sat _ -> Some true
  | _ -> None

let valid what phi =
  match sat (Formula.mk_neg phi) with
  | Some false -> incr ok
  | Some true -> violation "%s: not valid: %s" what (Formula.str_of phi)
  | None ->
      incr undecided;
      printf "UNDECIDED (%s)\n" what

let not_valid what phi =
  match sat (Formula.mk_neg phi) with
  | Some true -> incr ok
  | Some false -> violation "%s: valid, expected not: %s" what (Formula.str_of phi)
  | None ->
      incr undecided;
      printf "UNDECIDED (%s)\n" what

let implies what f g = valid what (Formula.mk_imply f g)

let rec binds_anything = function
  | Formula.Bind _ -> true
  | Formula.UnaryOp (_, p, _) -> binds_anything p
  | Formula.BinaryOp (_, p, q, _) -> binds_anything p || binds_anything q
  | _ -> false

let se = T_int.SInt
let si = T_seq.SSeq se
let st = T_int.SInt
let v n s = Term.mk_var (Ident.Tvar n) s
let sv n = v n si
let iv n = v n st
let cat a b = T_seq.mk_concat se a b
let len s = T_seq.mk_len se s
let nth s i = T_seq.mk_nth se s i
let prefix s k = T_seq.mk_extract se s (T_int.zero ()) k
let zero = T_int.zero ()

(* ---- history ---- *)

(* [q] an uninterpreted relation on sequences, so that the lemma is a premise
   and not a theorem the solver would prove by itself *)
let q = v "q" (T_array.mk_array_sort si T_bool.SBool)
let q_of t = Formula.eq (T_array.mk_select_app q [ t ]) (T_bool.mk_true ())
let h0 = sv "h0" and a = sv "a" and b = sv "b" and k0 = iv "k0"

(* the lemma [forall h x y k. 0 <= k <= len x =>
   q (h ++ extract x 0 k) => q (h ++ extract (x ++ y) 0 (k + len y))],
   negated; not a theorem, [q] being arbitrary *)
let not_history_lemma =
  let h = sv "lh" and x = sv "lx" and y = sv "ly" and k = iv "lk" in
  Formula.mk_exists
    [
      (Ident.Tvar "lh", si); (Ident.Tvar "lx", si); (Ident.Tvar "ly", si);
      (Ident.Tvar "lk", st);
    ]
    (Formula.and_of
       [
         Formula.leq zero k;
         Formula.leq k (len x);
         q_of (cat h (prefix x k));
         Formula.mk_neg
           (q_of (cat h (prefix (cat x y) (T_int.mk_add k (len y)))));
       ])

let history_goal =
  Formula.or_of
    [
      Formula.lt k0 zero;
      Formula.gt k0 (len a);
      Formula.mk_neg (q_of (cat h0 (prefix a k0)));
      q_of (cat h0 (prefix (cat a b) (T_int.mk_add k0 (len b))));
    ]

let history_piece = Formula.or_of [ not_history_lemma; history_goal ]

let () =
  let f = Inst.matched_instance_form history_piece in
  check "history: the form binds nothing" (not (binds_anything f));
  valid "history: the form is valid" f;
  implies "history: the form implies the piece" f history_piece;
  not_valid "history: the piece without the lemma is not valid" history_goal;
  (* a goal that never writes the lemma's left-hand side *)
  let other_goal =
    Formula.or_of
      [
        Formula.lt k0 zero;
        Formula.gt k0 (len a);
        Formula.mk_neg (q_of (cat h0 (prefix a k0)));
        q_of (cat h0 (cat a b));
      ]
  in
  let g =
    Inst.matched_instance_form (Formula.or_of [ not_history_lemma; other_goal ])
  in
  check "history: no matching term, nothing bound" (not (binds_anything g));
  not_valid "history: no matching term, the form is not valid" g

(* ---- rounds ---- *)

let s = sv "s" and t = sv "t"

let not_pointwise =
  let i = iv "pi" in
  Formula.mk_exists
    [ (Ident.Tvar "pi", st) ]
    (Formula.and_of
       [ Formula.leq zero i; Formula.lt i (len s); Formula.neq (nth s i) (nth t i) ])

(* [pp] holds of [s] only, so [w := s] is the one witness, and it needs the
   premise at the goal's index *)
let pp = v "pp" (T_array.mk_array_sort si T_bool.SBool)
let pp_of t = Formula.eq (T_array.mk_select_app pp [ t ]) (T_bool.mk_true ())

let copy_goal =
  let w = sv "gw" and k = iv "gk" in
  Formula.mk_exists
    [ (Ident.Tvar "gw", si) ]
    (Formula.and_of
       [
         pp_of w;
         Formula.eq (len w) (len t);
         Formula.mk_forall
           [ (Ident.Tvar "gk", st) ]
           (Formula.or_of
              [ Formula.lt k zero; Formula.geq k (len w); Formula.eq (nth w k) (nth t k) ]);
       ])

let rounds_piece =
  Formula.or_of
    [
      not_pointwise;
      Formula.mk_neg (pp_of s);
      Formula.neq (len s) (len t);
      copy_goal;
    ]

let () =
  let f1 = Inst.matched_instance_form rounds_piece in
  not_valid "rounds: one round, the form is not valid" f1;
  let f2 = Inst.matched_instance_form ~rounds:2 rounds_piece in
  check "rounds: two rounds, the form binds nothing" (not (binds_anything f2));
  valid "rounds: two rounds, the form is valid" f2;
  implies "rounds: two rounds, the form implies the piece" f2 rounds_piece

(* ---- earlier pieces ---- *)

let fa = v "fa" (T_array.mk_array_sort st st)
let fa_at x = T_array.mk_select_app fa [ x ]
let one = T_int.one ()
let c = iv "c" and z1 = iv "z1"

(* G: the hypothesis [forall z. z > 0 => fa z > 0], negated *)
let gamma =
  let z = iv "gz" in
  Formula.mk_exists
    [ (Ident.Tvar "gz", st) ]
    (Formula.and_of [ Formula.gt z zero; Formula.leq (fa_at z) zero ])

(* A, over [z1] only: z1 > 0 => fa z1 >= 1; B, over [c]: c > 0 => fa c + 1 > 1 *)
let piece_a = Formula.or_of [ gamma; Formula.leq z1 zero; Formula.geq (fa_at z1) one ]

let piece_b =
  Formula.or_of
    [ gamma; Formula.leq c zero; Formula.gt (T_int.mk_add (fa_at c) one) one ]

let () =
  check "earlier: nothing earlier, the piece unchanged"
    (phys_equal (Inst.with_earlier_pieces ~earlier:[] piece_b) piece_b);
  let cut = Inst.with_earlier_pieces ~earlier:[ piece_a ] piece_b in
  let added =
    List.filter (Formula.disjuncts_list_of cut) ~f:(fun d ->
        not
          (List.mem (Formula.disjuncts_list_of piece_b) d ~equal:Stdlib.( = )))
  in
  check "earlier: one hypothesis added" (List.length added = 1);
  (match added with
  | [ Formula.Bind (Formula.Exists, senv, body, _) ] ->
      check "earlier: the hypothesis binds exactly z1"
        (List.equal (fun (x, _) (y, _) -> Stdlib.( = ) x y) senv
           [ (Ident.Tvar "z1", st) ]);
      check "earlier: the shared disjunct is not repeated"
        (not
           (List.mem (Formula.disjuncts_list_of (Formula.nnf_of body)) gamma
              ~equal:Stdlib.( = )))
  | _ -> violation "earlier: the hypothesis is not an existential");
  valid "earlier: piece A is valid" piece_a;
  (* B alone is valid too here, by G; so compare with G dropped from both *)
  let b_alone =
    Formula.or_of [ Formula.leq c zero; Formula.gt (T_int.mk_add (fa_at c) one) one ]
  in
  not_valid "earlier: B's conclusion alone is not valid" b_alone;
  let a_alone = Formula.or_of [ Formula.leq z1 zero; Formula.geq (fa_at z1) one ] in
  let cut' = Inst.with_earlier_pieces ~earlier:[ a_alone ] b_alone in
  let m = Inst.matched_instance_form cut' in
  check "earlier: the matched form binds nothing" (not (binds_anything m));
  valid "earlier: with A as hypothesis, the matched form is valid" m;
  (* soundness of the cut: A valid, so the cut form and the piece agree *)
  let a_holds =
    Formula.mk_forall
      [ (Ident.Tvar "z1", st) ]
      (Formula.or_of [ Formula.leq z1 zero; Formula.geq (fa_at z1) one ])
  in
  valid "earlier: where A holds, the matched cut form implies B's piece"
    (Formula.mk_imply a_holds (Formula.mk_imply m b_alone))

(* ---- budgets (matched_instance_hyp_budget, per existential) ---- *)

let () =
  let f0 = Inst.matched_instance_form ~per_pass:0 history_piece in
  not_valid "budget: no instance allowed, the history form is not valid" f0;
  let f1 = Inst.matched_instance_form ~per_existential:1 history_piece in
  valid "budget: one instance per existential still proves the history piece" f1

(* ---- aligned hypotheses ---- *)

let p = v "p" (T_array.mk_array_sort st T_bool.SBool)
let pp2 = v "pp2" (T_array.mk_array_sort st T_bool.SBool)
let g = v "g" (T_array.mk_array_sort st st)
let holds_at arr x = Formula.eq (T_array.mk_select_app arr [ x ]) (T_bool.mk_true ())
let g_at x = T_array.mk_select_app g [ x ]
let z = iv "z"

(* A over its own [z]: p z => g z = 0 => fa z >= 1, the equation written
   [g z != 0] *)
let al_a =
  Formula.or_of
    [
      Formula.mk_neg (holds_at p z);
      Formula.neq (g_at z) zero;
      Formula.geq (fa_at z) one;
    ]

(* B over [c]: p c => 0 = g c => pp2 c => exists w. pp2 w /\ forall k. k != w
   \/ fa k >= 1, the equation written the other way round *)
let al_goal =
  let w = iv "aw" and k = iv "ak" in
  Formula.mk_exists
    [ (Ident.Tvar "aw", st) ]
    (Formula.and_of
       [
         holds_at pp2 w;
         Formula.mk_forall
           [ (Ident.Tvar "ak", st) ]
           (Formula.or_of [ Formula.neq k w; Formula.geq (fa_at k) one ]);
       ])

let al_b =
  Formula.or_of
    [
      Formula.mk_neg (holds_at p c);
      Formula.neq zero (g_at c);
      Formula.mk_neg (holds_at pp2 c);
      al_goal;
    ]

let () =
  (* A stands for a piece proved before; it is not valid on its own, so the
     soundness check below assumes it *)
  not_valid "aligned: piece B alone is not valid" al_b;
  (match Inst.aligned_hypotheses ~earlier:[ al_a ] al_b with
  | [ h ] ->
      check "aligned: the hypothesis binds nothing" (not (binds_anything h));
      check "aligned: both premises aligned (either orientation), none left"
        (not
           (Set.exists (Formula.term_sort_env_of h) ~f:(fun (x, _) ->
                Stdlib.( = ) x (Ident.Tvar "g") || Stdlib.( = ) x (Ident.Tvar "p"))));
      check "aligned: the hypothesis is about c"
        (Set.mem (Formula.tvs_of h) (Ident.Tvar "c"))
  | hs -> violation "aligned: %d hypotheses, expected one" (List.length hs));
  Inst.matched_instance_aligned_hyps := true;
  (match Inst.earlier_pieces_form ~earlier:[ al_a ] al_b with
  | [ f1; f8 ] ->
      let f1 = Lazy.force f1 and f8 = Lazy.force f8 in
      valid "aligned: the form with one instance per existential is valid" f1;
      valid "aligned: the form with the usual instances is valid" f8;
      let a_holds = Formula.mk_forall [ (Ident.Tvar "z", st) ] al_a in
      valid "aligned: where A holds, the form implies B's piece"
        (Formula.mk_imply a_holds (Formula.mk_imply f1 al_b))
  | fs -> violation "aligned: %d forms, expected two" (List.length fs));
  Inst.matched_instance_aligned_hyps := false;
  check "aligned: off, one earlier-pieces form"
    (List.length (Inst.earlier_pieces_form ~earlier:[ al_a ] al_b) = 1);
  let poly_sort () =
    Sort.SPoly
      (Set.Poly.of_list [ Ident.Svar "aligned_a"; Ident.Svar "aligned_b" ], st)
  in
  let bound name sort =
    Formula.mk_forall [ (Ident.Tvar name, sort) ] (Formula.mk_true ())
  in
  check "aligned: independently rebuilt polymorphic binder sorts match"
    (Option.is_some
       (Inst.match_formula ~vars:Set.Poly.empty Map.Poly.empty
          (bound "poly_x" (poly_sort ()))
          (bound "poly_y" (poly_sort ()))));
  let pattern_var = Ident.Tvar "poly_pattern" in
  let target_var = Ident.Tvar "poly_target" in
  let vars = Set.Poly.singleton pattern_var in
  let pattern = Term.mk_var pattern_var (poly_sort ()) in
  let target () = Term.mk_var target_var (poly_sort ()) in
  check "aligned: repeated polymorphic term binding stays total"
    (match Inst.match_pattern ~vars Map.Poly.empty pattern (target ()) with
    | None -> false
    | Some sub ->
        Option.is_some (Inst.match_pattern ~vars sub pattern (target ())))

(* ---- element-equation candidates (matched_instance_element_candidates) ---- *)

let e0 = iv "e0" and n0 = iv "n0" and f0 = sv "f0"

(* [exists w. len w = 1 /\ w[0] = e0]: the witness [seq.unit e0] is written
   nowhere, so no pattern matches it *)
let unit_piece =
  let w = sv "uw" in
  Formula.mk_exists
    [ (Ident.Tvar "uw", si) ]
    (Formula.and_of [ Formula.eq (len w) one; Formula.eq (nth w zero) e0 ])

(* [len f0 != n0 \/ exists w. len w = n0 + 1 /\ e0 = w[n0] /\ forall k. k < 0
   \/ k >= n0 \/ w[k] = f0[k]]: one step of a chain, the witness [f0 ++ seq.unit
   e0], the equation written the other way round *)
let append_piece =
  let w = sv "aw2" and k = iv "ak2" in
  Formula.or_of
    [
      Formula.neq (len f0) n0;
      Formula.mk_exists
        [ (Ident.Tvar "aw2", si) ]
        (Formula.and_of
           [
             Formula.eq (len w) (T_int.mk_add n0 one);
             Formula.eq e0 (nth w n0);
             Formula.mk_forall
               [ (Ident.Tvar "ak2", st) ]
               (Formula.or_of
                  [ Formula.lt k zero; Formula.geq k n0; Formula.eq (nth w k) (nth f0 k) ]);
           ]);
    ]

(* the element names a binder of the block: no candidate *)
let bound_elem_body =
  let w = sv "bw" and y = iv "by" in
  ( [ (Ident.Tvar "bw", si); (Ident.Tvar "by", st) ],
    Formula.and_of [ Formula.eq (len w) one; Formula.eq (nth w zero) y ] )

let () =
  (* the pieces themselves bind a sequence under a quantifier, which Z3 does
     not decide; each form below is an instance of its piece by construction
     (an instance implies its existential), so only the forms are asked *)
  Inst.matched_instance_element_candidates := false;
  not_valid "element: off, the unit form is not valid"
    (Inst.matched_instance_form unit_piece);
  not_valid "element: off, the append form is not valid"
    (Inst.matched_instance_form append_piece);
  Inst.matched_instance_element_candidates := true;
  let fu = Inst.matched_instance_form unit_piece in
  check "element: the unit form binds nothing" (not (binds_anything fu));
  valid "element: the unit form is valid" fu;
  let fa = Inst.matched_instance_form append_piece in
  check "element: the append form binds nothing" (not (binds_anything fa));
  valid "element: the append form is valid" fa;
  (* the candidates themselves: units first, then each free sequence of the
     sort extended by one; every variable free in the piece *)
  (match append_piece with
  | Formula.BinaryOp (_, _, (Formula.Bind (_, senv, body, _) as ex), _) ->
      let x = fst (List.hd_exn senv) in
      let cands =
        Inst.element_equation_candidates_for ~whole:append_piece ~ground:[]
          ~bound:(Set.Poly.of_list (List.map senv ~f:fst))
          x se body
      in
      check "element: the unit comes first"
        (match cands with
        | u :: _ -> Stdlib.( = ) u (T_seq.mk_unit se e0)
        | [] -> false);
      check "element: the chain step is offered"
        (List.mem cands (cat f0 (T_seq.mk_unit se e0)) ~equal:Stdlib.( = ));
      check "element: every candidate is closed in the piece"
        (List.for_all cands ~f:(fun t ->
             Set.is_subset (Term.tvs_of t) ~of_:(Formula.tvs_of append_piece)));
      ignore ex
  | _ -> violation "element: the append piece is not shaped as written");
  let bsenv, bbody = bound_elem_body in
  check "element: an element naming a binder gives no candidate"
    (List.is_empty
       (Inst.element_equation_candidates_for ~whole:(Formula.mk_exists bsenv bbody)
          ~ground:[] ~bound:(Set.Poly.of_list (List.map bsenv ~f:fst))
          (Ident.Tvar "bw") se bbody));
  Inst.matched_instance_element_candidates := false

(* ---- pointwise-definition candidates (same switch) ---- *)

(* [exists v. len v = len a + len b /\ forall k. k < 0 \/ k >= len a \/ v[k]
   = a[k] /\ forall k. k < len a \/ k >= len v \/ v[k] = b[k - len a]]: a
   lemma's concatenation stated pointwise; the only pattern of [v] is [len v],
   which matches [len a] and [len b], neither of them the witness *)
let pw_body, pw_senv =
  let w = sv "pv" and k1 = iv "pk1" and k2 = iv "pk2" in
  ( Formula.and_of
      [
        Formula.eq (len w) (T_int.mk_add (len a) (len b));
        Formula.mk_forall
          [ (Ident.Tvar "pk1", st) ]
          (Formula.or_of
             [ Formula.lt k1 zero; Formula.geq k1 (len a); Formula.eq (nth w k1) (nth a k1) ]);
        Formula.mk_forall
          [ (Ident.Tvar "pk2", st) ]
          (Formula.or_of
             [
               Formula.lt k2 (len a);
               Formula.geq k2 (len w);
               Formula.eq (nth w k2) (nth b (T_int.mk_sub k2 (len a)));
             ]);
      ],
    [ (Ident.Tvar "pv", si) ] )

let pw_piece = Formula.mk_exists pw_senv pw_body

let () =
  Inst.matched_instance_element_candidates := false;
  not_valid "pointwise: off, the form is not valid"
    (Inst.matched_instance_form pw_piece);
  Inst.matched_instance_element_candidates := true;
  let cands =
    Inst.pointwise_definition_candidates_for
      ~bound:(Set.Poly.of_list (List.map pw_senv ~f:fst))
      (Ident.Tvar "pv") se pw_body
  in
  check "pointwise: the concatenation comes first"
    (match cands with c :: _ -> Stdlib.( = ) c (cat a b) | [] -> false);
  check "pointwise: the prefix alone is offered too"
    (List.mem cands a ~equal:Stdlib.( = ));
  let f = Inst.matched_instance_form pw_piece in
  check "pointwise: the form binds nothing" (not (binds_anything f));
  valid "pointwise: on, the form is valid" f;
  Inst.matched_instance_element_candidates := false

(* ---- the switch ---- *)

let () =
  Inst.matched_instance_forms := false;
  let off = List.length (Inst.piece_forms history_piece) in
  Inst.matched_instance_forms := true;
  let on = Inst.piece_forms history_piece in
  check "switch: on adds the two matched forms" (List.length on = off + 2);
  (match on with
  | f :: _ -> (
      match Lazy.force f with
      | Some f ->
          check "switch: the first form is the matched one"
            (Stdlib.( = ) f (Inst.matched_instance_form history_piece))
      | None -> violation "switch: the first form is empty")
  | [] -> violation "switch: no form");
  check "switch: with an earlier piece, a third matched form"
    (List.length (Inst.piece_forms ~earlier:[ piece_a ] history_piece) = off + 3);
  Inst.matched_instance_forms := false

(* ---- the size bound (max_matched_form_size) ---- *)

let () =
  let unbounded = Inst.matched_instance_form ~max_size:None history_piece in
  let e = !Inst.last_matched_form_estimate in
  check "size: the history form's estimate is positive" (e > 0);
  (match Inst.matched_instance_form ~max_size:(Some e) history_piece with
  | f ->
      check "size: at the bound, the form is the unbounded one"
        (Stdlib.( = ) f unbounded)
  | exception Inst.Matched_form_too_large ->
      violation "size: a form at the bound was not built");
  (match Inst.matched_instance_form ~max_size:(Some (e - 1)) history_piece with
  | _ -> violation "size: a form past the bound was built"
  | exception Inst.Matched_form_too_large -> incr ok);
  (* the verdict's order of asks: a form past the bound is skipped, the next
     forms are still asked, and below the bound nothing changes *)
  let asked bound matched =
    Inst.matched_instance_forms := matched;
    Inst.max_matched_form_size := bound;
    let forms = ref [] in
    let r =
      Inst.prove_valid ~enabled:true
        ~already_valid:(fun _ -> false)
        ~ask:(fun f ->
          forms := f :: !forms;
          `Undecided)
        [ history_piece ]
    in
    Inst.matched_instance_forms := false;
    Inst.max_matched_form_size := None;
    check "size: nothing proved by an undecided ask"
      (match r with `Undecided -> true | _ -> false);
    List.rev !forms
  in
  let off = asked None false in
  let on = asked None true in
  (* the verdict builds its forms from its own pieces, whose estimate (the
     same for both matched forms here) is the one the bound is compared
     with *)
  let e = !Inst.last_matched_form_estimate in
  let below = asked (Some e) true in
  let past = asked (Some (e - 1)) true in
  check "size: on, the two matched forms are asked first"
    (List.length on = List.length off + 2
    && Stdlib.( = ) (List.hd_exn on) unbounded);
  check "size: below the bound, the same forms in the same order"
    (List.length below = List.length on
    && Stdlib.( = ) (List.hd_exn below) unbounded);
  check "size: past the bound, the matched forms are skipped and the rest asked"
    (List.length past = List.length off
    && not (List.mem past unbounded ~equal:Stdlib.( = )));
  (* the same through [prove_valid_deep]'s rounds *)
  Inst.max_matched_form_size := Some (e - 1);
  let deep_asked = ref [] in
  let r =
    Inst.prove_valid_deep ~matched:(false, None)
      ~ask:(fun f ->
        deep_asked := f :: !deep_asked;
        `Undecided)
      history_piece
  in
  Inst.max_matched_form_size := None;
  check "size: prove_valid_deep past the bound asks its other forms"
    ((match r with `Unproved _ -> true | _ -> false)
    && (not (List.is_empty !deep_asked))
    && not (List.mem !deep_asked unbounded ~equal:Stdlib.( = )))

let () =
  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
