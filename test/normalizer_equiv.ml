(* Differential check that [Normalizer.normalize] and [Evaluator.simplify] preserve meaning.
   Both run on every problem and nothing checks that they mean the same thing before and
   after, which is exactly the position the integer-rounding bugs were found in.  This asks Z3.

   Build and run with
     dune build test/normalizer_equiv.exe && ./_build/default/test/normalizer_equiv.exe
   Expected output: "checked N formulas: N equivalent, 0 differing, 0 undecided".
   With NORMALIZER_EQUIV_OUTER_FIRST set, the simplifier merges a nested
   quantifier block outer variables first ([Evaluator.merge_binders_outer_first]).
   The shapes [Evaluator.simplify_normal_forms] changes are checked with it on:
   equivalent to the input, different from the switch-off output, and a fixed
   point of a second pass.
   The Boolean conditionals [Evaluator.simplify_bool_ite_connectives] rewrites
   into connectives are checked with it on: equivalent to the input,
   different from the switch-off output, and free of conditionals.
   The two sequence rewrites beside the simplifier -- a read of a concatenation
   split by index, and a clause's definition of a sequence variable substituted
   away -- are checked here too, the second under the universal closure. *)
open Core
open Ast
open Ast.LogicOld

let x = Term.mk_var (Ident.Tvar "x") T_int.SInt
let y = Term.mk_var (Ident.Tvar "y") T_int.SInt
let z = Term.mk_var (Ident.Tvar "z") T_int.SInt
let r = Term.mk_var (Ident.Tvar "r") T_real.SReal
let i n = T_int.mk_int (Z.of_int n)
let big = T_int.mk_int Z.(pow (of_int 2) 70)

let shadowed_quantifiers () =
  let name = Ident.Tvar "shadowed" in
  let int_var = Term.mk_var name T_int.SInt in
  let bool_var = Term.mk_var name T_bool.SBool in
  Formula.
    [
      mk_forall [ (name, T_int.SInt) ]
        (mk_forall [ (name, T_bool.SBool) ]
           (eq bool_var (T_bool.mk_true ())));
      mk_exists [ (name, T_bool.SBool) ]
        (mk_exists [ (name, T_int.SInt) ] (eq int_var (i 0)));
    ]

(* Formulas chosen to exercise the rewrites the two functions actually do:
   monomial collection, coefficient normalisation, [Geq]/[Gt] conversion, datatype
   equality, Boolean structure, and the rounding-mode-carrying division. *)
let cases : Formula.t list =
  let open Formula in
  [
    geq (T_int.mk_add x (T_int.mk_mul (i 2) y)) (i 3);
    gt (T_int.mk_sub (T_int.mk_mul (i 3) x) y) (T_int.mk_add y (i 1));
    eq (T_int.mk_add x y) (T_int.mk_add y x);
    leq (T_int.mk_mul (i 0) x) (i 0);
    neq (T_int.mk_add (T_int.mk_mul (i 2) x) (T_int.mk_mul (i 4) y)) (i 6);
    and_of [ geq x (i 0); leq x (i 10) ];
    or_of [ lt x (i 0); geq x (i 0) ];
    mk_imply (geq x (i 1)) (geq (T_int.mk_add x y) (T_int.mk_add y (i 1)));
    mk_neg (and_of [ geq x (i 0); lt x (i 0) ]);
    geq
      (T_real.mk_radd r (T_real.mk_rmul (T_real.mk_real (Q.of_int 2)) r))
      (T_real.mk_real Q.zero);
    eq
      (T_int.mk_div Value.Truncated (T_int.mk_mul (i 4) x) (i 2))
      (T_int.mk_mul (i 2) x);
    eq
      (T_int.mk_rem Value.Euclidean x (i 2))
      (T_int.mk_rem Value.Euclidean x (i 2));
    forall [ (Ident.Tvar "z", T_int.SInt) ] (geq (T_int.mk_add z (i 1)) z);
    exists [ (Ident.Tvar "z", T_int.SInt) ] (eq z (T_int.mk_add x y));
    (* nested binders of one quantifier, which [simplify] merges into one
       block (inner variables first by default, outer first with
       [Evaluator.merge_binders_outer_first]) *)
    forall [ (Ident.Tvar "x", T_int.SInt) ]
      (forall [ (Ident.Tvar "y", T_int.SInt) ]
         (or_of [ lt x y; geq (T_int.mk_add x z) y ]));
    exists [ (Ident.Tvar "x", T_int.SInt) ]
      (exists [ (Ident.Tvar "y", T_int.SInt) ]
         (and_of [ lt x y; eq (T_int.mk_add x y) z ]));
    (* Shadowing is legal in the typed API.  These two blocks must stay nested:
       one name-keyed quantifier block cannot represent both declarations. *)
    List.nth_exn (shadowed_quantifiers ()) 0;
    List.nth_exn (shadowed_quantifiers ()) 1;
    mk_neg (List.nth_exn (shadowed_quantifiers ()) 0);
    mk_neg (List.nth_exn (shadowed_quantifiers ()) 1);
    (* constants beyond a native int, which the simplifier must fold in [Z] *)
    geq (T_int.mk_add x big) (T_int.mk_add big (i 1));
    eq
      (T_int.mk_mul (T_int.mk_int (Z.of_int 3)) (T_int.mk_add x big))
      (T_int.mk_add (T_int.mk_mul (i 3) x) (T_int.mk_mul (i 3) big));
    eq (T_int.mk_rem Value.Euclidean x big) (T_int.mk_rem Value.Euclidean x big);
  ]

let () =
  let off : Evaluator.simplifier_policy =
    {
      normal_forms = false;
      abstract_oor_reads_under_binders = false;
      skip_simplified = false;
      let_inline_by_expanded_size = false;
      binders_outer_first = false;
      evaluate_sequences = false;
      skip_settled_bv_eval = false;
      bool_ite_connectives = false;
    }
  in
  let on : Evaluator.simplifier_policy =
    {
      normal_forms = true;
      abstract_oor_reads_under_binders = true;
      skip_simplified = true;
      let_inline_by_expanded_size = true;
      binders_outer_first = true;
      evaluate_sequences = true;
      skip_settled_bv_eval = true;
      bool_ite_connectives = true;
    }
  in
  let observes expected =
    Bool.equal (Evaluator.normal_forms_on ()) expected
    && Bool.equal (Evaluator.abstract_oor_reads_under_binders_on ()) expected
    && Bool.equal (Evaluator.skip_simplified_on ()) expected
    && Bool.equal (Evaluator.inline_by_expanded_size_on ()) expected
    && Bool.equal (Evaluator.binders_outer_first_on ()) expected
    && Bool.equal (Evaluator.evaluate_sequences_on ()) expected
    && Bool.equal (Evaluator.skip_settled_bv_eval_on ()) expected
    && Bool.equal (Evaluator.bool_ite_connectives_on ()) expected
  in
  Evaluator.with_simplifier_policy on (fun () ->
      assert (observes true);
      Evaluator.with_simplifier_policy off (fun () -> assert (observes false));
      assert (observes true);
      assert (Domain.join (Domain.spawn (fun () -> observes true))));
  assert (observes false);
  let has_nested_shadow = function
    | Formula.Bind
        ( binder,
          [ (x, _) ],
          Formula.Bind (binder', [ (y, _) ], _, _),
          _ ) ->
        Stdlib.(binder = binder') && Ident.tvar_equal x y
    | _ -> false
  in
  let is_merged_pair = function
    | Formula.Bind (_, [ _; _ ], _, _) -> true
    | _ -> false
  in
  let distinct =
    Formula.mk_forall [ (Ident.Tvar "outer", T_int.SInt) ]
      (Formula.mk_forall [ (Ident.Tvar "inner", T_bool.SBool) ]
         (Formula.eq
            (Term.mk_var (Ident.Tvar "inner") T_bool.SBool)
            (T_bool.mk_true ())))
  in
  List.iter [ off; { off with binders_outer_first = true } ] ~f:(fun policy ->
      Evaluator.with_simplifier_policy policy (fun () ->
          List.iter (shadowed_quantifiers ()) ~f:(fun phi ->
              let simplified = Evaluator.simplify phi in
              assert (has_nested_shadow simplified);
              ignore
                (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:None
                   ~to_sus:true simplified);
              let negated = Evaluator.simplify_neg phi in
              assert (has_nested_shadow negated);
              ignore
                (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:None
                   ~to_sus:true negated));
          assert (is_merged_pair (Evaluator.simplify distinct))));
  (* NORMALIZER_EQUIV_OUTER_FIRST=1: every check with the simplifier merging
     a nested quantifier block outer variables first *)
  if Option.is_some (Sys.getenv "NORMALIZER_EQUIV_OUTER_FIRST") then
    Atomic.set Evaluator.merge_binders_outer_first true;
  let fenv = Map.Poly.empty in
  let checked = ref 0 and same = ref 0 and diff = ref 0 and undecided = ref 0 in
  List.iter cases ~f:(fun phi ->
      List.iter
        [
          ("simplify", fun phi -> Evaluator.simplify phi);
          ("normalize", fun phi -> Normalizer.normalize phi);
        ]
        ~f:(fun (what, f) ->
          incr checked;
          let phi' = f phi in
          (* the two must agree on every assignment: ask Z3 for a witness of their difference *)
          let query = Formula.mk_neg (Formula.mk_iff phi phi') in
          match Z3Smt.Z3interface.check_sat ~id:None fenv [ query ] with
          | `Unsat -> incr same
          | `Sat _ ->
              incr diff;
              printf "DIFFERS (%s): %s\n     became: %s\n" what
                (Formula.str_of phi) (Formula.str_of phi')
          | _ ->
              incr undecided;
              printf "UNDECIDED (%s): %s\n" what (Formula.str_of phi)));
  (* The two sequence rewrites beside the simplifier.  A read of a
     concatenation split by index must be the SAME function of its arguments in
     every model, out-of-range reads included, so it is checked like the
     simplifier: pointwise.  The solver gives an out-of-range read a value per
     sequence and index, which is what lets this check tell an exact split from
     the unguarded two-branch one -- and the negative control below holds the
     check to that, since a check that cannot see the difference would pass
     either. *)
  let int_seq = T_seq.SSeq T_int.SInt in
  let s = Term.mk_var (Ident.Tvar "s") int_seq in
  let t = Term.mk_var (Ident.Tvar "t") int_seq in
  let u = Term.mk_var (Ident.Tvar "u") int_seq in
  let cat = T_seq.mk_concat T_int.SInt in
  let unit_ = T_seq.mk_unit T_int.SInt in
  let nth = T_seq.mk_nth T_int.SInt in
  let pointwise what phi phi' =
    incr checked;
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv
        [ Formula.mk_neg (Formula.mk_iff phi phi') ]
    with
    | `Unsat -> incr same
    | `Sat _ ->
        incr diff;
        printf "DIFFERS (%s): %s\n     became: %s\n" what (Formula.str_of phi)
          (Formula.str_of phi')
    | _ ->
        incr undecided;
        printf "UNDECIDED (%s): %s\n" what (Formula.str_of phi)
  in
  List.iter
    Formula.
      [
        eq (nth (cat s t) y) x;
        eq (nth (cat s (unit_ z)) y) z;
        eq (nth (cat (unit_ z) s) y) (i 1);
        eq (nth (cat (cat s t) (unit_ z)) y) x;
        eq (nth (cat s t) (i (-1))) x;
      ]
    ~f:(fun phi ->
      let phi' = Evaluator.rewrite_seq_read_over_concat phi in
      if Stdlib.(phi' == phi) then (
        incr checked;
        incr diff;
        printf "NOT REWRITTEN (read over concat): %s\n" (Formula.str_of phi))
      else pointwise "read over concat" phi phi');
  (* negative control: the unguarded split disagrees with the read at [-1] *)
  (let phi = Formula.eq (nth (cat s t) (i (-1))) x in
   let wrong =
     Formula.eq
       (T_bool.mk_if_then_else
          (T_bool.of_formula @@ Formula.lt (i (-1)) (T_seq.mk_len T_int.SInt s))
          (nth s (i (-1)))
          (nth t (T_int.mk_sub (i (-1)) (T_seq.mk_len T_int.SInt s))))
       x
   in
   match
     Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv
       [ Formula.mk_neg (Formula.mk_iff phi wrong) ]
   with
   | `Sat _ -> ()
   | _ ->
       printf
         "NEGATIVE CONTROL FAILED: the unguarded split was not told apart, so \
          the read-over-concat checks above cannot fail\n";
       exit 1);
  (* A definition substituted away is equivalent under the universal closure,
     not pointwise -- [u != s ++ t \/ R(u)] is true at every [u] other than
     [s ++ t] -- so it is checked as two implications: the rewritten form implies
     the original pointwise, and the original closed over the eliminated
     variable implies the rewritten form. *)
  List.iter
    Formula.
      [
        or_of [ neq u (cat s (unit_ z)); eq (nth u y) z ];
        or_of
          [
            lt x (i 0);
            and_of
              [ geq y (i 0); or_of [ neq u (unit_ z); eq (nth u (i 0)) z ] ];
          ];
      ]
    ~f:(fun phi ->
      let phi' = Evaluator.subst_seq_definitions phi in
      if Stdlib.(phi' == phi) then (
        incr checked;
        incr diff;
        printf "NOT REWRITTEN (sequence definition): %s\n" (Formula.str_of phi))
      else (
        pointwise "definition, rewritten implies original"
          (Formula.mk_imply phi' phi)
          (Formula.mk_true ());
        pointwise "definition, closed original implies rewritten"
          (Formula.mk_imply
             (Formula.forall [ (Ident.Tvar "u", int_seq) ] phi)
             phi')
          (Formula.mk_true ())));
  (* a definition whose variable also occurs outside its disjunction must be
     left alone: pushing the universal down would not be sound there *)
  (let phi =
     Formula.and_of
       [
         Formula.or_of [ Formula.neq u (unit_ z); Formula.eq (nth u (i 0)) z ];
         Formula.eq (T_seq.mk_len T_int.SInt u) (i 2);
       ]
   in
   incr checked;
   if Stdlib.(Evaluator.subst_seq_definitions phi == phi) then incr same
   else (
     incr diff;
     printf "REWRITTEN ALTHOUGH SHARED (sequence definition): %s\n"
       (Formula.str_of phi)));
  (* The simplifier's own sequence rewrites: literal reads, literal slices,
     store normalisation and literal equality.  Each must be the same formula
     in every model, so each is checked pointwise like the arithmetic cases.
     The cases the simplifier must NOT fold are here too -- a read past the end
     or before the start of a literal, a read of a sequence whose length is
     symbolic, a read at a bound index -- and for those pointwise equivalence
     is the whole requirement: a wrongly folded out-of-range read differs from
     the original in some model, which the negative control below confirms the
     solver can see.  Which of these fold at all is test/seq_rewrites.exe's
     question. *)
  let a = Term.mk_var (Ident.Tvar "a") T_int.SInt in
  let b = Term.mk_var (Ident.Tvar "b") T_int.SInt in
  let c = Term.mk_var (Ident.Tvar "c") T_int.SInt in
  let k = Term.mk_var (Ident.Tvar "k") T_int.SInt in
  let store = T_seq.mk_store T_int.SInt in
  let extract = T_seq.mk_extract T_int.SInt in
  let lit3 = cat (unit_ a) (cat (unit_ b) (unit_ c)) in
  let lit3l = cat (cat (unit_ a) (unit_ b)) (unit_ c) in
  let seq_cases =
    Formula.
      [
        (* in-range literal reads: folded *)
        eq (nth lit3 (i 1)) x;
        eq (nth lit3 (i 2)) x;
        eq (nth lit3l (i 2)) x;
        eq (nth (cat (unit_ a) s) (i 0)) x;
        eq (nth (store lit3 (i 1) y) (i 1)) x;
        eq (nth (store (cat (unit_ a) s) y z) (i 0)) x;
        forall
          [ (Ident.Tvar "a", T_int.SInt) ]
          (eq (nth (cat (unit_ a) (unit_ b)) (i 0)) a);
        (* reads that must be left alone *)
        eq (nth lit3 (i 3)) x;
        eq (nth lit3 (i (-1))) x;
        eq (nth (cat s (unit_ a)) (i 0)) x;
        eq (nth (unit_ a) (i 1)) x;
        forall
          [ (Ident.Tvar "k", T_int.SInt) ]
          (mk_imply (and_of [ leq (i 0) k; lt k (i 3) ]) (geq (nth lit3 k) x));
        (* literal slices *)
        eq (extract lit3 (i 1) (i 5)) t;
        eq (extract lit3 (i 0) (i 2)) t;
        eq (extract lit3 (i 3) (i 1)) t;
        eq (extract lit3 (i (-1)) (i 2)) t;
        (* slices at the edges SMT-LIB specifies: an overlong length is cut at
           the end, a zero or negative length is empty whatever the sequence,
           and a symbolic offset or length is left to the solver *)
        eq (extract lit3 (i 2) (i 5)) t;
        eq (extract lit3 (i 1) (i 0)) t;
        eq (extract s k (i (-3))) t;
        eq (extract s (i (-1)) k) t;
        eq (extract lit3 k (i 1)) t;
        eq (extract lit3 (i 0) k) t;
        eq (T_seq.mk_len T_int.SInt (extract s k y)) x;
        (* concatenation with the empty sequence, and the length of a literal
           and of a store *)
        eq (cat (T_seq.mk_empty T_int.SInt) s) s;
        eq (cat s (T_seq.mk_empty T_int.SInt)) t;
        eq (T_seq.mk_len T_int.SInt (cat (unit_ a) (T_seq.mk_empty T_int.SInt))) x;
        eq (T_seq.mk_len T_int.SInt (store s k x)) y;
        eq (T_seq.mk_len T_int.SInt (store lit3 (i 7) x)) y;
        (* reads through a store that must stay open: outside the stored
           sequence, and at a symbolic store index into a literal *)
        eq (nth (store s (i 0) y) (i (-1))) (nth s (i (-1)));
        eq (nth (store lit3 (i 0) y) (i 3)) x;
        eq (nth (store lit3 k y) (i 1)) x;
        eq (nth (store lit3 k y) (i 3)) x;
        eq (nth (T_seq.mk_empty T_int.SInt) (i 0)) x;
        (* store normalisation *)
        eq (store lit3 (i 1) x) t;
        eq (store lit3 (i 5) x) t;
        eq (store lit3 (i (-1)) x) t;
        eq (store (cat (unit_ a) s) (i 2) x) t;
        eq (store (store s (i 1) x) (i 1) y) t;
        eq (store (store s k x) k y) t;
        eq (store s k (nth s k)) t;
        eq (store s k (nth t k)) u;
        eq (store (store s (i 2) x) (i 1) y) t;
        (* literal equality *)
        eq (unit_ a) (unit_ b);
        neq (unit_ a) (unit_ b);
        eq lit3 (cat (unit_ a) (unit_ b));
        neq lit3 (cat (unit_ a) (unit_ b));
        eq (cat (unit_ a) (unit_ b)) (cat (unit_ c) (unit_ x));
        eq lit3 lit3l;
        eq (store lit3 k x) (unit_ a);
        eq s (unit_ a);
      ]
  in
  List.iter seq_cases ~f:(fun phi ->
      pointwise "simplify (sequence)" phi (Evaluator.simplify phi);
      pointwise "normalize (sequence)" phi (Normalizer.normalize phi));
  (* the same cases with ground sequence evaluation on, the switch a solver
     config can set: the speculative [eval_term] the simplifier then applies to
     every node must fold only what the theory fixes, and in particular must
     raise rather than give a read outside a literal a value *)
  Atomic.set Evaluator.evaluate_sequences true;
  let g = cat (unit_ (i 1)) (cat (unit_ (i 2)) (unit_ (i 3))) in
  let ground_cases =
    Formula.
      [
        eq (nth g (i 1)) x;
        eq (nth g (i 3)) x;
        eq (nth g (i (-1))) x;
        eq (nth (store g (i 3) (i 9)) (i 3)) x;
        eq (T_seq.mk_len T_int.SInt (store g (i 3) (i 9))) x;
        eq (extract g (i 1) (i 9)) t;
        eq (extract g (i 3) (i 1)) t;
        eq (extract g (i (-1)) (i 2)) t;
        eq (extract g (i 0) (i (-2))) t;
        eq (T_seq.mk_len T_int.SInt (extract g (i 2) (i 9))) x;
        eq (cat g (T_seq.mk_empty T_int.SInt)) g;
        eq (unit_ (nth g (i 4))) (unit_ (nth g (i 4)));
        eq (T_seq.mk_len T_int.SInt (unit_ (nth g (i 4)))) x;
      ]
  in
  List.iter (seq_cases @ ground_cases) ~f:(fun phi ->
      pointwise "simplify, evaluating sequences" phi (Evaluator.simplify phi));
  Atomic.set Evaluator.evaluate_sequences false;
  (* negative control: folding the out-of-range read [nth (a :: b :: c) 3] to
     the last element is told apart from the read itself *)
  (let phi = Formula.eq (nth lit3 (i 3)) x in
   let wrong = Formula.eq c x in
   match
     Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv
       [ Formula.mk_neg (Formula.mk_iff phi wrong) ]
   with
   | `Sat _ -> ()
   | _ ->
       printf
         "NEGATIVE CONTROL FAILED: an out-of-range literal read folded to an \
          element was not told apart, so the sequence checks cannot fail\n";
       exit 1);
  (* The normal-form outputs of [Evaluator.simplify_normal_forms]: every shape
     whose output the switch changes, simplified with the switch on, must be
     equivalent to the input in every model (pointwise, like the cases above),
     must come out differently than with the switch off (so the case exercises
     its rule and the check cannot pass on an inert switch), and must be a
     fixed point of a second simplification with the switch on. *)
  let opt_dt =
    let dt = Datatype.make "Opt" [ Datatype.mk_dt "Opt" [] ] Datatype.FDt in
    let dt = Datatype.add_cons dt (Datatype.mk_cons "none" ~sels:[]) in
    Datatype.add_cons dt
      (Datatype.mk_cons "some" ~sels:[ Datatype.mk_sel "some_0" T_int.SInt ])
  in
  update_dtenv @@ DTEnv.update_dt (get_dtenv ()) opt_dt;
  let o = Term.mk_var (Ident.Tvar "o") (T_dt.SDT opt_dt) in
  let none = T_dt.mk_cons opt_dt "none" [] in
  let some t = T_dt.mk_cons opt_dt "some" [ t ] in
  let bv = Term.mk_var (Ident.Tvar "bv") T_bool.SBool in
  let ite c a b = T_bool.mk_if_then_else (T_bool.of_formula c) a b in
  let q = Ident.Tvar "q" in
  let qv = Term.mk_var q T_int.SInt in
  let literal guard_hi body_default =
    (* lam q. if 0 <= q < guard_hi then q else body_default *)
    T_array.mk_lambda (q, T_int.SInt) T_int.SInt
      (ite
         (Formula.and_of [ Formula.leq (i 0) qv; Formula.lt qv (i guard_hi) ])
         qv body_default)
  in
  let two = T_real.mk_real (Q.of_int 2) in
  let nf_cases =
    Formula.
      [
        (* an iff / xor of operands that simplify to Boolean constants *)
        mk_iff (eq x x) (neq (i 0) (i 1));
        or_of [ mk_xor (eq x x) (neq (i 0) (i 1)); leq x y ];
        mk_neg (mk_iff (eq x x) (eq (i 0) (i 1)));
        (* the negation of a product, and of a lifted conditional *)
        eq (T_int.mk_mul (T_int.mk_neg x) (i 2)) y;
        eq (T_int.mk_sub (i 0) (T_int.mk_mul (i 2) x)) y;
        eq (T_int.mk_mul (i (-1)) (T_int.mk_mul (i 3) x)) y;
        eq
          (extract s (T_int.mk_mul (T_int.mk_neg x) (ite (leq x (i 0)) (i 2) y)) z)
          t;
        eq (T_real.mk_rmul (T_real.mk_rneg r) two) r;
        (* a finitely expanded array literal: a conditional default, and an
           element equal to the default *)
        leq x (T_array.mk_select T_int.SInt T_int.SInt
                 (literal 3 (ite (lt (i (-1)) x) x (i 1))) y);
        eq (T_array.mk_select T_int.SInt T_int.SInt (literal 1 (i 0)) y) x;
        (* a tester of a nullary constructor over a conditional *)
        mk_atom (T_dt.mk_is_cons opt_dt "none" (ite (leq x y) (some x) o));
        mk_atom (T_dt.mk_is_not_cons opt_dt "none" (ite (leq x y) (some x) o));
        (* the bounds of an absolute value *)
        lt (T_int.mk_abs x) (i 2);
        gt y (T_int.mk_abs x);
        (* a conditional whose branches are false and true, under a quantifier *)
        eq
          (ite
             (forall [ (q, T_int.SInt) ] (or_of [ lt qv x; geq qv y ]))
             (some x) none)
          none;
        (* a Boolean conditional compared with true, alone: oriented as
           the grouping of a conjunction or disjunction would orient it *)
        eq
          (ite (eq bv (T_bool.mk_true ())) (T_bool.mk_false ())
             (T_bool.of_formula (eq (i 0) x)))
          (T_bool.mk_true ());
      ]
  in
  let nf_changed = ref 0 in
  List.iteri nf_cases ~f:(fun k phi ->
      Atomic.set Evaluator.simplify_normal_forms false;
      let off = Evaluator.simplify phi in
      Atomic.set Evaluator.simplify_normal_forms true;
      let on = Evaluator.simplify phi in
      let twice = Evaluator.simplify on in
      Atomic.set Evaluator.simplify_normal_forms false;
      pointwise "simplify (normal forms)" phi on;
      if not (Stdlib.( = ) off on) then incr nf_changed
      else printf "NORMAL-FORM CASE %d UNCHANGED BY THE SWITCH: %s\n" k
          (Formula.str_of phi);
      incr checked;
      if Stdlib.( = ) on twice then incr same
      else (
        incr diff;
        printf "NOT A FIXED POINT (normal forms): %s\n  once:  %s\n  twice: %s\n"
          (Formula.str_of phi) (Formula.str_of on) (Formula.str_of twice)));
  printf "normal-form cases changed by the switch: %d of %d\n" !nf_changed
    (List.length nf_cases);
  (* The Boolean conditionals of [Evaluator.simplify_bool_ite_connectives]:
     each case, simplified with the switch on, is equivalent to the input in
     every model, comes out differently than with the switch off (so the rule
     fires and the check cannot pass on an inert switch), and keeps no
     conditional.  The first is a frontend's unsigned comparison [x <u y] over
     integers; the second the same with [x] fixed to 1, where the sign test
     folds and one comparison and one sign test remain; the rest are the four
     constant-branch shapes. *)
  let tf phi = T_bool.of_formula phi in
  let tt = T_bool.mk_true () and ff = T_bool.mk_false () in
  let bite c a b = T_bool.mk_if_then_else (tf c) a b in
  let unsigned_lt u v =
    Formula.(
      bite (geq u (i 0))
        (bite (geq v (i 0)) (tf (lt u v)) tt)
        (bite (lt v (i 0)) (tf (lt u v)) ff))
  in
  let truth t = Formula.eq t (T_bool.mk_true ()) in
  let bite_cases =
    Formula.
      [
        truth (unsigned_lt x y);
        or_of [ truth (unsigned_lt (i 1) y); leq z (i 0) ];
        mk_neg (truth (unsigned_lt y x));
        truth (bite (leq x y) (tf (lt z (i 0))) ff);
        truth (bite (leq x y) (tf (lt z (i 0))) tt);
        truth (bite (leq x y) tt (tf (lt z (i 0))));
        truth (bite (leq x y) ff (tf (lt z (i 0))));
      ]
  in
  let bite_changed = ref 0 in
  List.iteri bite_cases ~f:(fun k phi ->
      Atomic.set Evaluator.simplify_bool_ite_connectives false;
      let off = Evaluator.simplify phi in
      Atomic.set Evaluator.simplify_bool_ite_connectives true;
      let on = Evaluator.simplify phi in
      Atomic.set Evaluator.simplify_bool_ite_connectives false;
      pointwise "simplify (Boolean conditionals)" phi on;
      let has_ite =
        Set.exists (Formula.funsyms_of on) ~f:(function
          | T_bool.IfThenElse -> true
          | _ -> false)
      in
      if (not (Stdlib.( = ) off on)) && not has_ite then incr bite_changed
      else
        printf "BOOLEAN-CONDITIONAL CASE %d NOT REWRITTEN: %s\n  became: %s\n" k
          (Formula.str_of phi) (Formula.str_of on));
  printf "Boolean-conditional cases rewritten by the switch: %d of %d\n"
    !bite_changed (List.length bite_cases);
  (* The one-point rule beside the simplifier: a bound variable that an
     equation of its block defines, isolated through [+], [-], unary [-] (integer
     and real) and, with [isolate_through_ite] on, a conditional whose branches
     both contain it, is substituted away.  Equivalent to the input in every
     model; the cases where the variable occurs in both sides of the equation,
     in neither, or in the condition of the conditional must be left as they
     are by the rule (and stay equivalent either way). *)
  let xi = Ident.Tvar "x" and ri = Ident.Tvar "r" in
  let r2 = Term.mk_var (Ident.Tvar "r2") T_real.SReal in
  let one_r = T_real.mk_real Q.one in
  let onepoint_cases =
    Formula.
      [
        exists [ (xi, T_int.SInt) ]
          (and_of [ eq (T_int.mk_add (T_int.mk_sub y x) (i 3)) z; gt x y ]);
        exists [ (xi, T_int.SInt) ]
          (and_of [ eq (T_int.mk_neg (T_int.mk_add x y)) z; geq x (i 0) ]);
        forall [ (xi, T_int.SInt) ]
          (or_of
             [
               neq
                 (T_int.mk_add z
                    (T_int.mk_add (T_int.mk_sub x y) (T_int.mk_neg (i 1))))
                 y;
               lt x (i 5);
             ]);
        exists [ (xi, T_int.SInt) ]
          (and_of [ eq y (T_int.mk_sub (i 7) (T_int.mk_add z x)); lt x z ]);
        exists [ (xi, T_int.SInt) ]
          (and_of [ eq (T_int.mk_add x x) y; gt x (i 0) ]);
        exists [ (xi, T_int.SInt) ]
          (and_of [ eq (T_int.mk_add y (i 1)) z; gt x y ]);
        exists [ (ri, T_real.SReal) ]
          (and_of
             [
               eq (T_real.mk_radd (T_real.mk_rsub r2 r) one_r) r2;
               gt r one_r;
             ]);
        exists [ (ri, T_real.SReal) ]
          (and_of [ eq (T_real.mk_rneg r) r2; lt r2 one_r ]);
        exists [ (xi, T_int.SInt) ]
          (and_of
             [
               eq
                 (T_bool.mk_if_then_else (T_bool.of_formula (leq y (i 0)))
                    (T_int.mk_add x (i 1)) (T_int.mk_sub x z))
                 y;
               gt x z;
             ]);
        exists [ (xi, T_int.SInt) ]
          (and_of
             [
               eq
                 (T_bool.mk_if_then_else (T_bool.of_formula (leq x (i 0)))
                    (T_int.mk_add x (i 1)) (i 2))
                 y;
               gt x z;
             ]);
      ]
  in
  let removed = ref 0 in
  let saved_ite = !Evaluator.isolate_through_ite in
  List.iter [ false; true ] ~f:(fun through_ite ->
      Evaluator.isolate_through_ite := through_ite;
      List.iter onepoint_cases ~f:(fun phi ->
          let phi' = Evaluator.elim_onepoint_and_split_binders phi in
          let bound = Set.Poly.of_list [ xi; ri ] in
          if Set.are_disjoint (Formula.tvs_of phi') bound
             && not (Formula.is_bind phi') then incr removed;
          pointwise "one-point" phi phi'));
  Evaluator.isolate_through_ite := saved_ite;
  printf "one-point cases whose binder was removed: %d of %d\n" !removed
    (2 * List.length onepoint_cases);
  printf "checked %d formulas: %d equivalent, %d differing, %d undecided\n"
    !checked !same !diff !undecided;
  (* A check that prints its violations and exits 0 is a check that passes while
     failing: whoever runs it in a script sees success.  A DIFFERING formula is a
     violation; an UNDECIDED one is not -- it is the solver declining, and
     turning that into a failure would be the opposite mistake. *)
  if
    !diff > 0
    || !nf_changed < List.length nf_cases
    || !bite_changed < List.length bite_cases
  then exit 1
