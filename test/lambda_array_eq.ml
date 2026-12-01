(* Does the solver interface answer an equality between array terms that
   contain a [lambda] correctly ([Z3interface.lambda_array_eq_rewrite])?

   Z3 5.1.0 answers [sat] to [store (lambda x. x) 7 0 = store (const 3) 7 0],
   which is false at index 0.  The interface hands such an equality to Z3 as
   [forall x. t1[x] = t2[x]] with the reads computed.

   Cases, each asked through [Z3interface.check_sat]:
     - with the rewrite on (the default), every equality and disequality gets
       its true answer: false equalities of stores over a [lambda] base
       ([unsat]), true ones and one that holds for some value of a free index
       ([sat]), the disequality of a term with itself ([unsat]), and the shape
       a labeling run met on [chc-lia-lin-arr-0000_goal_variant_sat] (a read-back
       [store (lambda x. ite (x = 0) 0 x) 7 0] against [store (const 3) 7 0]);
     - an equality of a DATATYPE or TUPLE sort whose terms hold such an array
       ([Ast.ArrayLiteralEq.component_lambda_eq]): a variable (standing for an open
       term such as [hd nil]) equal to two records whose arrays differ, two
       constructors of a two-constructor datatype, an [ite] side, a tuple,
       and true equalities beside them;
     - with the rewrite off, the first false equality of each kind is asked
       of the library as it is; its answer is printed (recorded, not
       asserted), so a Z3 update that no longer has the defect shows here.
   Prints one line per check and exits 1 on any wrong answer. *)

open Core
open Ast
open Ast.LogicOld

(* As in the tool, Z3's [unsat] on a question over sequences of sequences is
   read only when cvc5 confirms it (Z3's sequence theory has answered [unsat]
   to satisfiable such questions); referencing [Cvc5Validity] links it, and
   its initialisation installs that confirmer.  Without it every such [unsat]
   is undecided here though the tool decides it. *)
let () = ignore (Cvc5.Cvc5Validity.nested_seq_ms : int)
module Zi = Z3Smt.Z3interface

let failures = ref 0
let si = T_int.SInt
let lit n = T_int.mk_int (Z.of_int n)
let iv name = Term.mk_var (Ident.Tvar name) si

let lam f =
  let x = Ident.mk_fresh_tvar () in
  T_array.mk_lambda (x, si) si (f (Term.mk_var x si))

let const v = T_array.mk_const_array si si v
let store a i v = T_array.mk_store si si a i v

let answer phi =
  match Zi.check_sat ~id:None ~timeout:(Some 5000) Map.Poly.empty [ phi ] with
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | _ -> "undecided"

let expect name phi want =
  let got = answer phi in
  let ok = String.equal got want in
  printf "%-64s %s  %s (want %s)\n" name (if ok then "ok" else "FAIL") got want;
  Out_channel.flush stdout;
  if not ok then incr failures

let arr_sort = T_array.SArray (si, si)

let mk_dt name conses =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  List.fold conses ~init:dt ~f:(fun dt (cons, sels) ->
      Datatype.add_cons dt
        (Datatype.mk_cons cons
           ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt))))

(* a record with one array field, and a two-constructor sum of an array and an
   integer *)
let w_dt = mk_dt "W" [ ("mk", [ ("arr", arr_sort) ]) ]
let r_dt = mk_dt "R" [ ("ra", [ ("ra0", arr_sort) ]); ("rb", [ ("rb0", si) ]) ]
let mk a = T_dt.mk_cons w_dt "mk" [ a ]
let ra a = T_dt.mk_cons r_dt "ra" [ a ]
let rb n = T_dt.mk_cons r_dt "rb" [ n ]
let wv = Term.mk_var (Ident.Tvar "w") (T_dt.SDT w_dt)
let rv = Term.mk_var (Ident.Tvar "r") (T_dt.SDT r_dt)
let tup_sorts = [ arr_sort; si ]
let tv = Term.mk_var (Ident.Tvar "t") (T_tuple.STuple tup_sorts)
let tup a n = T_tuple.mk_tuple_cons tup_sorts [ a; n ]

(* for a true equality between a variable and a term holding a [lambda]: the
   extensional form is quantified over a free array, which Z3 5.1.0 does not
   decide (as for an array variable equated with such an array), so the
   question may come back undecided; what must not happen is [unsat] *)
let expect_not_unsat name phi =
  let got = answer phi in
  let ok = not (String.equal got "unsat") in
  printf "%-64s %s  %s (want sat or undecided)\n" name (if ok then "ok" else "FAIL") got;
  Out_channel.flush stdout;
  if not ok then incr failures

let lambda_scope_checks () =
  let passed = ref 0 in
  let check name holds =
    printf "%-64s %s\n" name (if holds then "ok" else "FAIL");
    Out_channel.flush stdout;
    if holds then incr passed else incr failures
  in
  let valid phi =
    match Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
            (FunEnv.mk_empty ()) [Formula.mk_neg phi] with
    | `Unsat -> true
    | _ -> false
  in
  let invalid phi =
    match Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
            (FunEnv.mk_empty ()) [Formula.mk_neg phi] with
    | `Sat _ -> true
    | _ -> false
  in
  let x = Ident.Tvar "lambda_scope_x" and y = Ident.Tvar "lambda_scope_y" in
  let vx = Term.mk_var x si and vy = Term.mk_var y si in
  let identity = T_array.mk_lambda (x, si) si vx in
  let constant = T_array.mk_lambda (y, si) si vx in
  check "lambda scope: free variable is not an alpha-bound occurrence"
    (not (Evaluator.alpha_equiv identity constant));
  check "lambda scope: independent integer counterexample"
    (valid (Formula.mk_forall [x, si]
       (Formula.neq (T_int.mk_add vx (lit 1)) vx)));
  let simplified = Evaluator.simplify (Formula.eq identity constant) in
  check "lambda scope: false equality stays false"
    (valid (Formula.mk_neg simplified));
  check "lambda scope: ordinary alpha-equivalent bodies agree"
    (Evaluator.alpha_equiv identity (T_array.mk_lambda (y, si) si vy));
  let a = Ident.Svar "lambda_poly_a" in
  let poly = Sort.SPoly (Set.Poly.singleton a, Sort.SVar a) in
  let poly' = Sort.SPoly (Set.add Set.Poly.empty a, Sort.SVar a) in
  let px = Ident.Tvar "lambda_poly_x" in
  let pv sort = Term.mk_var px sort in
  check "term equality: polymorphic sorts do not expose comparator closures"
    (Evaluator.equal_terms (pv poly) (pv poly'));
  check "lambda alpha equality: polymorphic sorts are compared structurally"
    (Evaluator.alpha_equiv
       (T_array.mk_lambda (px, poly) poly (pv poly))
       (T_array.mk_lambda (px, poly') poly' (pv poly')));
  check "term equality: different polymorphic variables stay distinct"
    (not
       (Evaluator.equal_terms (pv poly)
          (Term.mk_var (Ident.Tvar "lambda_poly_y") poly)));
  let fx = Term.mk_fvar_app x [si] si [lit 0]
  and fy = Term.mk_fvar_app y [si] si [lit 0] in
  check "lambda scope: scalar binders do not rename independent heads"
    (not (Evaluator.alpha_equiv
       (T_array.mk_lambda (x, si) si fx)
       (T_array.mk_lambda (y, si) si fy)));

  let scope = "#lambda_extensional_collision_" in
  let h = Ident.Tvar "lambda_scope_function" in
  let app a b = Term.mk_fvar_app h [si; si] si [a; b] in
  let sides value =
    (T_array.mk_lambda (x, si) si (app vx value),
     T_array.mk_lambda (y, si) si (app vy (lit 1)))
  in
  (* Probe only alpha comparison, which the extensional branch checks first.
     A repaired alpha helper may itself draw a comparison-only variable. *)
  let next_index =
    Ident.with_replayed_fresh_names ~scope (fun () ->
      let left, right = sides (iv "lambda_scope_ordinary_value") in
      ignore (Evaluator.alpha_equiv left right);
      snd (Option.value_exn (Ident.replay_position ())))
  in
  let occupied = Ident.Tvar (scope ^ Int.to_string next_index) in
  let value = Term.mk_var occupied si in
  let rewrite value =
    let left, right = sides value in
    Ident.with_replayed_fresh_names ~scope (fun () ->
      Evaluator.simplify_atom_app (Predicate.Psym T_bool.Eq) [left; right] Dummy)
  in
  let captured = rewrite value in
  check "lambda scope: extensional witness retains the free value"
    (Set.mem (Formula.fvs_of captured) occupied);
  check "lambda scope: equality holds when its free value is one"
    (valid (Formula.subst (Map.Poly.singleton occupied (lit 1)) captured));
  check "lambda scope: generated index avoids occupied next draw"
    (match captured with
    | Formula.Bind (Formula.Forall, [j, _], _, _) ->
        not (Ident.tvar_equal j occupied)
    | _ -> false);
  let old_mutant = Formula.mk_forall [occupied, si]
      (Formula.eq (app value value) (app value (lit 1))) in
  check "lambda scope: old captured extensional mutant is not valid"
    (invalid old_mutant);
  let clean = rewrite (iv "lambda_scope_ordinary_value") in
  check "lambda scope: ordinary first index draw is retained"
    (match clean with
    | Formula.Bind (Formula.Forall, [j, _], _, _) ->
        Ident.tvar_equal j occupied
    | _ -> false);
  let bx = Ident.Tvar "lambda_beta_x" and by = Ident.Tvar "lambda_beta_y" in
  let tx = Term.mk_var bx si and ty = Term.mk_var by si in
  let head name = Term.mk_fvar_app name [si] si [lit 0] in
  let hx = head bx and hy = head by in
  let unsafe = T_array.mk_lambda (bx, si) si hx in
  check "lambda beta: independent scalar-spelled function head refused"
    (Option.is_none (T_array.eval_select unsafe ty));
  check "lambda beta: literal index is a clean refusal"
    (try Option.is_none (T_array.eval_select unsafe (lit 0))
     with exn when not (Common.Timer.is_async exn) -> false);
  let old_beta = Term.subst (Map.Poly.singleton bx ty) hx in
  check "lambda beta: old substitution renames the independent head"
    (Poly.equal old_beta hy);
  let pins = Formula.and_of [Formula.eq hx (lit 1); Formula.eq hy (lit 0)] in
  check "lambda beta: pinned heads distinguish old and actual values"
    (valid (Formula.mk_imply pins (Formula.neq old_beta hx)));
  let nested = T_array.mk_lambda (by, si) si (T_int.mk_add hy tx) in
  let nested_array_sort = T_array.SArray (si, si) in
  let indirect = T_array.mk_lambda (bx, si) nested_array_sort nested in
  check "lambda beta: indirect scalar-refresh head capture refused"
    (Option.is_none (T_array.eval_select indirect ty));
  let old_nested = Term.subst (Map.Poly.singleton bx ty) nested in
  let (fresh, _), _, old_nested_body, _ = T_array.let_lambda old_nested in
  let nested_pins = Formula.and_of
      [Formula.eq hy (lit 1); Formula.eq (head fresh) (lit 0);
       Formula.eq ty (lit 0)] in
  check "lambda beta: nested old mutant changes the pinned value"
    (valid (Formula.mk_imply nested_pins
       (Formula.neq old_nested_body (T_int.mk_add hy ty))));
  let independent_bool = T_bool.of_formula
      (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar bx) [] [])) in
  check "lambda beta: independent Bool predicate keeps its identity"
    (match T_array.eval_select
       (T_array.mk_lambda (bx, si) T_bool.SBool independent_bool) (lit 0) with
     | Some result -> Poly.equal result independent_bool
     | None -> false);
  let bool_array = T_array.mk_lambda (bx, T_bool.SBool) T_bool.SBool independent_bool in
  check "lambda beta: Boolean index alias still reduces"
    (match T_array.eval_select bool_array (T_bool.mk_true ()) with
     | Some result -> T_bool.is_true (Evaluator.simplify_term result)
     | None -> false);
  check "lambda beta: ordinary scalar body still reduces"
    (match T_array.eval_select
             (T_array.mk_lambda (bx, si) si (T_int.mk_add tx (lit 1))) (lit 2) with
     | Some result -> valid (Formula.eq result (lit 3))
     | None -> false);
  let safe_nested = T_array.mk_lambda (by, si) si (T_int.mk_add tx ty) in
  check "lambda beta: disjoint nested scalar binder still reduces"
    (match T_array.eval_select
             (T_array.mk_lambda (bx, si) nested_array_sort safe_nested) (lit 2) with
     | Some result ->
         let _, _, body, _ = T_array.let_lambda result in
         valid (Formula.eq body (T_int.mk_add (lit 2) ty))
     | None -> false);
  printf "lambda_scope: %d ok, %d failures\n" !passed !failures

let boundary_scope_checks () =
  let check label ok =
    printf "%-64s %s\n" label (if ok then "ok" else "FAIL");
    if not ok then incr failures
  in
  let scope = Ident.fresh_replay_scope () in
  let occupied = Ident.Tvar (scope ^ "0") in
  let value = Term.mk_var occupied si in
  let x = Ident.Tvar "boundary_lambda_x" in
  let y = Ident.Tvar "boundary_lambda_y" in
  let right =
    T_array.mk_lambda (y, si) si (T_int.mk_add (Term.mk_var y si) (lit 1))
  in
  let rewrite value =
    let left =
      T_array.mk_lambda (x, si) si (T_int.mk_add (Term.mk_var x si) value)
    in
    Ident.with_replayed_fresh_names ~scope (fun () ->
        ArrayLiteralEq.extensional_array_eq left right)
  in
  let array_eq = rewrite value in
  check "boundary array extensionality retains its free value"
    (Set.mem (Formula.fvs_of array_eq) occupied);
  expect "boundary array equality remains satisfiable at free value one"
    (Formula.and_of [ Formula.eq value (lit 1); array_eq ])
    "sat";
  let old_array_eq =
    Formula.mk_forall [ (occupied, si) ]
      (Formula.eq (T_int.mk_add value value) (T_int.mk_add value (lit 1)))
  in
  expect "old captured array equality contradicts free value one"
    (Formula.and_of [ Formula.eq value (lit 1); old_array_eq ])
    "unsat";
  let clean = rewrite (iv "boundary_ordinary_value") in
  check "boundary array extensionality retains ordinary first draw"
    (match clean with
    | Formula.Bind (Formula.Forall, [ (j, _) ], _, _) ->
        Ident.tvar_equal j occupied
    | _ -> false);
  let seq v = T_seq.mk_concat si (T_seq.mk_unit si v) (T_seq.mk_empty si) in
  let seq_eq =
    Ident.with_replayed_fresh_names ~scope (fun () ->
        ArrayLiteralEq.extensional_sequence_eq (seq value) (seq (lit 1)))
  in
  check "boundary sequence extensionality retains its free value"
    (Set.mem (Formula.fvs_of seq_eq) occupied);
  expect "boundary sequence equality remains satisfiable at free value one"
    (Formula.and_of [ Formula.eq value (lit 1); seq_eq ])
    "sat";
  let old_seq_eq =
    Formula.mk_forall [ (occupied, si) ]
      (Formula.mk_imply
         (Formula.and_of [ Formula.leq (lit 0) value; Formula.lt value (lit 1) ])
         (Formula.eq value (lit 1)))
  in
  expect "old captured sequence equality contradicts free value one"
    (Formula.and_of [ Formula.eq value (lit 1); old_seq_eq ])
    "unsat";
  let head = Term.mk_fvar_app x [ si ] si [ lit 0 ] in
  let unsafe = T_array.mk_lambda (x, si) si head in
  let index = iv "boundary_read_index" in
  let read = ArrayLiteralEq.read_array_at si si unsafe index in
  check "boundary lambda read preserves an independent function head"
    (Poly.equal read (T_array.mk_select si si unsafe index));
  let old_read = Term.subst (Map.Poly.singleton x index) head in
  check "old lambda read renames an independent function head"
    (Poly.equal old_read
       (Term.mk_fvar_app (Ident.Tvar "boundary_read_index") [ si ] si [ lit 0 ]))

let () =
  lambda_scope_checks ();
  boundary_scope_checks ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--lambda-scope-only") then
    exit (if !failures = 0 then 0 else 1);
  let id_lam () = lam (fun x -> x) in
  let fls1 = Formula.eq (store (id_lam ()) (lit 7) (lit 0)) (store (const (lit 3)) (lit 7) (lit 0)) in
  expect "store (lam x. x) 7 0 = store (const 3) 7 0" fls1 "unsat";
  expect "store (lam x. x) 7 0 = store (lam x. 3) 7 0"
    (Formula.eq (store (id_lam ()) (lit 7) (lit 0)) (store (lam (fun _ -> lit 3)) (lit 7) (lit 0)))
    "unsat";
  expect "store (lam x. x) 7 0 = store (lam x. x + 1) 7 0"
    (Formula.eq (store (id_lam ()) (lit 7) (lit 0))
       (store (lam (fun x -> T_int.mk_add x (lit 1))) (lit 7) (lit 0)))
    "unsat";
  expect "the labeling's shape: store (lam x. ite(x=0,0,x)) 7 0 = store (const 3) 7 0"
    (Formula.eq
       (store (lam (fun x -> T_bool.ifte (Formula.eq x (lit 0)) (lit 0) x)) (lit 7) (lit 0))
       (store (const (lit 3)) (lit 7) (lit 0)))
    "unsat";
  expect "store (lam x. x) 7 0 = store (lam x. ite(x=7,1,x)) 7 0 (true)"
    (Formula.eq (store (id_lam ()) (lit 7) (lit 0))
       (store (lam (fun x -> T_bool.ifte (Formula.eq x (lit 7)) (lit 1) x)) (lit 7) (lit 0)))
    "sat";
  expect "store (lam x. x) i 0 = store (lam x. x) 7 0 (sat at i = 7)"
    (Formula.eq (store (id_lam ()) (iv "i") (lit 0)) (store (id_lam ()) (lit 7) (lit 0)))
    "sat";
  expect "store (lam x. x) 7 0 != store (lam x. x) 7 0"
    (Formula.neq (store (id_lam ()) (lit 7) (lit 0)) (store (id_lam ()) (lit 7) (lit 0)))
    "unsat";
  expect "store (lam x. x) 7 0 != store (const 3) 7 0"
    (Formula.neq (store (id_lam ()) (lit 7) (lit 0)) (store (const (lit 3)) (lit 7) (lit 0)))
    "sat";
  let a_lam () = store (id_lam ()) (lit 7) (lit 0) in
  let a_c3 = store (const (lit 3)) (lit 7) (lit 0) in
  let a_lam' () = store (lam (fun x -> T_bool.ifte (Formula.eq x (lit 7)) (lit 1) x)) (lit 7) (lit 0) in
  let fls_dt =
    Formula.and_of [ Formula.eq wv (mk (a_lam ())); Formula.eq wv (mk a_c3) ]
  in
  expect "w = mk (store (lam x. x) 7 0) /\\ w = mk (store (const 3) 7 0)" fls_dt
    "unsat";
  expect_not_unsat "w = mk (store (lam x. x) 7 0) /\\ w = mk (the same array, written apart)"
    (Formula.and_of [ Formula.eq wv (mk (a_lam ())); Formula.eq wv (mk (a_lam' ())) ]);
  expect "mk (store (lam x. x) 7 0) != mk (store (const 3) 7 0)"
    (Formula.neq (mk (a_lam ())) (mk a_c3)) "sat";
  expect "mk (store (lam x. x) 7 0) = mk (store (const 3) 7 0)"
    (Formula.eq (mk (a_lam ())) (mk a_c3)) "unsat";
  expect "r = ra (store (lam x. x) 7 0) /\\ r = ra (store (const 3) 7 0)"
    (Formula.and_of [ Formula.eq rv (ra (a_lam ())); Formula.eq rv (ra a_c3) ])
    "unsat";
  expect "r = ra (store (lam x. x) 7 0) /\\ r = rb 1"
    (Formula.and_of [ Formula.eq rv (ra (a_lam ())); Formula.eq rv (rb (lit 1)) ])
    "unsat";
  expect_not_unsat "r = ra (store (lam x. x) 7 0)"
    (Formula.eq rv (ra (a_lam ())));
  expect "w = ite (i = 0) (mk lam-array) (mk lam-array) /\\ w = mk (const 3 array)"
    (Formula.and_of
       [
         Formula.eq wv
           (T_bool.ifte (Formula.eq (iv "i") (lit 0)) (mk (a_lam ())) (mk (a_lam' ())));
         Formula.eq wv (mk a_c3);
       ])
    "unsat";
  expect "t = (store (lam x. x) 7 0, 1) /\\ t = (store (const 3) 7 0, 1)"
    (Formula.and_of [ Formula.eq tv (tup (a_lam ()) (lit 1)); Formula.eq tv (tup a_c3 (lit 1)) ])
    "unsat";
  expect_not_unsat "t = (store (lam x. x) 7 0, 1) /\\ t = (the same array, 1)"
    (Formula.and_of [ Formula.eq tv (tup (a_lam ()) (lit 1)); Formula.eq tv (tup (a_lam' ()) (lit 1)) ]);
  (* Sequences are another container: equality must compare their elements,
     including arrays held below [seq.unit] and [seq.++].  These formulas
     enter [check_sat] directly, without frontend simplification. *)
  let seq_sort = T_seq.SSeq arr_sort in
  let sv = Term.mk_var (Ident.Tvar "seq_arrays") seq_sort in
  let unit_arr = T_seq.mk_unit arr_sort in
  let pair_arr a b = T_seq.mk_concat arr_sort (unit_arr a) (unit_arr b) in
  expect "s = seq.unit (lambda array) /\\ s = seq.unit (const 3 array)"
    (Formula.and_of
       [ Formula.eq sv (unit_arr (a_lam ())); Formula.eq sv (unit_arr a_c3) ])
    "unsat";
  expect "seq.unit (lambda array) = seq.unit (const 3 array)"
    (Formula.eq (unit_arr (a_lam ())) (unit_arr a_c3))
    "unsat";
  expect "seq.unit (lambda array) != seq.unit (const 3 array)"
    (Formula.neq (unit_arr (a_lam ())) (unit_arr a_c3))
    "sat";
  expect_not_unsat
    "seq.unit (lambda array) = seq.unit (same array, written apart)"
    (Formula.eq (unit_arr (a_lam ())) (unit_arr (a_lam' ())));
  expect "seq.unit (lambda array) = seq.empty"
    (Formula.eq (unit_arr (a_lam ())) (T_seq.mk_empty arr_sort))
    "unsat";
  expect "s = concat (const 3, lambda) /\\ s = concat (const 3, const 3)"
    (Formula.and_of
       [
         Formula.eq sv (pair_arr a_c3 (a_lam ()));
         Formula.eq sv (pair_arr a_c3 a_c3);
       ])
    "unsat";
  expect "concat (lambda, const 3) != concat (const 3, const 3)"
    (Formula.neq (pair_arr (a_lam ()) a_c3) (pair_arr a_c3 a_c3))
    "sat";
  expect_not_unsat "concat (lambda, const 3) = concat (same array, const 3)"
    (Formula.eq (pair_arr (a_lam ()) a_c3) (pair_arr (a_lam' ()) a_c3));
  let ssv = Term.mk_var (Ident.Tvar "seq_seq_arrays") (T_seq.SSeq seq_sort) in
  let nested a = T_seq.mk_unit seq_sort (unit_arr a) in
  expect "ss = seq.unit (seq.unit lambda) /\\ ss = seq.unit (seq.unit const 3)"
    (Formula.and_of
       [ Formula.eq ssv (nested (a_lam ())); Formula.eq ssv (nested a_c3) ])
    "unsat";
  expect_not_unsat
    "seq.unit (seq.unit lambda) = nested same array, written apart"
    (Formula.eq (nested (a_lam ())) (nested (a_lam' ())));
  Atomic.set Zi.lambda_array_eq_rewrite false;
  printf "%-64s info  %s (the library alone; 5.1.0 answers sat)\n"
    "rewrite off: store (lam x. x) 7 0 = store (const 3) 7 0" (answer fls1);
  printf "%-64s info  %s (the library alone; 5.1.0 answers sat)\n"
    "rewrite off: w = mk (lam array) /\\ w = mk (const 3 array)" (answer fls_dt);
  Atomic.set Zi.lambda_array_eq_rewrite true;
  printf "failures %d\n" !failures;
  if !failures > 0 then exit 1
