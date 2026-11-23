(* Do the shortcuts of [Qelim.qelim_aux1] give the plain rounds' result up to the
 * names of bound variables?
 *
 * The shortcuts: a substitution by the empty map is not performed on terms
 * without a beta-redex (the plain [Term.subst] rebuilds every node and gives
 * every binder a fresh name), and [elim_consts] does not put the disjuncts in
 * negation normal form again after a call that substituted no constant.
 *
 * Checked, on random clauses over Boolean and integer variables -- literals,
 * equalities and disequalities between variables (which form classes),
 * disequalities with constants, conjunctions, negated conjunctions,
 * implications and nested quantifiers -- with random bound and let-bound
 * variables:
 *   (a) [qelim_aux1 ~shortcuts:true] and [~shortcuts:false] return the same
 *       variables and alpha-equivalent formulas, and the same printed formula
 *       when the clause has no binder;
 *   (b) for [app_qelim], which runs [qelim_aux2] after it: alpha-equivalent
 *       results without the final simplification, and with it results whose
 *       universal closures Z3 proves equivalent (the simplifier orients atoms
 *       and orders operands by variable names, so a renamed binder can change
 *       the printed form: [#tvar102 > i1] against [i1 < k690]);
 *   (c) the shortcuts fire: on clauses with a binder, the shortcut runs draw
 *       fewer fresh names in total;
 *   (d) mutation: skipping the normal form after every call (the shortcut
 *       without its condition) is caught -- a constant substituted for a
 *       Boolean variable that occurs bare under a negation leaves [not true],
 *       which the normal form rewrites to [false].  The conversion from
 *       [LogicOld] writes a Boolean variable as [b = true], where the
 *       substitution gives [true <> true] and the normal form changes nothing,
 *       so these clauses are built in [Logic] directly;
 *   (e) mutation: dropping the redex guard is caught -- the empty substitution
 *       reduces a redex already present, so returning the term unchanged is
 *       not alpha-equivalent to it.
 * Z3 is asked only for the equivalences of (b).
 *
 * Build and run with
 *   dune build test/qelim_speedups.exe && ./_build/default/test/qelim_speedups.exe *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module L = Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let nb = 4
let ni = 4
let bvar i = Ident.Tvar (sprintf "b%d" i)
let ivar i = Ident.Tvar (sprintf "i%d" i)
let b i = Formula.of_bool_var (bvar i)
let it i = Term.mk_var (ivar i) T_int.SInt
let int_lit n = T_int.mk_int (Z.of_int n)
let rnd = Random.State.make [| 20261017 |]
let pick n = Random.State.int rnd n

let rec lit depth =
  match pick (if depth > 0 then 13 else 10) with
  | 0 -> b (pick nb)
  | 1 -> Formula.mk_neg (b (pick nb))
  | 2 -> Formula.eq (it (pick ni)) (it (pick ni))
  | 3 -> Formula.neq (it (pick ni)) (it (pick ni))
  | 4 -> Formula.neq (it (pick ni)) (int_lit (pick 5))
  | 5 -> Formula.eq (it (pick ni)) (int_lit (pick 5))
  | 6 ->
      Formula.mk_atom
        (T_int.mk_leq
           (it (pick ni))
           (T_int.mk_add (it (pick ni)) (int_lit (pick 3))))
  | 7 ->
      Formula.eq
        (T_bool.of_atom (Atom.of_bool_var (bvar (pick nb))))
        (if pick 2 = 0 then T_bool.mk_true () else T_bool.mk_false ())
  | 8 -> Formula.mk_neg (Formula.eq (it (pick ni)) (it (pick ni)))
  | 9 -> Formula.mk_neg (b (pick nb))
  | 10 -> Formula.mk_and (lit (depth - 1)) (lit (depth - 1))
  | 11 -> Formula.mk_neg (Formula.mk_and (lit (depth - 1)) (lit (depth - 1)))
  | _ -> Formula.mk_imply (lit (depth - 1)) (lit (depth - 1))

let quantified () =
  let k = Ident.Tvar (sprintf "k%d" (pick 1000)) in
  let kt = Term.mk_var k T_int.SInt in
  let body =
    Formula.mk_and
      (Formula.mk_atom (T_int.mk_leq kt (it (pick ni))))
      (if pick 2 = 0 then Formula.neq kt (it (pick ni)) else lit 1)
  in
  let q =
    if pick 2 = 0 then Formula.mk_exists [ (k, T_int.SInt) ] body
    else Formula.mk_forall [ (k, T_int.SInt) ] body
  in
  if pick 3 = 0 then Formula.mk_neg q else q

let clause ~binders =
  let n = 2 + pick 6 in
  Formula.or_of
    (List.init n ~f:(fun _ ->
         if binders && pick 4 = 0 then quantified () else lit 2))

let senv_of phi =
  Map.Poly.of_alist_exn
    (List.map
       (Set.to_list (Formula.sort_env_of phi))
       ~f:(fun (x, s) -> (x, L.ExtTerm.of_old_sort s)))

let random_sub m = Map.Poly.filter_keys m ~f:(fun _ -> pick 4 = 0)
let str = L.ExtTerm.str_of

let same_result ~binder name (u1, d1, p1) (u2, d2, p2) =
  check
    (name ^ ": same variables")
    (Set.equal (Map.key_set u1) (Map.key_set u2));
  check
    (name ^ ": alpha-equivalent formulas")
    (PCSatCommon.CandidateEquiv.alpha_equal p1 p2);
  check
    (name ^ ": alpha-equivalent definitions")
    (List.equal PCSatCommon.CandidateEquiv.alpha_equal d1 d2);
  if not binder then
    check
      (sprintf "%s: same printed formula without binders (%s vs %s)" name
         (str p1) (str p2))
      (String.equal (str p1) (str p2))

let draws f =
  let before = Atomic.get Ident.tvar_count in
  let r = f () in
  (r, Atomic.get Ident.tvar_count - before)

let () =
  let exi = Map.Poly.empty in
  let draws_off = ref 0 and draws_on = ref 0 in
  let cases = 3000 in
  for c = 1 to cases do
    let binders = c % 2 = 0 in
    let phi = clause ~binders in
    let uni = senv_of phi in
    let bounds = random_sub uni in
    let let_bounds =
      random_sub (Map.Poly.filter_keys uni ~f:(Fn.non (Map.Poly.mem bounds)))
    in
    let uni = Map.Poly.filter_keys uni ~f:(Fn.non (Map.Poly.mem let_bounds)) in
    let phil = L.ExtTerm.of_old_formula phi in
    let defs = [] in
    let name = sprintf "case %d [%s]" c (Formula.str_of phi) in
    (* (a) *)
    let r_off, n_off =
      draws (fun () ->
          Qelim.qelim_aux1 ~shortcuts:false let_bounds bounds exi
            (uni, defs, phil))
    in
    let r_on, n_on =
      draws (fun () -> Qelim.qelim_aux1 let_bounds bounds exi (uni, defs, phil))
    in
    same_result ~binder:binders (name ^ " aux1") r_off r_on;
    check (name ^ ": the shortcut draws no more names") (n_on <= n_off);
    if binders then (
      draws_off := !draws_off + n_off;
      draws_on := !draws_on + n_on);
    (* (b) *)
    if c % 5 = 0 then (
      let app ~simplify ~shortcuts =
        Qelim.app_qelim ~simplify ~shortcuts let_bounds bounds exi
          (uni, defs, phil)
      in
      same_result ~binder:true
        (name ^ " app_qelim unsimplified")
        (app ~simplify:false ~shortcuts:false)
        (app ~simplify:false ~shortcuts:true);
      let u1, _, p1 = app ~simplify:true ~shortcuts:false in
      let u2, _, p2 = app ~simplify:true ~shortcuts:true in
      check
        (name ^ " app_qelim: same variables")
        (Set.equal (Map.key_set u1) (Map.key_set u2));
      let closure p =
        let f =
          L.ExtTerm.to_old_fml exi
            (Map.force_merge let_bounds (Map.force_merge bounds uni))
            p
        in
        Formula.mk_forall_if_bounded (Set.to_list (Formula.sort_env_of f)) f
      in
      check
        (name ^ " app_qelim: closures equivalent (Z3)")
        (Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
           (Formula.mk_iff (closure p1) (closure p2))))
  done;
  printf "fresh-name draws on clauses with binders: plain %d, shortcuts %d\n"
    !draws_off !draws_on;
  (* (c) *)
  check "(c) the shortcuts fire" (!draws_on < !draws_off);
  (* (d): the old, unconditional skip *)
  let mutant let_bounds bounds (uni, defs, phi) =
    let rec go nnf (uni, defs, phi) =
      let x, _ = Qelim.elim_consts ~nnf bounds (uni, defs, phi) in
      let x = Qelim.elim_eqcls let_bounds bounds x in
      let x, _ = Qelim.elim_consts ~nnf:false bounds x in
      let uni', defs', phi' = Qelim.reduce x in
      if Map.Poly.length uni > Map.Poly.length uni' then
        go false (uni', defs', phi')
      else (uni', defs', phi')
    in
    go true (uni, defs, phi)
  in
  (* clauses over bare Boolean variables, built in [Logic] *)
  let lb i = L.Term.mk_var (bvar i) in
  let lnot t = L.Term.mk_apps (L.BoolTerm.mk_not ()) [ t ] in
  let land_ t1 t2 = L.Term.mk_apps (L.BoolTerm.mk_and ()) [ t1; t2 ] in
  let lleq i j =
    L.Term.mk_apps (L.ExtTerm.mk_leq ())
      [ L.Term.mk_var (ivar i); L.Term.mk_var (ivar j) ]
  in
  let rec blit depth =
    match pick (if depth > 0 then 5 else 3) with
    | 0 -> lb (pick nb)
    | 1 -> lnot (lb (pick nb))
    | 2 -> lleq (pick ni) (pick ni)
    | 3 -> land_ (blit (depth - 1)) (blit (depth - 1))
    | _ -> lnot (land_ (blit (depth - 1)) (blit (depth - 1)))
  in
  let lsenv =
    Map.Poly.of_alist_exn
      (List.init nb ~f:(fun i -> (bvar i, L.BoolTerm.SBool))
      @ List.init ni ~f:(fun i -> (ivar i, L.IntTerm.SInt)))
  in
  let directed =
    (* [not b0] fixes b0 := true and leaves [not true /\ b1] in the second
       disjunct; an unconditional skip keeps it, the normal form makes it
       [false /\ b1] *)
    L.BoolTerm.or_of [ lnot (lb 0); land_ (lnot (lb 0)) (lb 1); lleq 0 1 ]
  in
  let caught = ref 0 in
  let try_mutant phil =
    let uni = lsenv in
    (* the shortcut runs agree with the plain ones on these clauses too *)
    same_result ~binder:false "bare Boolean clause"
      (Qelim.qelim_aux1 ~shortcuts:false Map.Poly.empty Map.Poly.empty exi
         (uni, [], phil))
      (Qelim.qelim_aux1 Map.Poly.empty Map.Poly.empty exi (uni, [], phil));
    let _, _, p0 =
      Qelim.qelim_aux1 ~shortcuts:false Map.Poly.empty Map.Poly.empty exi
        (uni, [], phil)
    in
    let _, _, p1 = mutant Map.Poly.empty Map.Poly.empty (uni, [], phil) in
    if Option.is_some (Sys.getenv "QS_DEBUG") then
      printf "DEBUG in: %s\n  plain: %s\n  mutant: %s\n" (str phil) (str p0)
        (str p1);
    if not (String.equal (str p0) (str p1)) then incr caught
  in
  try_mutant directed;
  check "(d) the unconditional skip is caught on the directed clause"
    (!caught = 1);
  let after_directed = !caught in
  for _ = 1 to 500 do
    try_mutant (L.BoolTerm.or_of (List.init (2 + pick 5) ~f:(fun _ -> blit 2)))
  done;
  printf "(d) unconditional skip differs on %d of 501 clauses\n" !caught;
  check "(d) the unconditional skip is caught on random clauses"
    (!caught > after_directed);
  (* (e) *)
  let x = Ident.Tvar "x" and y = Ident.Tvar "y" in
  let redex =
    L.Term.mk_apps
      (L.Term.mk_lambda
         [ (x, L.IntTerm.SInt) ]
         (L.BoolTerm.neq_of L.IntTerm.SInt (L.Term.mk_var x) (L.Term.mk_var y)))
      [ L.IntTerm.mk_int (Z.of_int 3) ]
  in
  let reduced = L.Term.subst Map.Poly.empty redex in
  check "(e) the redex test sees the redex" (Qelim.has_beta_redex redex);
  check "(e) the reduced term has none" (not (Qelim.has_beta_redex reduced));
  check
    "(e) returning the redex unchanged would differ from the plain substitution"
    (not (PCSatCommon.CandidateEquiv.alpha_equal redex reduced));
  let _, _, kept =
    Qelim.subst_all ~shortcuts:true Map.Poly.empty (Map.Poly.empty, [], redex)
  in
  check "(e) the guarded shortcut reduces it as the plain substitution does"
    (PCSatCommon.CandidateEquiv.alpha_equal kept reduced);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
