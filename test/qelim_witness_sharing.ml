(* Does [Qelim]'s witness sharing under [SkolemPred] share exactly the
 * occurrences its two rules license, and does a shared witness stay well
 * sorted?
 *
 * The rules: two existential occurrences under the same enclosing binders may
 * take one set of [FN] witness predicates when their bodies are equal after
 * the bound variables are renamed positionally ([Same_body]), or, under
 * [Same_body_or_disjunct], also when their nearest common ancestor is a
 * disjunction.  The rules are positional: a disjunct binding [x] and one
 * binding [y] may share.  A shared witness predicate is applied, at each
 * occurrence, to that occurrence's witnessed variable -- one per bound scalar
 * variable its body uses, in order -- so the occurrences must agree on the
 * sorts of those variables, not only on the sorts of all bound variables:
 * [exists (x:int) (r:real). r > 0] and [exists (x:int) (r:real). x > n] bind
 * the same sorts but witness a real and an integer.
 *
 * Checked, on hand-built formulas called directly on [encode_exists]:
 *   (a) licensed sharing happens: a disjunction of two occurrences shares,
 *       across different variable names too; a conjunction of two equal bodies
 *       shares;
 *   (b) unlicensed sharing does not: a conjunction of different bodies, and
 *       occurrences under different enclosing binders, keep their own
 *       witnesses; [Same_body] does not share a disjunction of different
 *       bodies;
 *   (c) every application of a witness predicate has the sorts it was declared
 *       with, and occurrences whose bound variables have the same sorts but
 *       whose bodies use different ones are not shared.  A class is keyed on
 *       the sorts of all bound variables while a shared witness is applied to
 *       the used ones; the two agree because [Formula.exists] drops a bound
 *       variable its body does not use, and these cases pin that.
 *   (d) mutation: a disjunction test that answers yes everywhere (sharing
 *       every pair under the same binders) fails (b)'s conjunction case.
 *
 * Build and run with
 *   dune build test/qelim_witness_sharing.exe && ./_build/default/test/qelim_witness_sharing.exe *)
open Core
open Ast
open Ast.LogicOld

module Make_q (S : sig
  val sharing : MuCLP.Qelim.witness_sharing
end) =
MuCLP.Qelim.Make (struct
  let config =
    MuCLP.Qelim.Config.
      { elimination = MuCLP.Qelim.SkolemPred; share_witnesses = S.sharing; bool_witness = false; keep_pure_exists = false; verbose = false }
end)

module Q_disj = Make_q (struct
  let sharing = MuCLP.Qelim.Same_body_or_disjunct
end)

module Q_same = Make_q (struct
  let sharing = MuCLP.Qelim.Same_body
end)

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n" name)

let tv s = Ident.Tvar s
let n = (tv "n", T_int.SInt)
let m = (tv "m", T_int.SInt)
let var (x, s) = Term.mk_var x s
let eq a b = Formula.mk_atom (T_bool.mk_eq a b)
let gt a b = Formula.mk_atom (T_int.mk_gt a b)
let rgt a b = Formula.mk_atom (T_real.mk_rgt a b)
let ex bounds body = Formula.mk_exists bounds body

(* the witness predicates made and whether every application of each has the
   sorts it is declared with *)
let summary (_, fml, _, unknowns) =
  let declared = Kind.pred_sort_env_map_of unknowns in
  let fns = Kind.pvars_of unknowns in
  let apps = Formula.pred_sort_env_of fml in
  let well_sorted =
    Set.for_all apps ~f:(fun (pv, sorts) ->
        match Map.Poly.find declared pv with
        | None -> true
        | Some d -> List.equal Stdlib.( = ) d sorts)
  in
  (Set.length fns, well_sorted)

let run name encode ~ctx fml ~expect =
  match encode "t_" ctx [] (Map.Poly.empty, Map.Poly.empty) fml with
  | exception exn ->
      incr failed;
      eprintf "FAIL %s: raised %s\n" name (Exn.to_string exn)
  | result ->
      let count, well_sorted = summary result in
      check (sprintf "%s: %d witnesses (got %d)" name expect count) (count = expect);
      check (name ^ ": well sorted") well_sorted

let disj = Q_disj.encode_exists ~conv_forall:false
let same = Q_same.encode_exists ~conv_forall:false
let x = (tv "x", T_int.SInt)
let y = (tv "y", T_int.SInt)
let r = (tv "r", T_real.SReal)

let () =
  let n_t = var n in
  (* (a) licensed *)
  run "disjunction, same variable" disj ~ctx:[ n ]
    (Formula.mk_or (ex [ x ] (gt (var x) n_t)) (ex [ x ] (gt n_t (var x))))
    ~expect:1;
  run "disjunction, different variables" disj ~ctx:[ n ]
    (Formula.mk_or (ex [ x ] (gt (var x) n_t)) (ex [ y ] (gt n_t (var y))))
    ~expect:1;
  run "conjunction, equal bodies" disj ~ctx:[ n ]
    (Formula.mk_and (ex [ x ] (gt (var x) n_t)) (ex [ y ] (gt (var y) n_t)))
    ~expect:1;
  run "conjunction, equal bodies, Same_body" same ~ctx:[ n ]
    (Formula.mk_and (ex [ x ] (gt (var x) n_t)) (ex [ y ] (gt (var y) n_t)))
    ~expect:1;
  (* (b) not licensed *)
  run "conjunction, different bodies" disj ~ctx:[ n ]
    (Formula.mk_and (ex [ x ] (gt (var x) n_t)) (ex [ x ] (gt n_t (var x))))
    ~expect:2;
  (* The canonical names are fresh for the whole formula.  With the old fixed
     [#share0], these two different bodies both became [rel z z] when the
     enclosing [z] had that spelling, and one witness was reused.  At [z = 1]
     they need the distinct witnesses [x = 0] and [y = 2]. *)
  let z = (tv "#share0", T_int.SInt) in
  let rel a b =
    Formula.mk_or
      (Formula.mk_and (eq a (T_int.zero ())) (eq b (T_int.one ())))
      (Formula.mk_and (eq a (T_int.one ())) (eq b (T_int.mk_int (Z.of_int 2))))
  in
  run "conjunction, canonical name collides with enclosing variable" disj
    ~ctx:[ z ]
    (Formula.mk_and
       (ex [ x ] (rel (var x) (var z)))
       (ex [ y ] (rel (var z) (var y))))
    ~expect:2;
  run "disjunction, different bodies, Same_body" same ~ctx:[ n ]
    (Formula.mk_or (ex [ x ] (gt (var x) n_t)) (ex [ x ] (gt n_t (var x))))
    ~expect:2;
  run "disjunction, different enclosing binders" disj ~ctx:[ n ]
    (Formula.mk_or
       (Formula.mk_forall [ m ] (ex [ x ] (gt (var x) (var m))))
       (ex [ x ] (gt (var x) n_t)))
    ~expect:2;
  (* (c) the witnessed sorts *)
  run "disjunction, same bound sorts, witnessed real against integer" disj
    ~ctx:[ n ]
    (Formula.mk_or
       (ex [ x; r ] (rgt (var r) (T_real.rzero ())))
       (ex [ x; r ] (gt (var x) n_t)))
    ~expect:2;
  run "disjunction, same bound sorts, two witnessed against one" disj
    ~ctx:[ n ]
    (Formula.mk_or
       (ex [ x; y ] (Formula.mk_and (gt (var x) n_t) (gt (var y) (var x))))
       (ex [ x; y ] (gt (var x) n_t)))
    ~expect:3;
  run "disjunction, same bound sorts, one witnessed integer each" disj
    ~ctx:[ n ]
    (Formula.mk_or (ex [ x; y ] (gt (var x) n_t)) (ex [ x; y ] (gt (var y) n_t)))
    ~expect:1;
  printf "qelim_witness_sharing: %d passed, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
