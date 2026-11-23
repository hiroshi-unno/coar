(* Does [Evaluator.seq_pointwise_eqs_as_extract] keep its contract?
 *
 * It replaces a universal [forall k:Int. k < 0 \/ k >= len a \/ a[k] =
 * b[k + t]] by [(B /\ a = extract b t (len a)) \/ (not B /\ the universal)],
 * [B] = [0 <= t /\ t + len a <= len b], and its dual [exists k. 0 <= k <
 * len a /\ a[k] != b[k + t]] likewise, and leaves every other formula
 * physically as it is.  Checked:
 *   - the shapes it must rewrite are rewritten: the guards in the forms the
 *     validator's questions carry ([k < 0], [0 <= -1 - k], [0 > k] and
 *     [k >= len a], [0 <= k - len a]), the equation either way round, the
 *     offset on either side of the sum, a free or compound offset, under a
 *     negation and inside a conjunction;
 *   - each rewritten formula is equivalent to its input: Z3 finds no model of
 *     [not (phi <=> phi')] (out-of-range reads are values the solver chooses
 *     per sequence and index, as in every model of the theory);
 *   - the shapes it must leave alone are returned physically: a guard range
 *     narrower or wider than [a]'s, the bound read off the other sequence, a
 *     shifted index on the bare side, a coefficient of two, a fourth
 *     disjunct, an existential, a binder of another sort, a read of the same
 *     sequence on both sides through a variable it depends on;
 *   - the motivating validation question -- premises saying [x2] has [s]'s
 *     length and agrees with [s] from offset 0, goal [x2 != s] -- is unsat
 *     once rewritten (it is the question Z3 left undecided at 25 s).
 *
 * Run from the repository root:
 *   dune build test/seq_pointwise_extract.exe && ./_build/default/test/seq_pointwise_extract.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let int_seq = T_seq.SSeq T_int.SInt
let var n s = Term.mk_var (Ident.Tvar n) s
let a = var "a" int_seq
let b = var "b" int_seq
let t = var "t" T_int.SInt
let u = var "u" T_int.SInt
let k_id = Ident.Tvar "k"
let k = var "k" T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let len s = T_seq.mk_len T_int.SInt s
let nth s j = T_seq.mk_nth T_int.SInt s j
let fa ?(sort = T_int.SInt) body = Formula.mk_forall [ (k_id, sort) ] body
let fenv = Map.Poly.empty

let equivalent phi phi' =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg (Formula.mk_iff phi phi') ]
  with
  | `Unsat -> `Same
  | `Sat _ -> `Differs
  | _ -> `Undecided

let lit vs =
  match vs with
  | [] -> T_seq.mk_empty T_int.SInt
  | v :: rest ->
      List.fold rest ~init:(T_seq.mk_unit T_int.SInt (i v)) ~f:(fun acc v ->
          T_seq.mk_concat T_int.SInt acc (T_seq.mk_unit T_int.SInt (i v)))

let seqs = [ []; [ 0 ]; [ 1 ]; [ 0; 1 ]; [ 1; 1 ]; [ 0; 1; 0 ]; [ 1; 0; 1 ] ]

let ground_instances () =
  Random.init 20261021;
  List.init 60 ~f:(fun _ ->
      let pick l = List.nth_exn l (Random.int (List.length l)) in
      Map.Poly.of_alist_exn
        [
          (Ident.Tvar "a", lit (pick seqs));
          (Ident.Tvar "b", lit (pick seqs));
          (Ident.Tvar "t", i (Random.int 5 - 1));
          (Ident.Tvar "u", i (Random.int 5 - 1));
        ])

(* guard forms *)
let lo_lt = Formula.lt k (i 0)
let lo_le = Formula.leq (i 0) (T_int.mk_sub (i (-1)) k)
let lo_gt = Formula.gt (i 0) k
let hi_ge s = Formula.geq k (len s)
let hi_le s = Formula.leq (i 0) (T_int.mk_sub k (len s))

let must_rewrite =
  [
    ("plain", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("validator guard forms", fa (Formula.or_of [ Formula.eq (nth a k) (nth b (T_int.mk_add t k)); lo_le; hi_le a ]));
    ("reversed equation", fa (Formula.or_of [ lo_gt; Formula.eq (nth b (T_int.mk_add t k)) (nth a k); hi_ge a ]));
    ("literal offset", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k (i 2))) ]));
    ("zero offset", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b k) ]));
    ("compound offset", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k (T_int.mk_add t u))) ]));
    ("under a negation", Formula.mk_neg (fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ])));
    ("dual existential",
     Formula.mk_exists [ (k_id, T_int.SInt) ]
       (Formula.and_of [ Formula.geq k (i 0); Formula.lt k (len a); Formula.neq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("in a conjunction",
     Formula.and_of [ Formula.geq t (i 0); fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]) ]);
  ]

let must_keep =
  [
    ("narrower range", fa (Formula.or_of [ lo_lt; Formula.geq k (T_int.mk_sub (len a) (i 1)); Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("wider range", fa (Formula.or_of [ Formula.lt k (i (-1)); hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("bound of the other sequence", fa (Formula.or_of [ lo_lt; hi_ge b; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("shifted bare side", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a (T_int.mk_add k (i 1))) (nth b (T_int.mk_add k (i 1))) ]));
    ("coefficient two", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_mul (i 2) k)) ]));
    ("fourth disjunct", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.gt t (i 3); Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("existential", Formula.mk_exists [ (k_id, T_int.SInt) ] (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k t)) ]));
    ("offset reads the binder", fa (Formula.or_of [ lo_lt; hi_ge a; Formula.eq (nth a k) (nth b (T_int.mk_add k (len (T_seq.mk_extract T_int.SInt b k t)))) ]));
  ]

let local_predicate_scope_tests () =
  (* Typed API regression: a local predicate k() does not bind independent
     raw Int k. The predicate is unused, so deleting its declaration is a
     direct semantic oracle, independent of the rewrite under test. *)
  let local_k =
    { Formula.kind = Predicate.MuOrNu;
      name = Ident.tvar_to_pvar k_id;
      args = [];
      body = Formula.mk_false () }
  in
  let plain_condition = Formula.eq k (i 0) in
  let local_condition = Formula.mk_letrec [ local_k ] plain_condition in
  let make_a condition =
    T_seq.mk_unit T_int.SInt
      (T_bool.mk_if_then_else (T_bool.of_formula condition) (i 0) (i 1))
  in
  let dependent_a = make_a local_condition in
  let plain_a = make_a plain_condition in
  let singleton_zero = T_seq.mk_unit T_int.SInt (i 0) in
  let pointwise s =
    fa
      (Formula.or_of
         [ lo_lt;
           hi_ge s;
           Formula.eq (nth s k) (nth singleton_zero k) ])
  in
  let scoped_original = pointwise dependent_a in
  let scoped_rewritten = Evaluator.seq_pointwise_eqs_as_extract scoped_original in
  check "local predicate scope: all-name carrier retains raw binder spelling"
    (Set.mem (Formula.names_spelled_in (Formula.eq dependent_a dependent_a)) k_id);
  (* The legacy free-variable collector was repaired too, so it also sees a
     name a local binder spells; the independent all-name oracle above remains. *)
  check "local predicate scope: free collector retains raw Int k"
    (Set.mem (Term.tvs_of dependent_a) k_id);
  check "local predicate scope: dependent sequence must remain unchanged"
    (phys_equal scoped_original scoped_rewritten);
  let ground_k n phi =
    Formula.subst (Map.Poly.singleton k_id (i n)) phi
  in
  check "local predicate scope: manual original universal is true"
    (match equivalent (pointwise plain_a) (Formula.mk_true ()) with
     | `Same -> true | _ -> false);
  check "local predicate scope: manual sequence agrees at k=0"
    (match
       equivalent (ground_k 0 (Formula.eq plain_a singleton_zero))
         (Formula.mk_true ())
     with `Same -> true | _ -> false);
  check "local predicate scope: escaped equation is false at free k=1"
    (match
       equivalent (ground_k 1 (Formula.eq plain_a singleton_zero))
         (Formula.mk_false ())
     with `Same -> true | _ -> false);
  ()

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--local-predicate-scope-only") then (
    local_predicate_scope_tests ();
    printf "local_predicate_scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  List.iter must_rewrite ~f:(fun (name, phi) ->
      let phi' = Evaluator.seq_pointwise_eqs_as_extract phi in
      check ("rewritten: " ^ name) (not (phys_equal phi phi'));
      check ("no forall-only result: " ^ name)
        (String.is_substring (Formula.str_of phi') ~substring:"seq.extract");
      (* symbolically Z3 does not decide the equivalence (it needs the
         extensionality the rewrite is for), so it is asked at ground
         instances: every [a], [b] of length 0-3 over {0, 1} up to a sample,
         [t], [u] in -1..3, the out-of-range reads left to the solver *)
      let undecided = ref 0 and same = ref 0 in
      List.iter (ground_instances ()) ~f:(fun sub ->
          match equivalent (Formula.subst sub phi) (Formula.subst sub phi') with
          | `Same -> incr same
          | `Differs ->
              check
                (sprintf "equivalent: %s at %s" name
                   (String.concat ~sep:", "
                      (List.map (Map.Poly.to_alist sub) ~f:(fun (x, v) ->
                           Ident.name_of_tvar x ^ "=" ^ Term.str_of v))))
                false
          | `Undecided -> incr undecided);
      check (sprintf "decided ground equivalences: %s (%d same, %d undecided)" name !same !undecided)
        (!same > 0 && !undecided * 10 <= !same));
  List.iter must_keep ~f:(fun (name, phi) ->
      check ("kept: " ^ name)
        (phys_equal phi (Evaluator.seq_pointwise_eqs_as_extract phi)));
  (* the motivating question, as a validity question of the clause
     [len x2 = len s /\ (forall k. ...) => x2 = s] *)
  let x2 = var "x2" int_seq and s = var "s" int_seq in
  let clause =
    Formula.mk_imply
      (Formula.and_of
         [
           Formula.eq (len x2) (len s);
           fa (Formula.or_of [ lo_le; hi_le x2; Formula.eq (nth x2 k) (nth s (T_int.mk_add (i 0) k)) ]);
         ])
      (Formula.eq x2 s)
  in
  let clause' = Evaluator.seq_pointwise_eqs_as_extract (Formula.nnf_of clause) in
  check "motivating clause rewritten" (not (phys_equal clause clause'));
  (match Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ Formula.mk_neg clause' ] with
  | `Unsat -> incr ok
  | _ -> check "motivating clause proved valid once rewritten" false);
  printf "seq_pointwise_extract: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
