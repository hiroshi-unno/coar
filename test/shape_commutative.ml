(* Does [ClauseOld.condense_pure ~shape_candidates:true ~shape_commutative:true] find the renamed
 * copies whose variables cross another variable in name order, and stay exact?
 *
 * The normal form a disjunct is compared in orders a sum's summands by variable name.  A renamed
 * copy of a disjunct whose renamed variable moves past another variable with the same coefficient
 * therefore prints with the same shape and two summands swapped: [9 - a - m + c >= 0] (with [a]
 * before [m] by name) is the copy of [9 - m - q + c >= 0] under [a -> q], and the printed
 * alignment pairs [a] with [m].  The shape restriction alone then offers only [m] (and the other
 * variables of the disjunct, for a merge), so the copy is kept; with [shape_commutative] a variable
 * is also offered every variable of a same-shaped disjunct that has its role there up to the
 * order of the summands, which is [q].
 *
 * Checked here:
 *   - the hand case above: kept by the restriction alone, dropped with the extension, equivalent;
 *   - with the extension off the result is the one the restriction alone gives (the default does
 *     not move);
 *   - random clauses of sums with unit coefficients and renamed copies of random subsets, the
 *     copies' variables named so that they fall on either side of the originals' names: every
 *     result is equivalent to its input (Z3), never larger, and the extension drops every copy at
 *     least as often as the restriction alone (it only adds candidates).
 *
 * Equivalence of two clauses that share their atoms: for every interpretation of the predicate,
 *   forall v. (not P(xa) \/ phi)  <=>  forall v. (not P(xa) \/ phi')
 * holds iff  forall xa. ((forall xp. phi) <=> (forall xp. phi'))  is valid, where xa are the
 * atom's variables and xp the others.
 *
 * Build and run with
 *   dune build test/shape_commutative.exe && ./_build/default/test/shape_commutative.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int_s = T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) int_s
let num n = T_int.mk_int (Z.of_int n)
let m = v "m"
let c = v "c"
let atom = Atom.mk_pvar_app (Ident.Pvar "P") [ int_s; int_s ] [ m; c ]
let anchored = Set.Poly.of_list [ Ident.Tvar "m"; Ident.Tvar "c" ]

let run ~shape ~comm lits =
  let phi = Formula.or_of lits in
  let _, _, phi' =
    if comm then
      ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~shape_candidates:shape
        ~shape_commutative:true
        (Set.Poly.empty, Set.Poly.singleton atom, phi)
    else
      ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~shape_candidates:shape
        (Set.Poly.empty, Set.Poly.singleton atom, phi)
  in
  (phi, phi')

let ndisj phi = List.length (Formula.disjuncts_list_of phi)

let equivalent phi phi' =
  let priv f =
    Set.to_list (Formula.term_sort_env_of f)
    |> List.filter ~f:(fun (y, _) -> not (Set.mem anchored y))
  in
  let all f = Formula.forall (priv f) f in
  let query = Formula.mk_neg (Formula.mk_iff (all phi) (all phi')) in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty [ query ]
  with
  | `Unsat -> true
  | _ -> false

(* [k + s1 t1 + s2 t2 + ... >= 0] with unit signs *)
let sum_geq k terms =
  let ts =
    List.map terms ~f:(fun (sign, t) -> if sign then t else T_int.mk_neg t)
  in
  Formula.geq (T_int.mk_sum (num k) ts) (num 0)

let () =
  (* the hand case: [q] private and after [c] by name, its copy [a] before [c], so that
     [1 + q + c >= 0] prints as [1 + c + q >= 0] and its copy as [1 + a + c >= 0]: one shape,
     with the printed alignment pairing [a] with [c] *)
  let q = v "q" and r = v "r" and t = v "t" and a = v "a" and b = v "b" in
  let lits =
    [ sum_geq 1 [ (true, q); (true, c) ]; sum_geq (-1) [ (false, t) ];
      sum_geq 1 [ (false, q); (false, r) ]; sum_geq 1 [ (true, a); (true, c) ];
      sum_geq (-1) [ (false, b) ] ]
  in
  let phi, only_shape = run ~shape:true ~comm:false lits in
  let _, with_comm = run ~shape:true ~comm:true lits in
  let _, plain = run ~shape:false ~comm:false lits in
  check
    (sprintf "the copy crossing [c] in name order: unrestricted %d, shape alone %d, with the \
              extension %d disjuncts (of 5)"
       (ndisj plain) (ndisj only_shape) (ndisj with_comm))
    (ndisj plain = 3 && ndisj only_shape > 3 && ndisj with_comm = 3);
  check "the hand case with the extension: equivalent" (equivalent phi with_comm);
  check "the extension off gives the restriction's result"
    (let _, _, explicit_off =
       ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~shape_candidates:true
         ~shape_commutative:false
         (Set.Poly.empty, Set.Poly.singleton atom, Formula.or_of lits)
     in
     Stdlib.( = ) (Formula.str_of only_shape) (Formula.str_of explicit_off));
  (* random clauses *)
  let rand = Random.State.make [| 20261005 |] in
  let pick l = List.nth_exn l (Random.State.int rand (List.length l)) in
  let privs = List.init 5 ~f:(fun i -> sprintf "m%d" i) in
  let lit vars =
    let n = 1 + Random.State.int rand 3 in
    let terms = List.init n ~f:(fun _ -> (Random.State.bool rand, pick vars)) in
    sum_geq (Random.State.int rand 7 - 3) terms
  in
  let nfail = ref 0 and nall_shape = ref 0 and nall_comm = ref 0 and nall_plain = ref 0 in
  let total = 200 in
  for k = 1 to total do
    let vars = m :: c :: List.map privs ~f:v in
    let base = List.init (3 + Random.State.int rand 6) ~f:(fun _ -> lit vars) in
    (* each private variable renamed to a name before or after every original's *)
    let ren =
      Map.Poly.of_alist_exn
      @@ List.map privs ~f:(fun n ->
             let side = if Random.State.bool rand then "a" else "z" in
             (Ident.Tvar n, v (sprintf "%s%s_%d" side n k)))
    in
    let copy =
      List.filter base ~f:(fun _ -> Random.State.bool rand)
      |> List.map ~f:(Formula.subst ren)
    in
    let lits = base @ copy in
    let fixed_part =
      List.count copy ~f:(fun l -> Set.for_all (Formula.tvs_of l) ~f:(Set.mem anchored))
    in
    let all_dropped phi' = ndisj phi' <= List.length base + fixed_part in
    let phi, sh = run ~shape:true ~comm:false lits in
    let _, cm = run ~shape:true ~comm:true lits in
    let _, pl = run ~shape:false ~comm:false lits in
    if all_dropped sh then incr nall_shape;
    if all_dropped cm then incr nall_comm;
    if all_dropped pl then incr nall_plain;
    if all_dropped cm && (not (all_dropped sh)) && Option.is_some (Sys.getenv "SHOW2") then
      printf "GAIN %d %d: %s\n" k (List.length lits)
        (String.concat ~sep:" | " (List.map lits ~f:Formula.str_of));
    if all_dropped pl && (not (all_dropped cm)) && Option.is_some (Sys.getenv "SHOW") then
      printf "MISS %d: %s\n  comm: %s\n" k
        (String.concat ~sep:" | " (List.map lits ~f:Formula.str_of))
        (String.concat ~sep:" | " (List.map (Formula.disjuncts_list_of cm) ~f:Formula.str_of));
    if ndisj cm > ndisj phi || not (equivalent phi cm) then (
      incr nfail;
      printf "FAIL random %d: %s  ==>  %s\n" k (Formula.str_of phi) (Formula.str_of cm))
  done;
  check
    (sprintf
       "random: %d failures of %d; every copy dropped by the restriction alone on %d, with the \
        extension on %d, unrestricted on %d"
       !nfail total !nall_shape !nall_comm !nall_plain)
    (!nfail = 0 && !nall_comm >= !nall_shape && !nall_comm > !nall_shape);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
