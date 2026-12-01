(* Does the refutation by unfolding ([refute_by_unfolding] of the
 * preprocessor, [PCSatCommon.UnfoldRefute]) keep its contract?  An unknown's
 * facts and steps are unfolded into a formula that implies the unknown in
 * every solution of them; a goal clause with the unfolding in place of its
 * atoms mentions no unknown, and a countermodel of it refutes the problem.
 * What is held, in both directions:
 *   - an unsatisfiable problem whose refutation needs a chain of k facts is
 *     refuted once the unfolding covers k (linear: depth k; doubling, with a
 *     two-atom step: depth d with 2^(d-1) >= k) and not below it -- an
 *     integer counter and a
 *     sequence-producing relation chained by a transitivity law;
 *   - a satisfiable problem is never refuted, at any depth tried, in either
 *     form -- including one whose least solution is cut off by the guards of
 *     the fact and of the step, so that dropping either guard would refute it;
 *   - a goal over an unknown with no fact gets no resolvent, a clause with an
 *     unknown in its pure part is neither a fact, a step nor a goal, and a
 *     step through a second unknown is not unfolded;
 *   - the question asked in a forked copy ([ask_forked], the preprocessor's)
 *     refutes what the in-process one refutes within a generous kill budget,
 *     refutes nothing satisfiable, and refutes nothing when the copy is
 *     killed before it answers;
 *   - the size guard ([max_size]) keeps a refutation whose levels and
 *     resolvent fit, and with a smaller bound gives the unknown no unfolding
 *     or skips the resolvent, asking no question; [size_up_to] is the node
 *     count capped at cap + 1;
 *   - the deciding question's own budget ([ask ~step_ms]) keeps both kinds
 *     of refutation (the validity question itself, the pinned negation)
 *     within a generous bound and cuts each with a 1 ms one;
 *   - the one-point rule of [close_exists] is exact: the closed formula is
 *     equivalent to the explicit existential (asked of Z3);
 *   - the search over the levels that fit ([refute_fitting], the
 *     preprocessor's [refute_by_unfolding.fitting_doubling]): a refutation
 *     that needs a step's second atom unfolded is out of reach of the linear
 *     form at any depth and refuted by the doubling form from depth 3; under a
 *     size bound that the fourth level exceeds, [refute] gives the unknown no
 *     unfolding while [refute_fitting] keeps levels 1 to 3 (a prefix of the
 *     unbounded levels, each within the bound) and refutes at level 3; it
 *     refutes nothing satisfiable, and asks nothing when no level fits;
 *   - the shared form of the levels ([sharing]): with four single-atom steps
 *     each shared level is equivalent to the copied one (asked of Z3, in the
 *     linear and the doubling form) and grows by a constant per level, while
 *     the copied one grows about fourfold; under a bound the copied level 5
 *     exceeds, [Shared_over_size] refutes at depth 5 and not at 4, keeps the
 *     copied levels when they all fit, and refutes no satisfiable twin;
 *   - a question that applies a recursive function under a quantifier is not
 *     read as refuted (the solver's [sat] about it is not a model): a
 *     satisfiable count loop whose goal puts the recursive count under a
 *     universal is not refuted, and its twin with the count ground is; at the
 *     solver boundary the valid unknown-free form is not answered invalid and
 *     its ground twin is; the shape test finds the count under a binder and
 *     not a ground one.
 *
 * Build and run from the repository root with
 *   dune build test/unfold_refute.exe && ./_build/default/test/unfold_refute.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module U = PCSatCommon.UnfoldRefute

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int n = T_int.mk_int (Z.of_int n)
let si = T_int.SInt
let ss = T_seq.SSeq si
let var x s = Term.mk_var (Ident.Tvar x) s
let x = var "x" si
let y = var "y" si
let z = var "z" si
let s1 = var "s1" ss
let s2 = var "s2" ss
let sv = var "s" ss
let app p sorts ts = Atom.mk_pvar_app (Ident.Pvar p) sorts ts
let p t = app "P" [ si ] [ t ]
let r a s b = app "R" [ si; ss; si ] [ a; s; b ]
let q t = app "Q" [ si ] [ t ]

let unknowns =
  Set.Poly.of_list [ Ident.Tvar "P"; Ident.Tvar "R"; Ident.Tvar "Q" ]

(* a clause [phi \/ ps \/ not ns] over the variables it mentions *)
let clause ?(ps = []) ?(ns = []) phi : ClauseOld.t =
  let env =
    Set.Poly.union_list
      (Formula.term_sort_env_of phi
      :: List.map (ps @ ns) ~f:Atom.term_sort_env_of)
  in
  ( Map.of_set_exn (Logic.of_old_sort_env_set env),
    Set.Poly.of_list ps,
    Set.Poly.of_list ns,
    phi )

let ask phi = U.ask ~timeout:(Some 10000) ~id:None phi

let refutes ?(ask = ask) ?max_size ?counter_cap ?(linear = true) ~depth
    clauses =
  match
    U.refute ?max_size ?counter_cap ~linear ~depth ~max_copies:4096
      ~expired:(fun () -> false)
      ~ask unknowns clauses
  with
  | _, Some _ -> true
  | _, None -> false

let n_resolvents ?(linear = true) ~depth clauses =
  fst
    (U.refute ~linear ~depth ~max_copies:4096
       ~expired:(fun () -> false)
       ~ask:(fun _ -> `Unknown "not asked")
       unknowns clauses)

(* P(0); P(x) /\ x < 3 => P(x + 1) ... in the forms below *)
let counter ?(step_guard = Formula.mk_false ()) goal =
  [
    clause ~ps:[ p x ] (Formula.neq x (int 0));
    clause ~ps:[ p (T_int.mk_add x (int 1)) ] ~ns:[ p x ] step_guard;
    clause ~ns:[ p x ] goal;
  ]

(* R(a, [a], a + 1); R(a, s1, b) /\ R(b, s2, c) => R(a, s1 ++ s2, c) *)
let produces goal =
  [
    clause
      ~ps:[ r x (T_seq.mk_unit si x) (T_int.mk_add x (int 1)) ]
      (Formula.mk_false ());
    clause
      ~ps:[ r x (T_seq.mk_concat si s1 s2) z ]
      ~ns:[ r x s1 y; r y s2 z ]
      (Formula.mk_false ());
    clause ~ns:[ r (int 0) sv (int 4) ] goal;
  ]

(* the bounded counter ([counter_cap], [U.counter_depth]): P(0);
   P(x) /\ x < 20 => P(x + 1); the goal P x => x < 20 needs 21 levels, and
   P x => x <= 20 holds *)
let bounded_counter () =
  let unsat = counter ~step_guard:(Formula.geq x (int 20)) (Formula.lt x (int 20)) in
  let sat = counter ~step_guard:(Formula.geq x (int 20)) (Formula.leq x (int 20)) in
  check "bounded counter: not refuted at depth 4 without a cap"
    (not (refutes ~depth:4 unsat));
  check "bounded counter: refuted at depth 4 with cap 30 (counter depth 21)"
    (refutes ~counter_cap:30 ~depth:4 unsat);
  check "bounded counter: not refuted with cap 20 (one level short)"
    (not (refutes ~counter_cap:20 ~depth:4 unsat));
  check "bounded counter: refuted with cap 21"
    (refutes ~counter_cap:21 ~depth:4 unsat);
  check "bounded counter: the satisfiable twin not refuted with cap 30"
    (not (refutes ~counter_cap:30 ~depth:4 sat));
  check "bounded counter: the size bound grows with the depth (bound 400 at depth 4)"
    (refutes ~counter_cap:30 ~max_size:400 ~depth:4 unsat);
  (* an unsigned 8-bit counter, bounded by bvult in the step's guard *)
  let sb = T_bv.SBV (Some 8) in
  let xb = var "xb" sb in
  let bvn n = T_bv.mk_bvnum ~size:(Some 8) (Z.of_int n) in
  let pb t = app "P" [ sb ] [ t ] in
  let ult a b = Formula.mk_atom (T_bv.mk_bvlt ~size:(Some 8) ~signed:(Some false) a b) in
  let bv_counter goal =
    [
      clause ~ps:[ pb xb ] (Formula.neq xb (bvn 0));
      clause ~ps:[ pb (T_bv.mk_bvadd ~size:(Some 8) xb (bvn 1)) ] ~ns:[ pb xb ]
        (Formula.mk_neg (ult xb (bvn 20)));
      clause ~ns:[ pb xb ] goal;
    ]
  in
  check "bit-vector counter: not refuted at depth 4 without a cap"
    (not (refutes ~depth:4 (bv_counter (ult xb (bvn 20)))));
  check "bit-vector counter: refuted with cap 30"
    (refutes ~counter_cap:30 ~depth:4 (bv_counter (ult xb (bvn 20))));
  check "bit-vector counter: the satisfiable twin (x <u 21) not refuted"
    (not (refutes ~counter_cap:30 ~depth:4 (bv_counter (ult xb (bvn 21)))));
  (* what the reader requires: a literal start in every fact, one body atom
     and an increment by one in every step, an upper bound in its guard *)
  let depth_of facts steps = U.counter_depth facts steps in
  let step g = ([ T_int.mk_add x (int 1) ], [ [ x ] ], g) in
  check "counter depth: start 0, guard x < 20 gives 21"
    (Stdlib.( = ) (depth_of [ ([ si ], [ int 0 ], Formula.mk_false ()) ] [ step (Formula.geq x (int 20)) ]) (Some 21));
  check "counter depth: start 5, guard x <= 9 gives 6"
    (Stdlib.( = ) (depth_of [ ([ si ], [ int 5 ], Formula.mk_false ()) ] [ step (Formula.gt x (int 9)) ]) (Some 6));
  check "counter depth: a start fixed by the fact's guard (x = 3) gives 18"
    (Stdlib.( = ) (depth_of [ ([ si ], [ x ], Formula.neq x (int 3)) ] [ step (Formula.geq x (int 20)) ]) (Some 18));
  check "counter depth: a fact with a non-literal start gives none"
    (Option.is_none (depth_of [ ([ si ], [ y ], Formula.mk_false ()) ] [ step (Formula.geq x (int 20)) ]));
  check "counter depth: an unbounded step gives none"
    (Option.is_none (depth_of [ ([ si ], [ int 0 ], Formula.mk_false ()) ] [ step (Formula.mk_false ()) ]));
  check "counter depth: an increment by two gives none"
    (Option.is_none
       (depth_of [ ([ si ], [ int 0 ], Formula.mk_false ()) ]
          [ ([ T_int.mk_add x (int 2) ], [ [ x ] ], Formula.geq x (int 20)) ]));
  check "counter depth: a two-atom step gives none"
    (Option.is_none
       (depth_of [ ([ si ], [ int 0 ], Formula.mk_false ()) ]
          [ ([ T_int.mk_add x (int 1) ], [ [ x ]; [ y ] ], Formula.geq x (int 20)) ]));
  check "counter depth: no step gives none"
    (Option.is_none (depth_of [ ([ si ], [ int 0 ], Formula.mk_false ()) ] []))

(* [refute_fitting]: P(0); P(x) => P(x + 1); P(x) /\ P(y) /\ y = 1 =>
   P(x - 100).  The goal P z => z >= -50 is refuted by z = -100, which needs
   the second atom of the last step at P(1), two levels up: the linear form
   puts only the fact P(0) there and never refutes it, the doubling form does
   from level 3.  Without the counting step, P = {0} and the goal holds. *)
let fitting () =
  let two_atom ~with_succ =
    List.concat
      [
        [ clause ~ps:[ p x ] (Formula.neq x (int 0)) ];
        (if with_succ then
           [ clause ~ps:[ p (T_int.mk_add x (int 1)) ] ~ns:[ p x ] (Formula.mk_false ()) ]
         else []);
        [
          clause
            ~ps:[ p (T_int.mk_sub x (int 100)) ]
            ~ns:[ p x; p y ] (Formula.neq y (int 1));
          clause ~ns:[ p z ] (Formula.geq z (int (-50)));
        ];
      ]
  in
  let unsat = two_atom ~with_succ:true in
  let sat = two_atom ~with_succ:false in
  let fit ?(ask = ask) ?max_size ~depth clauses =
    match
      U.refute_fitting ?max_size ~linear:false ~depth ~max_copies:4096
        ~expired:(fun () -> false)
        ~ask unknowns clauses
    with
    | _, Some (_, phi, _) -> Some phi
    | _, None -> None
  in
  check "two-atom step: not refuted by the linear form at depth 8"
    (not (refutes ~depth:8 unsat));
  check "two-atom step: not refuted by the doubling form at depth 2"
    (not (refutes ~linear:false ~depth:2 unsat));
  check "two-atom step: refuted by the doubling form at depth 3"
    (refutes ~linear:false ~depth:3 unsat);
  (* the sizes of the doubling levels, unbounded *)
  let sizes =
    match
      Map.Poly.data
        (U.levels_with_depth ~linear:false ~depth:5 ~max_copies:4096 unknowns
           unsat)
    with
    | [ (_, ls, _) ] -> List.map ls ~f:(U.size_up_to Int.max_value)
    | _ -> []
  in
  check "two-atom step: five doubling levels, growing" (List.length sizes = 5);
  (* a bound that level 3 and its resolvent fit and level 4 exceeds *)
  let res3 =
    U.resolvents
      (U.unfoldings ~linear:false ~depth:3 ~max_copies:4096 unknowns unsat)
      unknowns unsat
  in
  let bound =
    List.fold res3 ~init:(List.nth_exn sizes 2) ~f:(fun m phi ->
        Int.max m (U.size_up_to Int.max_value phi))
  in
  check "two-atom step: level 4 is over a bound level 3 and its resolvent fit"
    (List.nth_exn sizes 3 > bound);
  check "size bound: refute gives the unknown no unfolding and refutes nothing"
    (not (refutes ~linear:false ~max_size:bound ~depth:12 unsat));
  let kept =
    match
      Map.Poly.data
        (U.levels_with_depth ~max_size:bound ~keep_fitting:true ~linear:false
           ~depth:12 ~max_copies:4096 unknowns unsat)
    with
    | [ (_, ls, d) ] -> Some (List.map ls ~f:(U.size_up_to Int.max_value), d)
    | _ -> None
  in
  check "keep_fitting: levels 1 to 3 kept, each the unbounded level's size"
    (match kept with
    | Some (ks, 3) -> List.equal ( = ) ks (List.take sizes 3)
    | _ -> false);
  check "keep_fitting: without it, no unfolding under the same bound"
    (Map.Poly.is_empty
       (U.levels_with_depth ~max_size:bound ~linear:false ~depth:12
          ~max_copies:4096 unknowns unsat));
  check "refute_fitting: refuted under the bound refute gives up on"
    (Option.is_some (fit ~max_size:bound ~depth:12 unsat));
  check "refute_fitting: the refuted resolvent is within the bound"
    (match fit ~max_size:bound ~depth:12 unsat with
    | Some phi -> U.size_up_to bound phi <= bound
    | None -> false);
  check "refute_fitting: refuted with no bound at depth 3"
    (Option.is_some (fit ~depth:3 unsat));
  check "refute_fitting: not refuted at depth 2 (the derivation needs 3)"
    (Option.is_none (fit ~depth:2 unsat));
  List.iter [ 3; 6; 12 ] ~f:(fun depth ->
      check
        (sprintf "refute_fitting: the satisfiable twin not refuted at depth %d"
           depth)
        (Option.is_none (fit ~max_size:bound ~depth sat)));
  let asked = ref 0 in
  let counting phi =
    incr asked;
    ask phi
  in
  check "refute_fitting: a bound below every level refutes nothing"
    (Option.is_none (fit ~ask:counting ~max_size:5 ~depth:12 unsat));
  check "refute_fitting: ... and asks no question" (!asked = 0);
  (* a bound level 1 fits and no goal resolvent does (a resolvent holds the
     level and the goal's own part, so it is larger): nothing asked *)
  asked := 0;
  let level1 = List.hd_exn sizes in
  check "refute_fitting: a goal over the bound at every level is not asked"
    (Option.is_none (fit ~ask:counting ~max_size:level1 ~depth:12 unsat)
    && !asked = 0)

(* [sharing]: P(0); P(x) /\ x < 20 => P(x + k) for k = 1, 2, 3, 5.  The goal
   P z => z < 20 is refuted by 0, 5, 10, 15, 20, which needs four steps, so
   level 5 and not level 4; every reachable value is at most 24, so the goal
   P z => z <= 24 holds.  With four single-atom steps each copied level is
   about four times the one below, and the shared one grows by a constant. *)
let shared () =
  let steps goal =
    clause ~ps:[ p x ] (Formula.neq x (int 0))
    :: List.map [ 1; 2; 3; 5 ] ~f:(fun k ->
           clause ~ps:[ p (T_int.mk_add x (int k)) ] ~ns:[ p x ]
             (Formula.geq x (int 20)))
    @ [ clause ~ns:[ p z ] goal ]
  in
  let unsat = steps (Formula.lt z (int 20)) in
  let sat = steps (Formula.leq z (int 24)) in
  let levels ?max_size ?(linear = true) ~sharing ~depth clauses =
    match
      Map.Poly.data
        (U.levels_with_depth ?max_size ~sharing ~linear ~depth ~max_copies:4096
           unknowns clauses)
    with
    | [ (xs, ls, _) ] -> Some (xs, ls)
    | _ -> None
  in
  let sizes = List.map ~f:(U.size_up_to Int.max_value) in
  let tree = levels ~sharing:U.Tree ~depth:5 unsat in
  let named = levels ~sharing:U.Shared ~depth:5 unsat in
  (* each shared level equivalent to the copied one, over the same
     parameters *)
  let equivalent (xs, ls) (ys, ms) =
    let ren =
      Map.Poly.of_alist_exn
      @@ List.map2_exn ys xs ~f:(fun (y, _) (x, s) -> (y, Term.mk_var x s))
    in
    List.length ls = List.length ms
    && List.for_all2_exn ls ms ~f:(fun l m ->
           Z3Smt.Z3interface.is_valid ~id:None (get_fenv ())
             (Formula.mk_iff l (Formula.subst ren m)))
  in
  check "shared levels: five levels in both forms"
    (match (tree, named) with
    | Some (_, ls), Some (_, ms) -> List.length ls = 5 && List.length ms = 5
    | _ -> false);
  check "shared levels: each level equivalent to the copied one (Z3)"
    (match (tree, named) with
    | Some t, Some n -> equivalent t n
    | _ -> false);
  let tree_sizes = Option.value_map tree ~default:[] ~f:(fun t -> sizes (snd t)) in
  let named_sizes = Option.value_map named ~default:[] ~f:(fun t -> sizes (snd t)) in
  let diffs l =
    List.map2_exn (List.drop_last_exn l) (List.tl_exn l) ~f:(fun a b -> b - a)
  in
  check "shared levels: from level 2 each level adds the same number of nodes"
    (match diffs (List.tl_exn named_sizes) with
    | d :: ds -> List.for_all ds ~f:(( = ) d)
    | [] -> false);
  check "shared levels: the copied level 5 is over twice the shared one"
    (List.last_exn tree_sizes > 2 * List.last_exn named_sizes);
  (* a bound the shared level 5 and its resolvent fit and the copied level 5
     does not *)
  let bound =
    List.fold
      (U.resolvents
         (Map.Poly.map
            (U.unfoldings_with_depth ~sharing:U.Shared ~linear:true ~depth:5
               ~max_copies:4096 unknowns unsat)
            ~f:(fun (xs, l, _) -> (xs, l)))
         unknowns unsat)
      ~init:(List.last_exn named_sizes)
      ~f:(fun m phi -> Int.max m (U.size_up_to Int.max_value phi))
  in
  check "shared levels: the copied level 5 is over the bound"
    (List.last_exn tree_sizes > bound);
  let refutes_with sharing ~depth clauses =
    match
      U.refute ~max_size:bound ~sharing ~linear:true ~depth ~max_copies:4096
        ~expired:(fun () -> false)
        ~ask unknowns clauses
    with
    | _, Some _ -> true
    | _, None -> false
  in
  check "shared levels: the copied form refutes nothing under the bound"
    (not (refutes_with U.Tree ~depth:5 unsat));
  check "shared levels: Shared_over_size refutes under the bound at depth 5"
    (refutes_with U.Shared_over_size ~depth:5 unsat);
  check "shared levels: Shared_over_size does not refute at depth 4"
    (not (refutes_with U.Shared_over_size ~depth:4 unsat));
  check "shared levels: the satisfiable twin is not refuted at depth 6"
    (not (refutes_with U.Shared_over_size ~depth:6 sat));
  check "shared levels: Shared_over_size keeps the copied levels when they fit"
    (match
       ( levels ~max_size:bound ~sharing:U.Shared_over_size ~depth:2 unsat,
         tree )
     with
    | Some (_, ls), Some (_, ts) ->
        List.take (sizes ts) 2 |> List.for_all ~f:(fun n -> n <= bound)
        && List.equal ( = ) (sizes ls) (List.take (sizes ts) 2)
    | _ -> false);
  (* the doubling form: one single-atom step and one two-atom step, two
     groups of shared positions *)
  let mixed =
    [
      clause ~ps:[ p x ] (Formula.neq x (int 1));
      clause ~ps:[ p (T_int.mk_add x (int 1)) ] ~ns:[ p x ] (Formula.geq x (int 9));
      clause ~ps:[ p (T_int.mk_add x y) ] ~ns:[ p x; p y ] (Formula.geq x (int 9));
      clause ~ns:[ p z ] (Formula.lt z (int 6));
    ]
  in
  check "shared levels, doubling form: each level equivalent to the copied one"
    (match
       ( levels ~linear:false ~sharing:U.Tree ~depth:3 mixed,
         levels ~linear:false ~sharing:U.Shared ~depth:3 mixed )
     with
    | Some t, Some n -> equivalent t n
    | _ -> false)

(* A recursive function under a quantifier in the question.  The count
   [cnt x t a] (how many [i < t] have [a[i] = x]) is a recursive definition,
   and [C x a t c] is its graph by a fact and a step.  The goal says: when every
   [k <= n - 1] is counted at most once and [x <= n - 2], then [c <= 1] --
   valid, at [k := x].  Its resolvent puts [cnt] under the premise's universal
   (with a second universal, [a[y] >= 0], beside it), and Z3 5.1.0 answers the
   negation of that valid resolvent [sat]; the refuter read that as a
   countermodel and refuted this satisfiable problem.  Such a question is not
   asked now.  The twin states the count as a ground premise [cnt x t a >= 2]:
   unsatisfiable, and still refuted.  The shape test itself
   ([Z3interface.recursive_function_under_binder]) is checked on its cases. *)
let recursive_under_binder () =
  let arr = T_array.mk_array_sort si si in
  let a = var "a" arr and t = var "t" si and c = var "c" si
  and n = var "n" si and k = var "k" si and yv = var "y" si in
  let cnt_v = Ident.Tvar "cnt" in
  let cnt xt tt at = Term.mk_fvar_app cnt_v [ si; si; arr ] si [ xt; tt; at ] in
  let body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq t (int 0)))
      (int 0)
      (T_int.mk_add
         (cnt x (T_int.mk_sub t (int 1)) a)
         (T_bool.mk_if_then_else
            (T_bool.of_formula
               (Formula.eq (T_array.mk_select si si a (T_int.mk_sub t (int 1))) x))
            (int 1) (int 0)))
  in
  let saved = get_fenv () in
  set_fenv
    (Map.Poly.singleton cnt_v
       ( [ (Ident.Tvar "x", si); (Ident.Tvar "t", si); (Ident.Tvar "a", arr) ],
         si, body, true, Formula.mk_true () ));
  let fenv = get_fenv () in
  let under =
    Formula.forall [ (Ident.Tvar "k", si) ] (Formula.leq (cnt k t a) (int 1))
  in
  check "shape: a recursive count under a universal is found"
    (Z3Smt.Z3interface.recursive_function_under_binder fenv under);
  check "shape: a ground recursive count is not"
    (not (Z3Smt.Z3interface.recursive_function_under_binder fenv
            (Formula.and_of [ Formula.geq (cnt x t a) (int 2);
                              Formula.forall [ (Ident.Tvar "y", si) ]
                                (Formula.geq (T_array.mk_select si si a yv) (int 0)) ])));
  check "shape: nothing is found without a recursive definition"
    (not (Z3Smt.Z3interface.recursive_function_under_binder
            (Map.Poly.map fenv ~f:(fun (ps, s, b, _, prop) -> (ps, s, b, false, prop)))
            under));
  let cc xt at tt ct = app "C" [ si; arr; si; si ] [ xt; at; tt; ct ] in
  let unknowns = Set.Poly.singleton (Ident.Tvar "C") in
  let fact = clause ~ps:[ cc x a (int 0) (int 0) ] (Formula.mk_false ()) in
  let step =
    clause
      ~ps:[ cc x a (T_int.mk_add t (int 1))
              (T_bool.mk_if_then_else
                 (T_bool.of_formula (Formula.eq (T_array.mk_select si si a t) x))
                 (T_int.mk_add c (int 1)) c) ]
      ~ns:[ cc x a t c ] (Formula.lt t (int 0))
  in
  (* goal: C x a t c /\ prem => c <= 1, as [not prem \/ c <= 1] *)
  let goal prem =
    clause ~ns:[ cc x a t c ]
      (Formula.or_of
         [ Formula.mk_neg
             (Formula.and_of
                ([ Formula.leq t (int 3); Formula.geq n (int 1);
                   Formula.leq x (T_int.mk_sub n (int 2));
                   Formula.forall [ (Ident.Tvar "y", si) ]
                     (Formula.geq (T_array.mk_select si si a yv) (int 0)) ]
                @ [ prem ]));
           Formula.leq c (int 1) ])
  in
  let sat_goal =
    goal
      (Formula.forall [ (Ident.Tvar "k", si) ]
         (Formula.or_of
            [ Formula.gt k (T_int.mk_sub n (int 1));
              Formula.leq (cnt k t a) (int 1) ]))
  in
  let unsat_goal = goal (Formula.geq (cnt x t a) (int 2)) in
  let refuted clauses =
    match
      U.refute ~linear:true ~depth:12 ~max_copies:4096
        ~expired:(fun () -> false) ~ask unknowns clauses
    with
    | _, Some _ -> true
    | _, None -> false
  in
  check "recursive count under a universal: the satisfiable loop is not refuted"
    (not (refuted [ fact; step; sat_goal ]));
  check "recursive count under a universal: the ground twin is refuted"
    (refuted [ fact; step; unsat_goal ]);
  (* the same at the solver boundary, which every caller reading [`Invalid]
     as a countermodel goes through (the zero-unknown verdict's sweep did so):
     the unknown-free clause [premises => (the count written out) <= 1] is
     valid and must not be answered [`Invalid]; with the count a ground
     premise instead it is invalid, and is answered so *)
  let r i = T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.eq (T_array.mk_select si si a (int i)) x))
      (int 1) (int 0) in
  let explicit =
    T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq t (int 0))) (int 0)
      (T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq t (int 1))) (r 0)
         (T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq t (int 2)))
            (T_int.mk_add (r 0) (r 1))
            (T_int.mk_add (T_int.mk_add (r 0) (r 1)) (r 2))))
  in
  let unknown_free prem =
    Formula.or_of
      [ Formula.mk_neg
          (Formula.and_of
             [ Formula.leq (int 0) t; Formula.leq t (int 3); Formula.geq n (int 1);
               Formula.leq x (T_int.mk_sub n (int 2));
               Formula.forall [ (Ident.Tvar "y", si) ]
                 (Formula.geq (T_array.mk_select si si a yv) (int 0));
               prem ]);
        Formula.leq explicit (int 1) ]
  in
  let valid_q =
    unknown_free
      (Formula.forall [ (Ident.Tvar "k", si) ]
         (Formula.or_of
            [ Formula.gt k (T_int.mk_sub n (int 1));
              Formula.leq (cnt k t a) (int 1) ]))
  in
  let invalid_q = unknown_free (Formula.geq (cnt x t a) (int 2)) in
  let invalid phi =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~id:None fenv phi
    with
    | `Invalid _ -> true
    | _ -> false
  in
  check "check_valid: a valid clause with a recursive count under a universal is not invalid"
    (not (invalid valid_q));
  check "check_valid: the ground twin is invalid" (invalid invalid_q);
  set_fenv saved

(* Scope-only audit: the background symbol is fixed across fact and goal.
   The input scalar [scope_f] and FVar [scope_f] intentionally inhabit
   distinct old-AST namespaces.  The independent solution is P(t) = f(0)=0;
   its validity is checked without presenting mixed namespaces to Z3. *)
let scope_only () =
  (* The general fixture collector also includes independent function/predicate
     heads. Supply the actual scalar universal domain explicitly here. *)
  let scope_clause ?(vars = []) ?(ps = []) ?(ns = []) phi : ClauseOld.t =
    ( Map.of_set_exn (Logic.of_old_sort_env_set (Set.Poly.of_list vars)),
      Set.Poly.of_list ps, Set.Poly.of_list ns, phi )
  in
  let f = Ident.Tvar "scope_f" in
  let fv = Term.mk_fvar_app f [ si ] si [ int 0 ] in
  let scalar = Term.mk_var f si in
  let fixed = Formula.eq fv (int 0) in
  let fact =
    scope_clause ~vars:[ (f, si) ] ~ps:[ p (int 0) ]
      (Formula.or_of [ Formula.neq scalar (int 0); Formula.mk_neg fixed ])
  in
  let goal = scope_clause ~ns:[ p (int 0) ] fixed in
  check "scope: independent P(t)=f(0)=0 satisfies the original clauses"
    (Z3Smt.Z3interface.is_valid ~id:None (get_fenv ())
       (Formula.and_of
          [ Formula.or_of
              [ Formula.neq (var "oracle_scalar" si) (int 0);
                Formula.mk_neg fixed; fixed ];
            Formula.or_of [ Formula.mk_neg fixed; fixed ] ]));
  check "scope: ordinary background head control is not refuted"
    (not (refutes ~depth:1
            [ scope_clause ~ps:[ p (int 0) ] (Formula.mk_neg fixed); goal ]));
  check "scope: scalar refresh must not make a fresh background function"
    (not (refutes ~depth:1 [ fact; goal ]));
  check "scope: background-dependent invalid goal still refuted"
    (refutes ~depth:1
       [ scope_clause ~ps:[ p (int 0) ] (Formula.mk_neg fixed);
         scope_clause ~ns:[ p (int 0) ] (Formula.eq fv (int 1)) ]);
  check "scope: background-dependent step still refutes at depth two"
    (refutes ~depth:2
       [ scope_clause ~ps:[ p (int 0) ] (Formula.mk_neg fixed);
         scope_clause ~ps:[ p (int 1) ] ~ns:[ p (int 0) ]
           (Formula.mk_neg fixed);
         scope_clause ~ns:[ p (int 1) ] (Formula.mk_neg fixed) ]);
  let constant = Term.mk_fvar_app (Ident.Tvar "scope_constant") [] si [] in
  let constant_zero = Formula.eq constant (int 0) in
  check "scope: nullary background function stays fixed across fact and goal"
    (not (refutes ~depth:1
       [ scope_clause ~ps:[ p (int 0) ] (Formula.mk_neg constant_zero);
         scope_clause ~ns:[ p (int 0) ] constant_zero ]));
  (* Renaming the unknown itself can instead remove its usable unfolding.
     That is a lost refutation, not evidence of unsoundness. *)
  let scalar_p = var "P" si in
  let shadow_fact = scope_clause ~vars:[ (Ident.Tvar "P", si) ] ~ps:[ p scalar_p ] (Formula.neq scalar_p (int 0)) in
  let shadow_goal = scope_clause ~ns:[ p (int 0) ] (Formula.mk_false ()) in
  let _, witness =
    U.refute ~linear:true ~depth:1 ~max_copies:4096
      ~expired:(fun () -> false) ~ask unknowns [ shadow_fact; shadow_goal ]
  in
  check "scope: scalar freshening retains unknown predicate identity"
    (Option.is_some witness);
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then scope_only ();
  bounded_counter ();
  (* the counter: P x => x < 5 is refuted by x = 5, a chain of six facts *)
  let unsat = counter (Formula.lt x (int 5)) in
  check "counter: not refuted at linear depth 5" (not (refutes ~depth:5 unsat));
  check "counter: refuted at linear depth 6" (refutes ~depth:6 unsat);
  (* a one-atom step adds one fact per level in either form *)
  check "counter: doubling form, one-atom step: not refuted at depth 5"
    (not (refutes ~linear:false ~depth:5 unsat));
  check "counter: doubling form, one-atom step: refuted at depth 6"
    (refutes ~linear:false ~depth:6 unsat);
  let sat = counter (Formula.geq x (int 0)) in
  List.iter [ 1; 6; 12 ] ~f:(fun depth ->
      check
        (sprintf "counter: P x => x >= 0 not refuted at depth %d" depth)
        (not (refutes ~depth sat)));
  (* guards: P = {0..3} is the least solution, so P x => x <= 3 holds *)
  let guarded =
    counter ~step_guard:(Formula.geq x (int 3)) (Formula.leq x (int 3))
  in
  check "guarded counter: not refuted at depth 8 (the step guard holds it)"
    (not (refutes ~depth:8 guarded));
  check "guarded counter: not refuted at doubling depth 4"
    (not (refutes ~linear:false ~depth:4 guarded));
  check "guarded counter: refuted with the step guard dropped"
    (refutes ~depth:8 (counter (Formula.leq x (int 3))));
  let fact_guard =
    [
      clause ~ps:[ p x ] (Formula.lt x (int 7));
      clause ~ns:[ p x ] (Formula.geq x (int 7));
    ]
  in
  check "fact guard: P x for x >= 7 only, so P x => x >= 7 not refuted"
    (not (refutes ~depth:3 fact_guard));
  (* the producing relation: R(0, s, 4) => s[3] <> 3 is refuted by
     s = [0; 1; 2; 3], four facts chained by the law *)
  let unsat = produces (Formula.neq (T_seq.mk_nth si sv (int 3)) (int 3)) in
  check "produces: not refuted at linear depth 3" (not (refutes ~depth:3 unsat));
  check "produces: refuted at linear depth 4" (refutes ~depth:4 unsat);
  check "produces: not refuted at doubling depth 2 (2 < 4)"
    (not (refutes ~linear:false ~depth:2 unsat));
  check "produces: refuted at doubling depth 3 (4 >= 4)"
    (refutes ~linear:false ~depth:3 unsat);
  (* the question asked in a forked copy ([ask_forked], what the
     preprocessor asks): the same refutation within a generous kill budget,
     none when the copy is killed before it can answer *)
  let forked ms phi = U.ask_forked ~ms ~id:None phi in
  check "produces, forked copy: refuted at linear depth 4"
    (refutes ~ask:(forked 60000) ~depth:4 unsat);
  check "produces, forked copy: not refuted at linear depth 3"
    (not (refutes ~ask:(forked 60000) ~depth:3 unsat));
  check "produces, forked copy killed after 1 ms: not refuted at depth 4"
    (not (refutes ~ask:(forked 1) ~depth:4 unsat));
  (* the size guard ([max_size]): a bound above every level and resolvent
     keeps the refutation, one below them asks no question at all *)
  let asked = ref 0 in
  let counting phi =
    incr asked;
    ask phi
  in
  let resolvent_size =
    let unf =
      U.unfoldings ~linear:true ~depth:4 ~max_copies:4096 unknowns unsat
    in
    List.fold (U.resolvents unf unknowns unsat) ~init:0 ~f:(fun m phi ->
        Int.max m (U.size_up_to Int.max_value phi))
  in
  check "size guard: a bound at the largest resolvent's size still refutes"
    (refutes ~ask:counting ~max_size:resolvent_size ~depth:4 unsat);
  asked := 0;
  check "size guard: a bound below every level refutes nothing"
    (not (refutes ~ask:counting ~max_size:5 ~depth:4 unsat));
  check "size guard: ... and asks no question" (!asked = 0);
  check "size guard: a bound below the level gives the unknown no unfolding"
    (Map.Poly.is_empty
       (U.unfoldings ~max_size:5 ~linear:true ~depth:4 ~max_copies:4096
          unknowns unsat));
  asked := 0;
  check "size guard: a bound one below the largest resolvent asks it nothing"
    (not
       (refutes ~ask:counting ~max_size:(resolvent_size - 1) ~depth:4 unsat)
    && !asked = 0);
  (* [size_up_to] is [min n (cap + 1)] for every cap *)
  let n = U.size_up_to Int.max_value (U.close_exists [] [] []) in
  check "size_up_to: true is one node" (n = 1);
  let phi =
    Formula.and_of
      [ Formula.eq x (int 1); Formula.lt y (T_int.mk_add x (int 2)) ]
  in
  let n = U.size_up_to Int.max_value phi in
  check "size_up_to: x = 1 /\\ y < x + 2 has 9 nodes" (n = 9);
  check "size_up_to: capped at cap + 1 below, exact above"
    (List.for_all (List.range 0 12) ~f:(fun cap ->
         U.size_up_to cap phi = Int.min n (cap + 1)));
  let sat = produces (Formula.eq (T_seq.mk_len si sv) (int 4)) in
  check "produces, forked copy: R(0, s, 4) => len s = 4 not refuted"
    (not (refutes ~ask:(forked 60000) ~depth:6 sat));
  check "produces: R(0, s, 4) => len s = 4 not refuted at linear depth 6"
    (not (refutes ~depth:6 sat));
  check "produces: R(0, s, 4) => len s = 4 not refuted at doubling depth 3"
    (not (refutes ~linear:false ~depth:3 sat));
  (* the deciding question's own budget ([ask ~step_ms], the preprocessor's
     [refute_by_unfolding.step_ms]): the counter's resolvent has no free
     sequence and is decided by the validity question itself, the producing
     relation's by the negation pinned at guessed lengths; each refutation
     survives a generous step budget and is lost to a 1 ms one, which cuts
     the deciding question and not the copy around it *)
  let counter_unsat = counter (Formula.lt x (int 5)) in
  let produces_unsat =
    produces (Formula.neq (T_seq.mk_nth si sv (int 3)) (int 3))
  in
  let stepped step_ms phi = U.ask_forked ~step_ms ~ms:60000 ~id:None phi in
  check "step budget 10 s: the counter (native question) is still refuted"
    (refutes ~ask:(stepped 10000) ~depth:6 counter_unsat);
  check "step budget 1 ms: the counter's native question is cut"
    (not (refutes ~ask:(stepped 1) ~depth:6 counter_unsat));
  check "step budget 10 s: the producing relation (pinned) is still refuted"
    (refutes ~ask:(stepped 10000) ~depth:4 produces_unsat);
  check "step budget 1 ms: the producing relation's pinned question is cut"
    (not (refutes ~ask:(stepped 1) ~depth:4 produces_unsat));
  (* the relaxation's own budget ([ask ~guess_ms], the preprocessor's
     [refute_by_unfolding.guess_ms]): the producing relation's lengths come
     from the relaxation, so its refutation survives a generous guess budget
     and is lost to a 1 ms one; the counter's resolvent has no free sequence,
     no relaxation, and is refuted under a 1 ms guess budget as without one *)
  let guessed guess_ms phi =
    U.ask_forked ~guess_ms ~step_ms:10000 ~ms:60000 ~id:None phi
  in
  check "guess budget 10 s: the producing relation is still refuted"
    (refutes ~ask:(guessed 10000) ~depth:4 produces_unsat);
  check "guess budget 1 ms: the producing relation's relaxation is cut"
    (not (refutes ~ask:(guessed 1) ~depth:4 produces_unsat));
  check "guess budget 1 ms: the counter (no relaxation) is still refuted"
    (refutes ~ask:(guessed 1) ~depth:6 counter_unsat);
  check "guess budget 10 s: R(0, s, 4) => len s = 4 is not refuted"
    (not (refutes ~ask:(guessed 10000) ~depth:6 sat));
  check "step budget, in process: the counter is refuted with a model-less answer"
    (match
       U.refute ~linear:true ~depth:6 ~max_copies:4096
         ~expired:(fun () -> false)
         ~ask:(U.ask ~step_ms:10000 ~timeout:None ~id:None)
         unknowns counter_unsat
     with
    | _, Some _ -> true
    | _, None -> false);
  (* classification *)
  check "a goal over an unknown without a fact gets no resolvent"
    (n_resolvents ~depth:3 [ clause ~ns:[ q x ] (Formula.mk_false ()) ] = 0);
  check "a clause with an unknown in its pure part is no fact"
    (n_resolvents ~depth:3
       [
         clause ~ps:[ q x ] (Formula.mk_atom (p x));
         clause ~ns:[ q x ] (Formula.mk_false ());
       ]
    = 0);
  check "a step through a second unknown is not unfolded"
    (not
       (refutes ~depth:6
          [
            clause ~ps:[ p x ] (Formula.neq x (int 0));
            clause
              ~ps:[ p (T_int.mk_add x (int 1)) ]
              ~ns:[ p x; q x ]
              (Formula.mk_false ());
            clause ~ns:[ p x ] (Formula.lt x (int 1));
          ]));
  (* the one-point rule: exists y. y = x + 1 /\ y > 3  <=>  x + 1 > 3 *)
  let closed =
    U.close_exists
      [ (Ident.Tvar "x", si) ]
      [ Formula.eq y (T_int.mk_add x (int 1)); Formula.gt y (int 3) ]
      []
  in
  let explicit =
    Formula.exists
      [ (Ident.Tvar "y", si) ]
      (Formula.and_of
         [ Formula.eq y (T_int.mk_add x (int 1)); Formula.gt y (int 3) ])
  in
  check "close_exists: the one-point rule removed the bound variable"
    (not (Set.mem (Formula.tvs_of closed) (Ident.Tvar "y")));
  check "close_exists: equivalent to the explicit existential"
    (Z3Smt.Z3interface.is_valid ~id:None (get_fenv ())
       (Formula.mk_iff closed explicit));
  fitting ();
  shared ();
  recursive_under_binder ();
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
