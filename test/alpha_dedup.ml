(* Does the predicate eliminator's dropping of alpha-equivalent disjuncts keep its contract?
 *
 * [PvarEliminator.AlphaDedup.disjuncts phi] drops every disjunct of [phi] that is the same
 * formula as an earlier one once the binders of each are renamed in traversal order by a
 * counter of its own; free variables are compared as they are.  The result must be
 *   - equivalent to [phi] (asked of Z3: the biconditional of the two is valid);
 *   - [phi] itself (physically) when nothing is dropped, when [phi] has one disjunct, or when a
 *     disjunct has a variable spelled like the comparison's names;
 *   - free of no disjunct that has no alpha-twin before it: a copy differing in a free variable,
 *     in its body, or only up to a reordering of a block that is not a renaming, is kept.
 * A randomised part builds disjunctions of random quantified and quantifier-free disjuncts with
 * renamed copies of random ones inserted, and checks equivalence, that exactly the inserted
 * copies are dropped, and that the kept disjuncts are the originals in order.  The switch that
 * makes the eliminator apply it ([AlphaDedup.enabled]) is off until a configuration sets it.
 *
 * Build and run with
 *   dune build test/alpha_dedup.exe && ./_build/default/test/alpha_dedup.exe *)

open Core
open Ast
open Ast.LogicOld
module AD = Preprocessing.PvarEliminator.AlphaDedup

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
let tv s = Ident.Tvar s
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let geq a b = Formula.mk_atom (T_int.mk_geq a b)

(* forall q. q < x \/ q >= c, with binder [q] and free [x] *)
let law q x c =
  Formula.mk_forall [ (tv q, int_s) ] (Formula.or_of [ lt (v q) (v x); geq (v q) (num c) ])

(* forall a b. exists c. a < c /\ c < b \/ b <= a *)
let nested a b c =
  Formula.mk_forall
    [ (tv a, int_s); (tv b, int_s) ]
    (Formula.or_of
       [
         Formula.mk_exists [ (tv c, int_s) ]
           (Formula.and_of [ lt (v a) (v c); lt (v c) (v b) ]);
         geq (v a) (v b);
       ])

let equivalent phi phi' =
  match
    Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) (Formula.mk_iff phi phi')
  with
  | b -> b
  | exception _ -> false

let ndisj phi = List.length (Formula.disjuncts_list_of phi)

let case name ~dropped lits =
  let phi = Formula.or_of lits in
  let phi' = AD.disjuncts phi in
  check (name ^ ": dropped count") (ndisj phi - ndisj phi' = dropped);
  if dropped = 0 then check (name ^ ": unchanged physically") (phys_equal phi phi')
  else check (name ^ ": equivalent (Z3)") (equivalent phi phi')

let check_boolean_alias_scope () =
  let alias s = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar s) [] []) in
  let law name rhs = Formula.mk_forall [Ident.Tvar name,T_bool.SBool]
      (Formula.mk_iff (alias name) (alias rhs)) in
  let invalid = law "bound_b" "#adb1" in
  let valid = law "bound_c" "bound_c" in
  let original = Formula.mk_or invalid valid in
  let result = AD.disjuncts original in
  check "Boolean alias scope: reserved free name declines alpha dedup" (phys_equal original result);
  check "Boolean alias scope: both semantically different disjuncts retained"
    (ndisj result = 2);
  check "Boolean alias scope: result remains equivalent" (equivalent original result)

let () =
  check_boolean_alias_scope ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--boolean-scope-only") then (
    printf "%d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  check "the eliminator's flag is off until a configuration sets it" (not !AD.enabled);
  case "a renamed copy of a law" ~dropped:1
    [ law "q" "x" 3; lt (v "x") (num 0); law "r" "x" 3 ];
  case "three copies" ~dropped:2 [ law "q" "x" 3; law "r" "x" 3; law "s" "x" 3 ];
  case "a copy at another free variable is kept" ~dropped:0
    [ law "q" "x" 3; law "r" "y" 3 ];
  case "a copy with another body is kept" ~dropped:0 [ law "q" "x" 3; law "r" "x" 4 ];
  case "nested binders renamed" ~dropped:1
    [ nested "a" "b" "c"; geq (v "x") (num 1); nested "d" "e" "f" ];
  (* the same body under a block that lists its variables in the other order: equivalent, but
     not a renaming in traversal order, so kept (the comparison is sound, not complete) *)
  case "a block listed in the other order is kept" ~dropped:0
    [
      nested "a" "b" "c";
      (match nested "a" "b" "c" with
      | Formula.Bind (b, senv, body, info) -> Formula.mk_bind ~info b (List.rev senv) body
      | phi -> phi);
    ];
  case "binders swapped by name are a renaming" ~dropped:1
    [ nested "a" "b" "c"; nested "b" "a" "c" ];
  case "a quantifier-free duplicate" ~dropped:1
    [ lt (v "x") (num 0); geq (v "x") (num 5); lt (v "x") (num 0) ];
  case "one disjunct" ~dropped:0 [ law "q" "x" 3 ];
  case "a variable spelled like ours" ~dropped:0
    [ law "q" (AD.prefix ^ "1") 3; law "r" (AD.prefix ^ "1") 3 ];
  (* random: originals over a few free variables, renamed copies inserted after their
     original *)
  let rng = Random.State.make [| 20261012 |] in
  let fresh = ref 0 in
  let name () =
    incr fresh;
    sprintf "b%d" !fresh
  in
  let free () = List.nth_exn [ "x"; "y"; "z" ] (Random.State.int rng 3) in
  let rand_orig () =
    match Random.State.int rng 3 with
    | 0 -> `Law (free (), Random.State.int rng 4)
    | 1 -> `Nested
    | _ -> `Qf (free (), Random.State.int rng 4)
  in
  let build = function
    | `Law (x, c) -> law (name ()) x c
    | `Nested -> nested (name ()) (name ()) (name ())
    | `Qf (x, c) -> lt (v x) (num c)
  in
  let all_ok = ref true and all_equiv = ref true in
  for _ = 1 to 60 do
    let origs =
      List.dedup_and_sort ~compare:Stdlib.compare
        (List.init (1 + Random.State.int rng 4) ~f:(fun _ -> rand_orig ()))
    in
    let lits, copies =
      List.fold origs ~init:([], 0) ~f:(fun (acc, n) o ->
          let k = Random.State.int rng 3 in
          let first = build o in
          let cps = List.init k ~f:(fun _ -> build o) in
          (acc @ (first :: cps), n + k))
    in
    let phi = Formula.or_of lits in
    let phi' = AD.disjuncts phi in
    if ndisj phi - ndisj phi' <> copies || ndisj phi' <> List.length origs then
      all_ok := false;
    if copies > 0 && not (equivalent phi phi') then all_equiv := false
  done;
  check "random: exactly the inserted copies dropped" !all_ok;
  check "random: every result equivalent (Z3)" !all_equiv;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
