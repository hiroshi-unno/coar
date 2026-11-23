(* Does the resolver open a derived example's value only where the derivation holds for every value?
 *
 * A resolution-derived example is [cond => (+-)P(t[sub])], [sub] one model of the derivation's
 * premise.  With [keep_example_params] the resolver replaces some model values by parameters, so
 * the example claims the atom at EVERY value of the parameter.  That is justified only when the
 * premise holds for every value.  The shape that went wrong: the resolved atom is [P(c)], the
 * resolution unifies [c] with a clause term [w - 1] (compound), the matching condition is over the
 * clause's variables only ([w = 1]), and the model gives [c = 0].  The matching condition does not
 * mention [c] at all, so any test reading it alone finds [c] unconstrained, and the negative
 * example [not P(c)] for all [c] is produced from a derivation that concluded [not P(0)] only.
 *
 * What is held:
 *   - the hazard: with the matching condition alone as the premise, the class {c} is opened;
 *   - the repair: with the premise including the unification link [c = w - 1], {c} is kept;
 *   - a justified opening still happens: when [c] is unified with a clause variable [w] that is
 *     tied only to a parent's parameter [z], the class {c, w, z} is opened as one parameter and
 *     the premise under it is [true];
 *   - the link builder omits a parameter bound to itself and one [theta] does not bind;
 *   - the version of this step on the development line (drop every atom variable the SUBSTITUTED
 *     condition does not mention; copied below) opens [c] in the failing shape, and the premise
 *     is false at another value of [c]: a wrong generalisation.
 *
 * Build and run with
 *   dune build test/keep_open_params.exe && ./_build/default/test/keep_open_params.exe *)

open Core
open Ast
open Ast.LogicOld
open Resolution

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
let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let tv s = Ident.Tvar s
let atm = Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ v "c" ]
let open_vars = Set.Poly.of_list [ tv "c" ]

let opened sub' x =
  match Map.Poly.find sub' (tv x) with Some t -> Term.is_var t | None -> false

(* the version on the development line, verbatim in its logic *)
let original_keep_open_params ~sub ~cond atm =
  let open_vars = Set.Poly.map ~f:fst @@ Atom.term_sort_env_of atm in
  if Set.is_empty open_vars then (sub, cond)
  else
    let determined = Formula.tvs_of cond in
    let undetermined = Set.diff open_vars determined in
    (Map.Poly.filter_keys sub ~f:(Fn.non (Set.mem undetermined)), cond)

let () =
  (* failing shape: theta(c) = w - 1, matching condition w = 1, model w = 1, c = 0 *)
  let theta = Map.Poly.singleton (tv "c") (T_int.mk_sub (v "w") (int 1)) in
  let matching = Formula.eq (v "w") (int 1) in
  let sub = Map.Poly.of_alist_exn [ (tv "w", int 1); (tv "c", int 0) ] in
  let link = KeepOpenParams.link_of ~params:open_vars theta in
  let premise = Formula.and_of [ matching; link ] in
  check "the model satisfies the premise" (KeepOpenParams.holds premise sub);
  let wip = KeepOpenParams.open_classes ~open_vars ~premise:matching sub in
  check "hazard: matching condition alone opens {c}" (opened wip "c");
  let fixed = KeepOpenParams.open_classes ~open_vars ~premise sub in
  check "repair: with the unification link {c} is kept" (phys_equal fixed sub);
  check "the premise is false at c = 5"
    (not
       (KeepOpenParams.holds premise (Map.Poly.set sub ~key:(tv "c") ~data:(int 5))));
  (* the development line's version *)
  let cond = Evaluator.simplify (Formula.subst sub premise) in
  let sub_orig, _ = original_keep_open_params ~sub ~cond atm in
  check "original: the substituted condition mentions nothing"
    (Set.is_empty (Formula.tvs_of cond));
  check "original: c is dropped from the substitution (opened)"
    (not (Map.Poly.mem sub_orig (tv "c")));
  check "original: so the example P(c) stands for c = 5, where the premise fails"
    (Stdlib.( = ) (Atom.str_of (Atom.subst sub_orig atm)) (Atom.str_of atm))

let () =
  (* justified shape: theta(c) = w, matching condition u = 3 /\ w = z (z a parent's parameter);
     model u = 3, w = z = c = 0 *)
  let theta = Map.Poly.singleton (tv "c") (v "w") in
  let matching = Formula.and_of [ Formula.eq (v "u") (int 3); Formula.eq (v "w") (v "z") ] in
  let sub =
    Map.Poly.of_alist_exn
      [ (tv "u", int 3); (tv "w", int 0); (tv "z", int 0); (tv "c", int 0) ]
  in
  let premise = Formula.and_of [ matching; KeepOpenParams.link_of ~params:open_vars theta ] in
  let sub' = KeepOpenParams.open_classes ~open_vars ~premise sub in
  check "justified: {c, w, z} opened" (opened sub' "c" && opened sub' "w" && opened sub' "z");
  check "justified: one parameter for the class"
    (Stdlib.( = ) (Map.Poly.find_exn sub' (tv "c")) (Map.Poly.find_exn sub' (tv "z")));
  check "justified: u keeps its value" (Stdlib.( = ) (Map.Poly.find_exn sub' (tv "u")) (int 3));
  check "justified: the premise holds for every value" (KeepOpenParams.holds premise sub')

let () =
  let theta =
    Map.Poly.of_alist_exn [ (tv "c", v "c"); (tv "d", int 0) ]
  in
  let link = KeepOpenParams.link_of ~params:(Set.Poly.of_list [ tv "c"; tv "d"; tv "e" ]) theta in
  check "link: only d = 0" (Stdlib.( = ) (Formula.str_of link) (Formula.str_of (Formula.eq (v "d") (int 0))))

let () =
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
