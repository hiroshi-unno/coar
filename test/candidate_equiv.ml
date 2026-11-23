(* Does [CandidateEquiv.alpha_equal] identify exactly the terms that differ by a
 * consistent renaming of bound variables, so that the synthesizer's
 * non-progress test ([non_progress_up_to_bound_names]) sees a quantified
 * candidate proposed twice as the same candidate?
 *
 * Checked:
 *   - two read-backs of one quantified candidate, differing only in the name of
 *     the quantified index (and of the lambda parameters), are equal, while the
 *     comparison the switch refines (outer lambda parameters renamed, then
 *     structural equality) calls them different;
 *   - capture, a different free variable, a swapped nesting order, another
 *     quantifier, another binder sort and a let whose definition mentions the
 *     variable it binds are told apart or kept equal as their meaning says;
 *   - on random terms: a random consistent renaming of every binder is equal to
 *     the original, the refined comparison holds wherever the old one does, and
 *     replacing one free variable or one constant is not equal;
 *   - [same_candidates] on maps.
 * No solver runs.
 *
 * Build and run with
 *   dune build test/candidate_equiv.exe && ./_build/default/test/candidate_equiv.exe *)

open Core
open Ast
open Ast.Logic
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let v s = Ident.Tvar s
let var s = Term.mk_var (v s)
let int n = IntTerm.mk_int (Z.of_int n)
let geq a b = ExtTerm.geq_of a b
let forall x body = Term.mk_bind Forall (v x) IntTerm.SInt body
let exists x body = Term.mk_bind Exists (v x) IntTerm.SInt body
let lam xs body = Term.mk_lambda (List.map xs ~f:(fun x -> (v x, IntTerm.SInt))) body
let ae = CandidateEquiv.alpha_equal

(* the comparison [non_progress_up_to_bound_names] refines *)
let old_equal t1 t2 =
  let normalize term =
    let senv, term = ExtTerm.let_lam term in
    let senv' =
      List.mapi senv ~f:(fun i (_, s) -> (Ident.Tvar (sprintf "x%d" (i + 1)), s))
    in
    ExtTerm.mk_lambda senv'
    @@ ExtTerm.rename
         (Map.Poly.of_alist_exn
         @@ List.map2_exn senv senv' ~f:(fun (x, _) (y, _) -> (x, y)))
         term
  in
  Stdlib.(normalize t1 = normalize t2)

let () =
  (* the read-back shape seen on a looping run:
     lambda x1 x2. forall t. t >= 0 \/ (x2 >= 0 /\ t >= 0) *)
  let cand t x1 x2 =
    lam [ x1; x2 ]
      (forall t
         (BoolTerm.or_of
            [
              geq (var t) (int 0);
              BoolTerm.and_of [ geq (var x2) (int 0); geq (var t) (int 0) ];
            ]))
  in
  let c1 = cand "#tvar14791" "x1" "x2" and c2 = cand "#tvar14861" "x1" "x2" in
  check "two read-backs differing in the quantified index are equal" (ae c1 c2);
  check "the old comparison calls them different (the defect)"
    (not (old_equal c1 c2));
  let c3 = cand "#tvar1" "a" "b" in
  check "lambda parameters and index renamed together: equal" (ae c1 c3);
  check "the old comparison holds where only lambda parameters differ"
    (old_equal (cand "t" "x1" "x2") (cand "t" "a" "b"));
  check "... and so does the refined one"
    (ae (cand "t" "x1" "x2") (cand "t" "a" "b"));
  (* capture *)
  check "forall x. x >= y is not forall y. y >= y"
    (not (ae (forall "x" (geq (var "x") (var "y"))) (forall "y" (geq (var "y") (var "y")))));
  check "different free variables differ"
    (not (ae (forall "x" (geq (var "x") (var "z"))) (forall "x" (geq (var "x") (var "w")))));
  check "nesting renamed consistently: equal"
    (ae
       (forall "x" (forall "y" (geq (var "x") (var "y"))))
       (forall "y" (forall "x" (geq (var "y") (var "x")))));
  check "nesting swapped: different"
    (not
       (ae
          (forall "x" (forall "y" (geq (var "x") (var "y"))))
          (forall "a" (forall "b" (geq (var "b") (var "a"))))));
  check "shadowing: forall x. forall x. x >= 0 equals forall a. forall b. b >= 0"
    (ae
       (forall "x" (forall "x" (geq (var "x") (int 0))))
       (forall "a" (forall "b" (geq (var "b") (int 0)))));
  check "shadowing: ... and not forall a. forall b. a >= 0"
    (not
       (ae
          (forall "x" (forall "x" (geq (var "x") (int 0))))
          (forall "a" (forall "b" (geq (var "a") (int 0))))));
  check "forall differs from exists"
    (not (ae (forall "x" (geq (var "x") (int 0))) (exists "x" (geq (var "x") (int 0)))));
  check "a binder of another sort differs"
    (not
       (ae
          (forall "x" (BoolTerm.mk_bool true))
          (Term.mk_bind Forall (v "x") RealTerm.SReal (BoolTerm.mk_bool true))));
  check "different constants differ"
    (not (ae (forall "x" (geq (var "x") (int 0))) (forall "x" (geq (var "x") (int 1)))));
  (* let: the definition is outside the binder's scope *)
  let lt x d body = Term.mk_let (v x) IntTerm.SInt d body in
  check "let x = x in x >= x equals let y = x in y >= y"
    (ae
       (lt "x" (var "x") (geq (var "x") (var "x")))
       (lt "y" (var "x") (geq (var "y") (var "y"))));
  check "let x = x in x >= x differs from let y = y in y >= y"
    (not
       (ae
          (lt "x" (var "x") (geq (var "x") (var "x")))
          (lt "y" (var "y") (geq (var "y") (var "y")))));
  check "let y = 1 in y >= x differs from let x = 1 in x >= x"
    (not
       (ae
          (lt "y" (int 1) (geq (var "y") (var "x")))
          (lt "x" (int 1) (geq (var "x") (var "x")))));
  (* maps *)
  let m l = Map.Poly.of_alist_exn (List.map l ~f:(fun (p, t) -> (v p, (IntTerm.SInt, t)))) in
  check "same_candidates: renamed indices"
    (CandidateEquiv.same_candidates (m [ ("I", c1) ]) (m [ ("I", c2) ]));
  check "same_candidates: another predicate"
    (not (CandidateEquiv.same_candidates (m [ ("I", c1) ]) (m [ ("J", c1) ])));
  check "same_candidates: another definition"
    (not
       (CandidateEquiv.same_candidates
          (m [ ("I", c1) ])
          (m [ ("I", lam [ "x1"; "x2" ] (forall "t" (geq (var "t") (var "x1")))) ])))

(* random terms over two free variables, small constants, >=, and/or and
   int-sorted foralls/exists/lets; [rename_bound] renames every binder to a
   fresh name, consistently *)
let () =
  let rnd = Random.State.make [| 20261011 |] in
  let fresh =
    let k = ref 0 in
    fun () ->
      incr k;
      sprintf "r%d" !k
  in
  let gen_int bound =
    match Random.State.int rnd 3 with
    | 0 when not (List.is_empty bound) -> var (List.random_element_exn ~random_state:rnd bound)
    | 1 -> var (if Random.State.bool rnd then "f1" else "f2")
    | _ -> int (Random.State.int rnd 3)
  in
  let rec gen_bool bound depth =
    if depth > 4 then geq (gen_int bound) (gen_int bound)
    else
      match Random.State.int rnd 6 with
      | 0 ->
          let x = sprintf "b%d" (Random.State.int rnd 3) in
          forall x (gen_bool (x :: bound) (depth + 1))
      | 1 ->
          let x = sprintf "b%d" (Random.State.int rnd 3) in
          exists x (gen_bool (x :: bound) (depth + 1))
      | 2 ->
          let x = sprintf "b%d" (Random.State.int rnd 3) in
          Term.mk_let (v x) IntTerm.SInt (gen_int bound)
            (gen_bool (x :: bound) (depth + 1))
      | 3 -> BoolTerm.and_of [ gen_bool bound (depth + 1); gen_bool bound (depth + 1) ]
      | 4 -> BoolTerm.or_of [ gen_bool bound (depth + 1); gen_bool bound (depth + 1) ]
      | _ -> geq (gen_int bound) (gen_int bound)
  in
  let rec rename_bound env t =
    match t with
    | Var (x, i) -> (
        match Map.Poly.find env x with Some y -> Var (y, i) | None -> t)
    | Con _ -> t
    | App (a, b, i) -> App (rename_bound env a, rename_bound env b, i)
    | Bin (b, x, s, body, i) ->
        let y = v (fresh ()) in
        Bin (b, y, s, rename_bound (Map.Poly.set env ~key:x ~data:y) body, i)
    | Let (x, s, d, body, i) ->
        let y = v (fresh ()) in
        Let
          ( y,
            s,
            rename_bound env d,
            rename_bound (Map.Poly.set env ~key:x ~data:y) body,
            i )
    | TyApp (a, s, i) -> TyApp (rename_bound env a, s, i)
    | TyLam (sv, a, i) -> TyLam (sv, rename_bound env a, i)
  in
  (* replace the first free occurrence of f1 by f3, if any *)
  let rec perturb bound t =
    match t with
    | Var (Ident.Tvar "f1", i) when not (Set.mem bound "f1") -> Some (Var (v "f3", i))
    | Var _ | Con _ -> None
    | App (a, b, i) -> (
        match perturb bound a with
        | Some a' -> Some (App (a', b, i))
        | None -> Option.map (perturb bound b) ~f:(fun b' -> App (a, b', i)))
    | Bin (bd, Ident.Tvar x, s, body, i) ->
        Option.map (perturb (Set.add bound x) body) ~f:(fun b' -> Bin (bd, v x, s, b', i))
    | Let (Ident.Tvar x, s, d, body, i) -> (
        match perturb bound d with
        | Some d' -> Some (Let (v x, s, d', body, i))
        | None ->
            Option.map (perturb (Set.add bound x) body) ~f:(fun b' -> Let (v x, s, d, b', i)))
    | TyApp _ | TyLam _ -> None
  in
  let n = 2000 in
  let renamed_eq = ref 0 and old_implies = ref 0 and perturbed = ref 0 and perturbed_ne = ref 0 in
  for _ = 1 to n do
    let t = lam [ "p1"; "p2" ] (gen_bool [ "p1"; "p2" ] 0) in
    let t' = rename_bound Map.Poly.empty t in
    if ae t t' && ae t' t && ae t t then incr renamed_eq;
    (* old => new, over the pair (t, t') and (t, t) *)
    if (not (old_equal t t')) || ae t t' then incr old_implies;
    match perturb (Set.Poly.empty) t with
    | Some u ->
        incr perturbed;
        if not (ae t u) then incr perturbed_ne
    | None -> ()
  done;
  check (sprintf "random: a consistent renaming of every binder is equal (%d/%d)" !renamed_eq n)
    (!renamed_eq = n);
  check (sprintf "random: the old comparison implies the refined one (%d/%d)" !old_implies n)
    (!old_implies = n);
  check
    (sprintf "random: a changed free variable is not equal (%d/%d)" !perturbed_ne !perturbed)
    (!perturbed > 100 && !perturbed_ne = !perturbed)

let () =
  printf "candidate_equiv: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
