(* Is the Houdini pre-pass's question built with [houdini.questions.linear_subst] the
   one it builds without it, up to the names of bound variables?

   Without the switch a question is
     [Term.subst sub (BoolTerm.or_of (phi :: head :: rest))];
   with it, [phi] and each disjunct of [rest] are substituted once with
   [Term.subst_rename_on_capture sub], the head per atom, and the question is
   assembled by [BoolTerm.or_of_parts].  Checked by alpha-equivalence, on the
   shape the pre-pass gives it: a candidate map from each unknown to a lambda
   over a conjunction of atoms (some with quantifiers, one the constant
   [true] of an unknown with no candidate), a clause whose pure part binds a
   variable that a candidate body also binds, a pure part that is the
   constant [false] (dropped by [or_of]), a body atom whose candidate is
   [true] (which stops [or_of]'s substituted result nowhere, since the stop is
   decided on the unsubstituted disjuncts), an empty [rest], and several atoms
   asked against one shared [phi] and [rest].  Then [or_of_parts] with the
   identity is [or_of] itself, structurally.  And, for
   [houdini.questions.shared_conversion]: each question's first-order formula
   assembled by [BoolTerm.fold_or_of_parts] from parts converted one by one
   is the conversion of the whole question, structurally, and so is its
   simplification. *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let int = IntTerm.SInt
let v name = Term.mk_var (Ident.Tvar name)
let tv name = Ident.Tvar name

(* alpha-equivalence: bound names may differ, free names may not *)
let rec alpha env t1 t2 =
  match (t1, t2) with
  | Var (x, _), Var (y, _) -> (
      match List.Assoc.find env ~equal:Ident.tvar_equal x with
      | Some y' -> Ident.tvar_equal y y'
      | None ->
          (not (List.exists env ~f:(fun (_, y') -> Ident.tvar_equal y y')))
          && Ident.tvar_equal x y)
  | Con (s1, _), Con (s2, _) -> Stdlib.( = ) s1 s2
  | App (a1, b1, _), App (a2, b2, _) -> alpha env a1 a2 && alpha env b1 b2
  | Bin (k1, x, s1, b1, _), Bin (k2, y, s2, b2, _) ->
      Stdlib.( = ) k1 k2 && Stdlib.( = ) s1 s2 && alpha ((x, y) :: env) b1 b2
  | Let (x, s1, a1, b1, _), Let (y, s2, a2, b2, _) ->
      Stdlib.( = ) s1 s2 && alpha env a1 a2 && alpha ((x, y) :: env) b1 b2
  | TyApp (a1, s1, _), TyApp (a2, s2, _) ->
      Stdlib.( = ) s1 s2 && alpha env a1 a2
  | TyLam (v1, a1, _), TyLam (v2, a2, _) ->
      Stdlib.( = ) v1 v2 && alpha env a1 a2
  | _ -> false

let lam ps body = Term.mk_lambda (List.map ps ~f:(fun p -> (tv p, int))) body
let geq a b = ExtTerm.geq_of a b
let forall x body = BoolTerm.forall [ (tv x, int) ] body

(* the two ways the pre-pass builds the questions of one (clause, head atom)
   pair, one per candidate atom; [head_of a] is the head with the unknown
   replaced by that atom's lambda *)
let questions_old sub phi rest heads =
  List.map heads ~f:(fun head ->
      Term.subst sub (BoolTerm.or_of (phi :: head :: rest)))

let questions_new sub phi rest heads =
  let f = Term.subst_rename_on_capture sub in
  let shared = List.map (phi :: rest) ~f:(fun t -> (t, f t)) in
  List.map heads ~f:(fun head ->
      match shared with
      | phi_part :: rest_parts ->
          BoolTerm.or_of_parts (phi_part :: (head, f head) :: rest_parts)
      | [] -> assert false)

let uni_senv =
  Map.Poly.of_alist_exn
    (List.map [ "a"; "b"; "j"; "y0" ] ~f:(fun x -> (tv x, int)))

let conv = ExtTerm.to_old_fml Map.Poly.empty uni_senv

(* the questions and, for [houdini.questions.shared_conversion], their first-order
   formulas built from the same substituted parts, each converted alone and
   then assembled *)
let questions_and_assembled sub phi rest heads =
  let f = Term.subst_rename_on_capture sub in
  let shared = List.map (phi :: rest) ~f:(fun t -> (t, f t)) in
  let shared_old = List.map shared ~f:(fun (t, t') -> (t, conv t')) in
  List.map heads ~f:(fun head ->
      let head' = f head in
      match (shared, shared_old) with
      | phi_part :: rest_parts, phi_old :: rest_old ->
          ( BoolTerm.or_of_parts (phi_part :: (head, head') :: rest_parts),
            BoolTerm.fold_or_of_parts
              ~bool:(fun b -> conv (BoolTerm.mk_bool b))
              ~or_:(LogicOld.Formula.mk_binop LogicOld.Formula.Or)
              (phi_old :: (head, conv head') :: rest_old) )
      | _ -> assert false)

let agrees name sub phi rest heads =
  let o = questions_old sub phi rest heads
  and n = questions_new sub phi rest heads in
  List.iteri (List.zip_exn o n) ~f:(fun i (a, b) ->
      check (sprintf "%s, atom %d: alpha-equivalent" name i) (alpha [] a b));
  List.iteri (questions_and_assembled sub phi rest heads) ~f:(fun i (q, parts) ->
      let whole = conv q in
      check
        (sprintf "%s, atom %d: assembled conversion is the whole one" name i)
        (Stdlib.( = ) whole parts);
      check
        (sprintf "%s, atom %d: and simplifies alike" name i)
        (Stdlib.( = ) (Evaluator.simplify whole) (Evaluator.simplify parts)))

let () =
  (* P x y := x >= 0 /\ forall j. x >= j + y ;  Q z := z >= y0 (y0 free) ;
     R w := true (no candidate left) *)
  let sub =
    Map.Poly.of_alist_exn
      [
        ( tv "P",
          lam [ "x"; "y" ]
            (BoolTerm.and_of
               [
                 geq (v "x") (ExtTerm.zero ());
                 forall "j" (geq (v "x") (IntTerm.sum [ v "j"; v "y" ]));
                 geq (v "y") (v "x");
               ]) );
        (tv "Q", lam [ "z" ] (geq (v "z") (v "y0")));
        (tv "R", lam [ "w" ] (BoolTerm.mk_bool true));
      ]
  in
  let papp p args = Term.mk_apps (v p) args in
  (* heads: the head unknown already replaced by one candidate atom each *)
  let heads =
    [
      geq (v "a") (v "b");
      forall "j" (geq (v "a") (v "j"));
      geq (v "y0") (v "a");
    ]
  in
  (* (a) a pure part binding j, which the candidate body also binds, and a
     rest with a positive and a negated unknown application *)
  let phi_a = forall "j" (geq (v "j") (v "a")) in
  let rest_a =
    [ papp "P" [ v "a"; v "j" ]; BoolTerm.neg_of (papp "Q" [ v "b" ]) ]
  in
  agrees "(a) shared binders" sub phi_a rest_a heads;
  (* (b) a pure part that is the constant false, dropped by or_of *)
  agrees "(b) a false pure part" sub (BoolTerm.mk_bool false) rest_a heads;
  (* (c) an unknown whose candidate is true, in the rest *)
  agrees "(c) a true candidate" sub phi_a
    (BoolTerm.neg_of (papp "R" [ v "a" ]) :: rest_a)
    heads;
  (* (d) an empty rest *)
  agrees "(d) an empty rest" sub phi_a [] heads;
  (* (e) the constant true as the pure part, where or_of stops at once *)
  agrees "(e) a true pure part" sub (BoolTerm.mk_bool true) rest_a heads;
  (* (f) the rest mentions a free variable named like a candidate binder *)
  agrees "(f) a free j beside a bound one" sub
    (geq (v "j") (v "b"))
    [ papp "P" [ v "j"; v "b" ]; papp "Q" [ v "j" ] ]
    heads;
  (* or_of_parts with the identity is or_of, structurally *)
  let ls =
    [
      [];
      [ BoolTerm.mk_bool false ];
      [ phi_a; BoolTerm.mk_bool false; geq (v "a") (v "b") ];
      [ phi_a; BoolTerm.mk_bool true; geq (v "a") (v "b") ];
      phi_a :: rest_a;
    ]
  in
  List.iteri ls ~f:(fun i l ->
      check
        (sprintf "or_of_parts with the identity is or_of (%d)" i)
        (Stdlib.( = )
           (BoolTerm.or_of_parts (List.map l ~f:(fun t -> (t, t))))
           (BoolTerm.or_of l)));
  printf "houdini_question_subst: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
