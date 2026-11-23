(** The pinned form of a satisfiability question about an index relation.

    A relation [r : S -> Int -> Bool] that the input's own law pins to a
    function [f : S -> Int] -- [forall x. r(x, f(x)) /\ forall i. r(x, i) => i = f(x)]
    -- holds of [(x, i)] exactly when [i = f(x)].  When that law is a top-level
    conjunct of a question [N] (a formula asked for satisfiability) and [r]
    occurs in [N] only fully applied, [pinned N] is [N] with every application
    [r(a, b)] replaced by [b = f(a)].

    Contract: [pinned n = Some n'] only when, for the pairs [(r, f)] it
    reports,
    - a top-level conjunct of [n] is [forall (x : S). C(x)] with conjuncts
      [c1] and [c2] of [C(x)] such that [c1] is false whenever [r(x, f(x))] is
      false (checked by replacing that application by [false] and
      simplifying), and [c2] is [forall (i : Int). B(i)] where [B(i)] with
      [r(x, i)] replaced by [true] is quantifier-free and implies [i = f(x)]
      (checked by the simplifier, or else by a quantifier-free validity
      question);
    - neither [r] nor [f] is bound anywhere in [n], [n] holds no [letrec],
      fixpoint predicate or random binder, and [r] does not occur in [n'].
    Then [n] and [n'] are equisatisfiable, and a model of [n'] extended with
    [r := lambda x i. i = f(x)] is a model of [n]: a model of [n] satisfies
    the pin, so it interprets [r] as that lambda (arrays are extensional), and
    then every full application of [r] has the value of [b = f(a)]; conversely
    the extended model satisfies the pin and gives [n] the value [n'] has.  So
    both verdicts of [n'] are verdicts of [n], and a model of [n'] (which says
    nothing of [r]) agrees with the extended model on every other variable.
    [None] otherwise; nothing is asked of a solver except the quantifier-free
    implication above. *)

open Core
open Ast
open Ast.LogicOld

exception Unsupported

(* every variable a binder of [phi] binds; [Unsupported] on a [letrec], a
   fixpoint predicate or a random binder, whose parts the rewrite below would
   not reach *)
let bound_names phi =
  let acc = Hash_set.create (module String) in
  let add (Ident.Tvar n) = Hash_set.add acc n in
  let rec term = function
    | Term.Var _ -> ()
    | Term.FunApp (T_array.ALambda ((x, _), _), args, _) ->
        add x;
        List.iter args ~f:term
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        formula phi;
        List.iter args ~f:term
    | Term.FunApp (_, args, _) -> List.iter args ~f:term
    | Term.LetTerm (x, _, d, b, _) ->
        add x;
        term d;
        term b
  and atom = function
    | Atom.True _ | Atom.False _ -> ()
    | Atom.App (Predicate.Fixpoint _, _, _) -> raise Unsupported
    | Atom.App (_, ts, _) -> List.iter ts ~f:term
  and formula = function
    | Formula.Atom (a, _) -> atom a
    | Formula.UnaryOp (_, p, _) -> formula p
    | Formula.BinaryOp (_, p, q, _) ->
        formula p;
        formula q
    | Formula.Bind (Formula.Random _, _, _, _) -> raise Unsupported
    | Formula.Bind (_, senv, p, _) ->
        List.iter senv ~f:(fun (x, _) -> add x);
        formula p
    | Formula.LetRec _ -> raise Unsupported
    | Formula.LetFormula (x, _, t, p, _) ->
        add x;
        term t;
        formula p
  in
  formula phi;
  acc

let is_var x = function
  | Term.Var (y, _, _) -> Ident.tvar_equal x y
  | _ -> false

(* whether [t] is [select f x] *)
let is_app_of f x = function
  | Term.FunApp (T_array.ASelect _, [ g; y ], _) -> is_var f g && is_var x y
  | _ -> false

(* [r(a, b)] as the term [select (select r a) b] *)
let full_app r = function
  | Term.FunApp
      ( T_array.ASelect _,
        [ Term.FunApp (T_array.ASelect _, [ Term.Var (r', _, _); a ], _); b ],
        _ )
    when Ident.tvar_equal r r' ->
      Some (a, b)
  | _ -> None

let replace_app r ~f:g phi =
  Formula.map_term phi ~f:(fun t ->
      match full_app r t with Some (a, b) -> g t a b | None -> t)

(* whether a quantifier occurs in [phi], embedded formulas included *)
let rec has_binder = function
  | Formula.Bind _ | Formula.LetRec _ -> true
  | Formula.UnaryOp (_, p, _) -> has_binder p
  | Formula.BinaryOp (_, p, q, _) -> has_binder p || has_binder q
  | Formula.LetFormula (_, _, t, p, _) -> term_has_binder t || has_binder p
  | Formula.Atom (Atom.App (_, ts, _), _) -> List.exists ts ~f:term_has_binder
  | Formula.Atom _ -> false

and term_has_binder = function
  | Term.Var _ -> false
  | Term.FunApp (T_array.ALambda _, _, _) -> true
  | Term.FunApp (T_bool.Formula p, args, _) ->
      has_binder p || List.exists args ~f:term_has_binder
  | Term.FunApp (_, args, _) -> List.exists args ~f:term_has_binder
  | Term.LetTerm (_, _, d, b, _) -> term_has_binder d || term_has_binder b

(* the pairs [(r, f)] whose pin [k] states, [k] a top-level conjunct of the
   question; [implies] decides a quantifier-free implication (only its
   [true] is read) *)
let pins_of_conjunct ~implies k =
  match k with
  | Formula.Bind (Formula.Forall, [ (x, s) ], c, _) ->
      let cs = Formula.conjuncts_list_of c in
      (* candidate pairs: [r(x, f(x))] written in [c] *)
      let cands = ref [] in
      Formula.iter_term c ~f:(function
        | Term.FunApp
            ( T_array.ASelect _,
              [
                Term.FunApp (T_array.ASelect _, [ Term.Var (r, rs, _); x1 ], _);
                Term.FunApp (T_array.ASelect _, [ Term.Var (f, fs, _); x2 ], _);
              ],
              _ )
          when is_var x x1 && is_var x x2
               && (not (Ident.tvar_equal r f))
               && Stdlib.(
                    rs = T_array.SArray (s, T_array.SArray (T_int.SInt, T_bool.SBool))
                    && fs = T_array.SArray (s, T_int.SInt)) ->
            if
              not
                (List.exists !cands ~f:(fun (r', f') ->
                     Ident.tvar_equal r r' && Ident.tvar_equal f f'))
            then cands := (r, f) :: !cands
        | _ -> ());
      List.filter (List.rev !cands) ~f:(fun (r, f) ->
          let fx =
            T_array.mk_select s T_int.SInt
              (Term.mk_var f (T_array.SArray (s, T_int.SInt)))
              (Term.mk_var x s)
          in
          let membership =
            List.exists cs ~f:(fun ci ->
                let ci' =
                  replace_app r ci ~f:(fun t a b ->
                      if is_var x a && is_app_of f x b then T_bool.mk_false ()
                      else t)
                in
                Formula.is_false (Evaluator.simplify ci'))
          in
          let only () =
            List.exists cs ~f:(function
              | Formula.Bind (Formula.Forall, [ (i, si) ], b, _)
                when Stdlib.(si = T_int.SInt)
                     && (not (Ident.tvar_equal i x))
                     && (not (Ident.tvar_equal i r))
                     && not (Ident.tvar_equal i f) ->
                  let b' =
                    replace_app r b ~f:(fun t a j ->
                        if is_var x a && is_var i j then T_bool.mk_true () else t)
                  in
                  let goal = Formula.eq (Term.mk_var i T_int.SInt) fx in
                  (not (has_binder b'))
                  && (Formula.is_false
                        (Evaluator.simplify (Formula.mk_and b' (Formula.mk_neg goal)))
                     || implies b' goal)
              | _ -> false)
          in
          membership && only ())
  | _ -> []

(* [pinned ~implies n]: see the header *)
let pinned ~implies n =
  try
    let pins =
      List.concat_map (Formula.conjuncts_list_of n) ~f:(pins_of_conjunct ~implies)
    in
    if List.is_empty pins then None
    else
      let bound = bound_names n in
      let pins =
        List.filter pins ~f:(fun (Ident.Tvar r, Ident.Tvar f) ->
            not (Hash_set.mem bound r || Hash_set.mem bound f))
      in
      (* a function that is itself a pinned relation is no target (the sorts
         already rule it out; kept explicit) *)
      let pins =
        List.filter pins ~f:(fun (_, f) ->
            not (List.exists pins ~f:(fun (r', _) -> Ident.tvar_equal r' f)))
      in
      (* one function per relation: a second pin of the same relation finds
         nothing left to rewrite *)
      let pins =
        List.fold pins ~init:[] ~f:(fun acc (r, f) ->
            if List.exists acc ~f:(fun (r', _) -> Ident.tvar_equal r r') then acc
            else (r, f) :: acc)
        |> List.rev
      in
      let n' =
        List.fold pins ~init:n ~f:(fun n (r, f) ->
            replace_app r n ~f:(fun _ a b ->
                let s = Term.sort_of a in
                T_bool.of_formula
                  (Formula.eq b
                     (T_array.mk_select s T_int.SInt
                        (Term.mk_var f (T_array.SArray (s, T_int.SInt)))
                        a))))
      in
      (* every relation must be gone from [n']: a relation left anywhere
         (written other than fully applied) would no longer be constrained by
         its rewritten pin, and a model of [n'] would say nothing of [n] *)
      let tvs = Formula.tvs_of n' in
      if List.is_empty pins || List.exists pins ~f:(fun (r, _) -> Set.mem tvs r)
      then None
      else Some (n', pins)
  with Unsupported -> None
