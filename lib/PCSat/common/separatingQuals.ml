open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Qualifiers that separate a positive example from a negative one of the same
   predicate when the qualifiers in hand cannot.

   A candidate built from a set of qualifiers is a Boolean combination of them,
   so it gives the same truth value to two argument tuples on which every
   qualifier agrees, whatever the number of disjuncts or conjuncts.  When an
   unsat core of the synthesis query contains a ground positive example
   [=> P(u)] and a ground negative one [P(v) =>] whose tuples no qualifier of
   [P] tells apart, no growth of the template's shape can fit them: it adds
   holes over the same qualifiers.  The vocabulary has to grow instead, and
   the two tuples say where: at a component they differ in.

   [atoms ~params ~quals u v] is [None] unless every qualifier in [quals] is
   decided at both tuples and agrees on them (an undecided qualifier, such as a
   selector read at the wrong constructor, may already separate them, so
   nothing is claimed).  Otherwise it is the list, possibly empty, of atoms
   over [params] that are false at one tuple and true at the other, built by
   walking [u] and [v] in parallel down equal constructors:
   - where the constructors differ, the tester of [v]'s constructor;
   - at an integer component [s] with values [a] at [u] and [b] at [v],
     [s <= b - 1] when [a < b] and [s <= b] when [a > b];
   - the same for the difference [s - s'] of two integer fields of one
     constructor whose differences disagree, which is the shape a relation
     between two fields of a record (a range's start and end) needs;
   - at a Boolean component, the component itself.
   Each atom is conjoined with the testers of the constructors on its path
   (for a datatype of more than one constructor), so no selector is read at a
   constructor that does not have it; an atom that does not come out decided
   and different at the two tuples is dropped.  Only the candidate space
   changes: an atom is a hint the template may use or not, and every
   candidate built from it is validated against the clauses like any other,
   so this cannot bear on the soundness of a verdict.

   Assumes: [u] and [v] have the length and sorts of [params]; every
   formula in [quals] is over [params]. *)

let max_depth = 8

(* [Some b] when the ground formula [phi] is decided to be [b] *)
let truth phi =
  try
    let phi = Evaluator.simplify phi in
    if Formula.is_true phi then Some true
    else if Formula.is_false phi then Some false
    else Some (Evaluator.eval phi)
  with exn_ when not (Common.Timer.is_async exn_) -> None

let value_at params args phi =
  match List.zip params args with
  | Ok pairs ->
      let map =
        Map.Poly.of_alist_reduce ~f:(fun t _ -> t)
        @@ List.map pairs ~f:(fun ((x, _), t) -> (x, t))
      in
      truth (Formula.subst map phi)
  | Unequal_lengths -> None

let int_of = function Term.FunApp (T_int.Int n, [], _) -> Some n | _ -> None

let bool_of = function
  | Term.FunApp (T_bool.Formula (Formula.Atom (Atom.True _, _)), [], _) ->
      Some true
  | Term.FunApp (T_bool.Formula (Formula.Atom (Atom.False _, _)), [], _) ->
      Some false
  | _ -> None

(* the unordered pairs of distinct positions of a list *)
let rec pairs = function
  | [] -> []
  | x :: xs -> List.map xs ~f:(fun y -> (x, y)) @ pairs xs

(* [s <= c] for the [c] that puts [a] on one side and [b] on the other *)
let threshold s a b =
  let c = if Z.lt a b then Z.(b - one) else b in
  Formula.leq s (T_int.mk_int c)

let rec walk ~depth guard t u v acc =
  if depth > max_depth then acc
  else
    match (u, v) with
    | ( Term.FunApp (T_dt.DTCons (cu, _, dt), us, _),
        Term.FunApp (T_dt.DTCons (cv, _, _), vs, _) ) -> (
        if not (String.equal cu cv) then
          (guard, Formula.mk_atom (T_dt.mk_is_cons dt cv t)) :: acc
        else
          match Datatype.look_up_cons dt cu with
          | None -> acc
          | Some cons -> (
              let sels = Datatype.sels_of_cons cons in
              match List.zip sels (List.zip_exn us vs) with
              | Unequal_lengths -> acc
              | Ok fields ->
                  let guard =
                    if List.length (Datatype.conses_of dt) > 1 then
                      guard @ [ Formula.mk_atom (T_dt.mk_is_cons dt cu t) ]
                    else guard
                  in
                  let children =
                    List.map fields ~f:(fun (sel, (u', v')) ->
                        (T_dt.mk_sel dt (Datatype.name_of_sel sel) t, u', v'))
                  in
                  let ints =
                    List.filter_map children ~f:(fun (s, u', v') ->
                        match (int_of u', int_of v') with
                        | Some a, Some b -> Some (s, a, b)
                        | _ -> None)
                  in
                  let acc =
                    List.fold (pairs ints) ~init:acc
                      ~f:(fun acc ((s1, a1, b1), (s2, a2, b2)) ->
                        let da = Z.(a1 - a2) and db = Z.(b1 - b2) in
                        if Z.equal da db then acc
                        else
                          (guard, threshold (T_int.mk_sub s1 s2) da db) :: acc)
                  in
                  List.fold children ~init:acc ~f:(fun acc (s, u', v') ->
                      walk ~depth:(depth + 1) guard s u' v' acc)))
    | _ -> (
        match (int_of u, int_of v) with
        | Some a, Some b ->
            if Z.equal a b then acc else (guard, threshold t a b) :: acc
        | _ -> (
            match (bool_of u, bool_of v) with
            | Some a, Some b when not (Bool.equal a b) ->
                (guard, Formula.of_bool_term t) :: acc
            | _ -> acc))

let atoms ~params ~quals u v =
  let decided_equal q =
    match (value_at params u q, value_at params v q) with
    | Some a, Some b -> Bool.equal a b
    | _ -> false
  in
  if not (Set.for_all quals ~f:decided_equal) then None
  else
    match List.zip params (List.zip_exn u v) with
    | Unequal_lengths -> None
    | Ok triples ->
        let found =
          List.fold triples ~init:[] ~f:(fun acc ((x, s), (u', v')) ->
              walk ~depth:0 [] (Term.mk_var x s) u' v' acc)
        in
        Some
          (List.rev found
          |> List.map ~f:(fun (guard, atom) ->
              Formula.and_of (guard @ [ atom ]))
          |> List.filter ~f:(fun phi ->
              match (value_at params u phi, value_at params v phi) with
              | Some a, Some b -> not (Bool.equal a b)
              | _ -> false))
