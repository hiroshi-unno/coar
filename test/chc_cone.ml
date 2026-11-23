(* The cone of influence of a set of Horn clauses ([Ast.ChcCone]), checked on
 * random propositional clause sets by enumeration.
 *
 * A clause is (pure part, head atoms, body atoms) and reads as
 * [pure \/ heads \/ not bodies]; here every unknown is nullary and a pure
 * part is [true] (the clause never fires) or [false] (it fires whenever its
 * body holds).  The least model of the definite clauses is computed by
 * iteration; the set is satisfiable exactly when no goal clause fires in it.
 *
 * 1. The cone has a firing goal exactly when the whole set has (contract
 *    (1): a derivation of a goal uses only clauses of the cone).
 * 2. When the cone is satisfiable, [ChcCone.lift] extends its least model to
 *    an assignment satisfying every clause of the whole set (contract (2)).
 * 3. Mutants: a cone that takes only the goals' own body unknowns (no
 *    transitive closure) loses a derivation on some draw, and a lift giving
 *    every unknown outside the cone [true] violates a dropped clause on some
 *    draw, so both checks can fail.
 *
 * Run from the repository root:
 *   dune build test/chc_cone.exe && ./_build/default/test/chc_cone.exe *)

open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let pv i = Ident.Tvar (sprintf "P%d" i)
let atom i = Logic.Term.mk_var (pv i)

let clause ~fires heads bodies : Clause.t =
  ( Map.Poly.empty,
    Set.Poly.of_list (List.map heads ~f:atom),
    Set.Poly.of_list (List.map bodies ~f:atom),
    Logic.BoolTerm.mk_bool (not fires) )

let fires ((_, _, _, phi) : Clause.t) =
  match phi with Logic.Con (Logic.BoolTerm.False, _) -> true | _ -> false

let least_model (cs : Clause.t list) =
  let rec go m =
    let m' =
      List.fold cs ~init:m ~f:(fun m ((_, ps, ns, _) as c) ->
          if
            fires c
            && Set.for_all ns ~f:(fun a ->
                Set.mem m (Logic.Term.pvar_of_atom a))
          then Set.union m (Set.Poly.map ps ~f:Logic.Term.pvar_of_atom)
          else m)
    in
    if Set.length m' = Set.length m then m else go m'
  in
  go Set.Poly.empty

let goal_fires (cs : Clause.t list) =
  let m = least_model cs in
  List.exists cs ~f:(fun ((_, ps, ns, _) as c) ->
      Set.is_empty ps && fires c
      && Set.for_all ns ~f:(fun a -> Set.mem m (Logic.Term.pvar_of_atom a)))

let holds assign ((_, ps, ns, _) as c : Clause.t) =
  (not (fires c))
  || Set.exists ps ~f:(fun a -> assign (Logic.Term.pvar_of_atom a))
  || Set.exists ns ~f:(fun a -> not (assign (Logic.Term.pvar_of_atom a)))

let random_set rng n =
  let k = 1 + Random.State.int rng 6 in
  List.init k ~f:(fun _ ->
      let heads =
        if Random.State.int rng 4 = 0 then [] else [ Random.State.int rng n ]
      in
      let bodies =
        List.init (Random.State.int rng 3) ~f:(fun _ -> Random.State.int rng n)
      in
      clause ~fires:(Random.State.int rng 6 <> 0) heads bodies)
  @ List.init (Random.State.int rng 8) ~f:(fun _ ->
      clause
        ~fires:(Random.State.int rng 6 <> 0)
        [ Random.State.int rng n ]
        (List.init (Random.State.int rng 3) ~f:(fun _ -> Random.State.int rng n)))

let value_of t =
  match t with
  | Logic.Bin (_, _, _, body, _) -> (
      match body with
      | Logic.Con (Logic.BoolTerm.True, _) -> Some true
      | Logic.Con (Logic.BoolTerm.False, _) -> Some false
      | _ -> None)
  | Logic.Con (Logic.BoolTerm.True, _) -> Some true
  | Logic.Con (Logic.BoolTerm.False, _) -> Some false
  | _ -> None

let () =
  let rng = Random.State.make [| 20261024 |] in
  let mutant_cone_caught = ref 0 in
  let mutant_lift_caught = ref 0 in
  let dropped_some = ref 0 in
  for draw = 1 to 3000 do
    let n = 2 + Random.State.int rng 6 in
    let cs = random_set rng n in
    match ChcCone.analyse cs with
    | None -> check (sprintf "draw %d: Horn set refused" draw) false
    | Some (kept, derivable, _needed, st) ->
        if st.kept_clauses < st.clauses then incr dropped_some;
        check
          (sprintf "draw %d: (1) goal derivability" draw)
          (Bool.equal (goal_fires cs) (goal_fires kept));
        (* the mutant cone: goals and the definite clauses defining a goal's
           own body unknowns only *)
        let goal_bodies =
          List.fold cs ~init:Set.Poly.empty ~f:(fun s c ->
              if Clause.is_goal c then Set.union s (ChcCone.bodies c) else s)
        in
        let mutant =
          List.filter cs ~f:(fun c ->
              Clause.is_goal c
              || not (Set.is_empty (Set.inter (ChcCone.heads c) goal_bodies)))
        in
        if not (Bool.equal (goal_fires cs) (goal_fires mutant)) then
          incr mutant_cone_caught;
        if not (goal_fires kept) then (
          let m = least_model kept in
          let kept_pvs =
            List.fold kept ~init:Set.Poly.empty ~f:(fun s c ->
                Set.union s (Set.union (ChcCone.heads c) (ChcCone.bodies c)))
          in
          let senv =
            Map.Poly.of_alist_exn
              (List.init n ~f:(fun i -> (pv i, Logic.BoolTerm.SBool)))
          in
          let sol =
            Map.Poly.of_alist_exn
              (List.map (Set.to_list kept_pvs) ~f:(fun p ->
                   (p, Logic.BoolTerm.mk_bool (Set.mem m p))))
          in
          let lifted = ChcCone.lift ~derivable ~kept_pvs ~senv sol in
          let assign p =
            match Option.bind (Map.Poly.find lifted p) ~f:value_of with
            | Some b -> b
            | None ->
                check (sprintf "draw %d: lifted value readable" draw) false;
                true
          in
          check
            (sprintf "draw %d: (2) lifted model satisfies every clause" draw)
            (List.for_all cs ~f:(holds assign));
          let assign_mutant p =
            if Set.mem kept_pvs p then Set.mem m p else true
          in
          if not (List.for_all cs ~f:(holds assign_mutant)) then
            incr mutant_lift_caught)
  done;
  check "some draw drops a clause" (!dropped_some > 0);
  check "the non-transitive cone mutant is caught" (!mutant_cone_caught > 0);
  check "the all-true lift mutant is caught" (!mutant_lift_caught > 0);
  printf
    "chc_cone: %d ok, %d failed (draws dropping a clause %d, cone mutant \
     caught %d, lift mutant caught %d)\n"
    !ok !bad !dropped_some !mutant_cone_caught !mutant_lift_caught;
  if !bad > 0 then exit 1
