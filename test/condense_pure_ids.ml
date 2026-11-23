(* Does the pure-part condensation run the same search since its sets of disjunct numbers and
 * its tables are keyed by integers rather than compared and hashed polymorphically?
 *
 * [ClauseOld.condense_pure] keeps the disjuncts a search call has touched as a set of disjunct
 * numbers, and remembers images, failed calls and their variable states in hash tables keyed by
 * integers, integer lists and integer arrays.  These were polymorphic sets and tables; they are
 * now [Int.Set] and tables with key functions of their own.  The change is meant to be exact in
 * the strongest sense: the same clause, the same normalisations charged against the budgets and
 * the same number of search calls, for every option and every budget, because an integer set is
 * the same tree whichever of the two orderings built it and the tables are only looked up and
 * written, never iterated.  So the current function is compared with the one before the change
 * ([Condense_pure_prev], a verbatim copy) on random clauses under every combination of the
 * search's options and at budgets that cut the search short, on the result clause and on the
 * reported counts.  A mutant -- the reference run with a smaller per-seed budget -- must differ
 * from the current function somewhere, which shows the comparison can fail.
 *
 * Build and run with
 *   dune build test/condense_pure_ids.exe && ./_build/default/test/condense_pure_ids.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let int_s = T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) int_s
let num n = T_int.mk_int (Z.of_int n)

let app p args =
  Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args

(* a random clause: atoms over a few anchored and private variables, a pure part of linear
   literals, and renamed copies of random subsets of both (so that condensations exist, alone and
   jointly with atoms) *)
let random_clause rand =
  let pick l = List.nth_exn l (Random.State.int rand (List.length l)) in
  let anch = List.init (1 + Random.State.int rand 2) ~f:(fun k -> v (sprintf "a%d" k)) in
  let priv = List.init (2 + Random.State.int rand 4) ~f:(fun k -> v (sprintf "x%d" k)) in
  let vars = anch @ priv in
  let lit vars =
    let c = num (Random.State.int rand 5 - 2) in
    match Random.State.int rand 4 with
    | 0 -> Formula.leq (pick vars) c
    | 1 -> Formula.geq (T_int.mk_add (pick vars) c) (pick vars)
    | 2 -> Formula.neq (pick vars) (T_int.mk_add (pick vars) c)
    | _ -> Formula.eq (T_int.mk_add (pick vars) (pick vars)) c
  in
  let base = List.init (2 + Random.State.int rand 7) ~f:(fun _ -> lit vars) in
  let preds = [| "P"; "Q" |] in
  let atoms =
    List.init (1 + Random.State.int rand 2) ~f:(fun _ ->
        ( Random.State.bool rand,
          app preds.(Random.State.int rand 2) [ pick vars; pick vars ] ))
  in
  (* a copy under a renaming of some private variables onto fresh ones *)
  let ren =
    Map.Poly.of_alist_exn
      (List.filter_mapi priv ~f:(fun k _ ->
           if Random.State.bool rand then
             Some (Ident.Tvar (sprintf "x%d" k), v (sprintf "y%d" k))
           else None))
  in
  let copies =
    List.filter base ~f:(fun _ -> Random.State.int rand 3 > 0)
    |> List.map ~f:(Formula.subst ren)
  in
  let atom_copies =
    if Random.State.bool rand then
      List.filter_map atoms ~f:(fun (pos, a) ->
          if Random.State.bool rand then Some (pos, Atom.subst ren a) else None)
    else []
  in
  let all_atoms = atoms @ atom_copies in
  let ps = Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then Some a else None)) in
  let ns =
    Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then None else Some a))
  in
  let lits = List.permute ~random_state:rand (base @ copies) in
  (ps, ns, Formula.or_of lits)

type opts = {
  inclusion : bool;
  shape : bool;
  comm : bool;
  memo : bool;
  joint : bool;
  doomed : bool;
  max_checks : int;
  seed_checks : int;
}

let all_opts =
  List.concat_map [ false; true ] ~f:(fun inclusion ->
      List.concat_map [ false; true ] ~f:(fun shape ->
          List.concat_map [ false; true ] ~f:(fun memo ->
              List.concat_map [ false; true ] ~f:(fun joint ->
                  List.map
                    [ (20_000, 500); (60, 500); (40, 7) ]
                    ~f:(fun (max_checks, seed_checks) ->
                      {
                        inclusion;
                        shape;
                        comm = shape && memo;
                        memo;
                        joint;
                        doomed = joint && not memo;
                        max_checks;
                        seed_checks;
                      })))))

let str_of (ps, ns, phi) =
  sprintf "%s | %s | %s"
    (String.concat ~sep:"," (List.map (Set.to_list ps) ~f:Atom.str_of))
    (String.concat ~sep:"," (List.map (Set.to_list ns) ~f:Atom.str_of))
    (Formula.str_of phi)

let run_cur o cl =
  let checks = ref 0 and nodes = ref 0 and jd = ref 0 in
  let r =
    ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~max_checks:o.max_checks
      ~seed_checks:o.seed_checks ~inclusion_candidates:o.inclusion ~shape_candidates:o.shape
      ~shape_commutative:o.comm ~memo_failures:o.memo ~joint:o.joint
      ~joint_prune_doomed:o.doomed ~joint_seed_checks:(min 5_000 (4 * o.seed_checks))
      ~checks_used:checks ~nodes_used:nodes ~joint_dropped:jd cl
  in
  (str_of r, !checks, !nodes, !jd)

let run_prev ?seed_checks o cl =
  let seed_checks = Option.value seed_checks ~default:o.seed_checks in
  let checks = ref 0 and nodes = ref 0 and jd = ref 0 in
  let r =
    Condense_pure_prev.condense_pure ~unknowns:Set.Poly.empty ~max_checks:o.max_checks
      ~seed_checks ~inclusion_candidates:o.inclusion ~shape_candidates:o.shape
      ~shape_commutative:o.comm ~memo_failures:o.memo ~joint:o.joint
      ~joint_prune_doomed:o.doomed ~joint_seed_checks:(min 5_000 (4 * o.seed_checks))
      ~checks_used:checks ~nodes_used:nodes ~joint_dropped:jd cl
  in
  (str_of r, !checks, !nodes, !jd)

let () =
  let rand = Random.State.make [| 20261021 |] in
  let n = 400 in
  let runs = ref 0 and differ = ref 0 and dropped = ref 0 and cut = ref 0 and mutant = ref 0 in
  for k = 1 to n do
    let cl = random_clause rand in
    List.iter all_opts ~f:(fun o ->
        incr runs;
        let ((s1, c1, n1, j1) as a) = run_cur o cl in
        let b = run_prev o cl in
        if String.( <> ) s1 (str_of cl) || j1 > 0 then incr dropped;
        if c1 >= o.max_checks then incr cut;
        if Stdlib.(a <> b) then (
          incr differ;
          if !differ <= 5 then (
            let s2, c2, n2, j2 = b in
            printf "differ %d: %s\n  cur  %s checks=%d nodes=%d joint=%d\n  prev %s checks=%d nodes=%d joint=%d\n"
              k (str_of cl) s1 c1 n1 j1 s2 c2 n2 j2));
        if o.seed_checks = 7 && Stdlib.(a <> run_prev ~seed_checks:3 o cl) then incr mutant)
  done;
  check
    (sprintf
       "random: %d of %d runs (%d clauses x %d option sets) give the same clause, normalisations, \
        search calls and joint drops; %d runs condensed something, %d cut by the budget"
       (!runs - !differ) !runs n (List.length all_opts) !dropped !cut)
    (!differ = 0 && !dropped > !runs / 10 && !cut > 0);
  check (sprintf "mutant (reference with a smaller per-seed budget) told apart in %d runs" !mutant)
    (!mutant > 0);
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
