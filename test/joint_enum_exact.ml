(* Does the joint condensation enumerate the same closures, and hand the same seeds on, since its
 * enumeration was made cheaper?
 *
 * [ClauseOld.joint_atom_seeds] enumerates closures of atom matches and hands each complete one
 * that [verify] accepts to [ClauseOld.condense_pure]'s joint round, which refuses most of them.
 * On resolvents of 13-16 atoms with whole datatype definitions in their sorts this machinery,
 * not the search, was the time: ten thousand to a hundred thousand closures per call.  Five
 * changes are meant to be exact in the strongest sense -- the same closures in the same order,
 * the same questions, the same result and counts:
 *   - the match of atom [c] onto atom [d] is compiled once into steps on the substitution
 *     ([ClauseOld.joint_plan], [ClauseOld.joint_run_plan]) instead of comparing predicates,
 *     function symbols and sorts at every match;
 *   - [verify] remembers each dropped atom's image, per atom and per binding of its variables,
 *     and the atoms it equals;
 *   - [linked] reads the pure part's disjuncts through an index from variables to disjuncts;
 *   - the private variables after a seed's atoms are dropped are found by counts of the kept
 *     atoms reading each variable, and [is_priv] is changed and restored only where they differ;
 *   - two tables are cleared only when they hold something.
 *
 *   1. [joint_run_plan (joint_plan pat t)] against [joint_match_atom] on random pairs of atoms
 *      (integer and Boolean variables, sums, constants, unknowns, mismatched sorts and
 *      predicates) from random states.  A mutant plan that takes every pair of sorts as equal
 *      must differ somewhere.
 *   2. The current [ClauseOld.condense_pure] against [Joint_enum_ref] -- the enumeration as it
 *      was before these changes, under the hand-over as it was just before the enumeration was
 *      moved to variable numbers (both verbatim copies) -- on random clauses with up to eight
 *      atoms and renamed copies of them and of the pure part, under combinations of the search's
 *      options and budgets that cut it short: the clause, the normalisations, the search calls
 *      and the atoms dropped.  A mutant -- the reference with one joint seed pair -- must differ
 *      somewhere.  The reference must be re-taken whenever [condense_pure] changes a count on
 *      purpose: one taken before the merge-pattern prune's normalisations were charged to the
 *      budgets differs from the current function on two runs in five, all with that prune on,
 *      which is why the tally counts the differing runs with the prune on.
 *
 * Build and run with
 *   dune build test/joint_enum_exact.exe && ./_build/default/test/joint_enum_exact.exe *)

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
let bv name = Term.mk_var (Ident.Tvar name) T_bool.SBool
let num n = T_int.mk_int (Z.of_int n)

let app p sorts args = Atom.mk_pvar_app (Ident.Pvar p) sorts args

(* --- 1. compiled matches ------------------------------------------------------------------ *)

let pick rand l = List.nth_exn l (Random.State.int rand (List.length l))

let random_term rand =
  let names = [ "a"; "b"; "c"; "d"; "u" ] in
  match Random.State.int rand 7 with
  | 0 | 1 | 2 -> v (pick rand names)
  | 3 -> bv (pick rand names)
  | 4 -> num (Random.State.int rand 3)
  | 5 -> T_int.mk_add (v (pick rand names)) (num (Random.State.int rand 2))
  | _ -> T_int.mk_add (v (pick rand names)) (v (pick rand names))

let random_atom rand =
  let n = 1 + Random.State.int rand 3 in
  let args = List.init n ~f:(fun _ -> random_term rand) in
  let p = if Random.State.int rand 5 = 0 then "Q" else "P" in
  (* the sorts the predicate is declared at: the arguments' own, or all integers *)
  let sorts =
    if Random.State.bool rand then List.map args ~f:Term.sort_of
    else List.map args ~f:(fun _ -> int_s)
  in
  app p sorts args

let random_state rand =
  let names = [ "a"; "b"; "c"; "d"; "u" ] in
  let sigma = ref Map.Poly.empty and fixed = ref Set.Poly.empty in
  List.iter names ~f:(fun x ->
      match Random.State.int rand 4 with
      | 0 ->
          let y = pick rand names in
          if (not (String.equal x y)) && not (Map.Poly.mem !sigma (Ident.Tvar y)) then (
            sigma := Map.Poly.set !sigma ~key:(Ident.Tvar x) ~data:(Ident.Tvar y);
            fixed := Set.add !fixed (Ident.Tvar y))
      | 1 -> if not (Map.Poly.mem !sigma (Ident.Tvar x)) then fixed := Set.add !fixed (Ident.Tvar x)
      | _ -> ());
  (* the invariant [joint_match_atom] keeps: no key is fixed *)
  let fixed = Set.filter !fixed ~f:(fun x -> not (Map.Poly.mem !sigma x)) in
  (!sigma, fixed)

let mutant_plan plan =
  List.map plan ~f:(function
    | ClauseOld.JVar (x, Some (y, _)) -> ClauseOld.JVar (x, Some (y, true))
    | s -> s)

let same_result a b =
  match (a, b) with
  | None, None -> true
  | Some (s1, f1), Some (s2, f2) -> Map.Poly.equal Ident.tvar_equal s1 s2 && Set.equal f1 f2
  | _ -> false

let () =
  let rand = Random.State.make [| 20261022 |] in
  let n = 20_000 in
  let agree = ref 0 and some = ref 0 and mut = ref 0 in
  for _ = 1 to n do
    let pat = random_atom rand in
    (* half the targets are the pattern under a random renaming, which is what a match needs *)
    let t =
      if Random.State.bool rand then random_atom rand
      else
        let names = [ "a"; "b"; "c"; "d"; "u" ] in
        let ren =
          Map.Poly.of_alist_exn
            (List.map names ~f:(fun x ->
                 (Ident.Tvar x, Ident.Tvar (pick rand names))))
        in
        Atom.rename ren pat
    in
    let unknowns =
      if Random.State.int rand 4 = 0 then Set.Poly.singleton (Ident.Tvar "u") else Set.Poly.empty
    in
    let st = random_state rand in
    let expected = ClauseOld.joint_match_atom ~unknowns st pat t in
    let plan = ClauseOld.joint_plan ~unknowns pat t in
    let got = ClauseOld.joint_run_plan plan st in
    if same_result expected got then incr agree;
    if Option.is_some expected then incr some;
    if not (same_result expected (ClauseOld.joint_run_plan (mutant_plan plan) st)) then incr mut
  done;
  check
    (sprintf "compiled matches: %d of %d random pairs and states give joint_match_atom's answer (%d matches)"
       !agree n !some)
    (!agree = n && !some > n / 10);
  check (sprintf "mutant plan (every sort pair equal) told apart on %d pairs" !mut) (!mut > 0)

(* --- 2. the condensation ------------------------------------------------------------------ *)

(* a random clause: atoms of one or two predicates over anchored and private variables, a pure
   part of linear literals over them, and renamed copies of random subsets of both, sometimes
   two, so that a joint closure has several images to choose among *)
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
  let base = List.init (2 + Random.State.int rand 6) ~f:(fun _ -> lit vars) in
  let preds = [| "P"; "Q" |] in
  let atoms =
    List.init (1 + Random.State.int rand 3) ~f:(fun _ ->
        let arity = 2 + Random.State.int rand 2 in
        let p = preds.(Random.State.int rand 2) in
        ( Random.State.bool rand,
          app (sprintf "%s%d" p arity)
            (List.init arity ~f:(fun _ -> int_s))
            (List.init arity ~f:(fun _ -> pick vars)) ))
  in
  let copy tag =
    let ren =
      Map.Poly.of_alist_exn
        (List.filter_mapi priv ~f:(fun k _ ->
             if Random.State.bool rand then
               Some (Ident.Tvar (sprintf "x%d" k), v (sprintf "%s%d" tag k))
             else None))
    in
    let lits =
      List.filter base ~f:(fun _ -> Random.State.int rand 3 > 0) |> List.map ~f:(Formula.subst ren)
    in
    let ats =
      List.filter_map atoms ~f:(fun (pos, a) ->
          if Random.State.int rand 4 > 0 then Some (pos, Atom.subst ren a) else None)
    in
    (lits, ats)
  in
  let copies = List.init (Random.State.int rand 3) ~f:(fun k -> copy (sprintf "y%d_" k)) in
  let all_atoms = atoms @ List.concat_map copies ~f:snd in
  let ps =
    Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then Some a else None))
  in
  let ns =
    Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then None else Some a))
  in
  let lits = List.permute ~random_state:rand (base @ List.concat_map copies ~f:fst) in
  (ps, ns, Formula.or_of lits)

type opts = {
  inclusion : bool;
  memo : bool;
  doomed : bool;
  merge : bool;
  max_checks : int;
  seed_checks : int;
}

let all_opts =
  List.concat_map [ false; true ] ~f:(fun inclusion ->
      List.concat_map [ false; true ] ~f:(fun memo ->
          List.concat_map [ false; true ] ~f:(fun merge ->
              List.concat_map [ false; true ] ~f:(fun doomed ->
                  List.map
                    [ (20_000, 500); (60, 500); (40, 7); (12, 3) ]
                    ~f:(fun (max_checks, seed_checks) ->
                      { inclusion; memo; doomed; merge; max_checks; seed_checks })))))

let str_of (ps, ns, phi) =
  sprintf "%s | %s | %s"
    (String.concat ~sep:"," (List.map (Set.to_list ps) ~f:Atom.str_of))
    (String.concat ~sep:"," (List.map (Set.to_list ns) ~f:Atom.str_of))
    (Formula.str_of phi)

let run_cur o cl =
  let checks = ref 0 and nodes = ref 0 and jd = ref 0 in
  let r =
    ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~max_checks:o.max_checks
      ~seed_checks:o.seed_checks ~inclusion_candidates:o.inclusion
      ~shape_candidates:(not o.inclusion) ~memo_failures:o.memo ~joint:true
      ~joint_prune_doomed:o.doomed ~merge_pattern_prune:o.merge ~merge_pattern_gate:0
      ~joint_seed_checks:(min 5_000 (4 * o.seed_checks)) ~checks_used:checks ~nodes_used:nodes
      ~joint_dropped:jd cl
  in
  (str_of r, !checks, !nodes, !jd)

let run_ref ?(joint_max_seeds = 2_000) o cl =
  let checks = ref 0 and nodes = ref 0 and jd = ref 0 in
  let r =
    Joint_enum_ref.condense_pure ~unknowns:Set.Poly.empty ~max_checks:o.max_checks
      ~seed_checks:o.seed_checks ~inclusion_candidates:o.inclusion
      ~shape_candidates:(not o.inclusion) ~memo_failures:o.memo ~joint:true
      ~joint_prune_doomed:o.doomed ~merge_pattern_prune:o.merge ~merge_pattern_gate:0
      ~joint_seed_checks:(min 5_000 (4 * o.seed_checks)) ~joint_max_seeds ~checks_used:checks
      ~nodes_used:nodes ~joint_dropped:jd cl
  in
  (str_of r, !checks, !nodes, !jd)

let () =
  let rand = Random.State.make [| 20261023 |] in
  let n =
    Option.value_map (Sys.getenv "JOINT_ENUM_CLAUSES") ~default:300 ~f:Int.of_string
  in
  let runs = ref 0 and differ = ref 0 and differ_merge = ref 0 and jdrop = ref 0 and cut = ref 0 and mutant = ref 0 in
  for k = 1 to n do
    let cl = random_clause rand in
    List.iter all_opts ~f:(fun o ->
        incr runs;
        let ((s1, c1, n1, j1) as a) = run_cur o cl in
        let b = run_ref o cl in
        if j1 > 0 then incr jdrop;
        if c1 >= o.max_checks then incr cut;
        if Stdlib.(a <> b) then (
          incr differ;
          if o.merge then incr differ_merge;
          if !differ <= 5 then (
            let s2, c2, n2, j2 = b in
            printf
              "differ %d: %s\n  cur %s checks=%d nodes=%d joint=%d\n  ref %s checks=%d nodes=%d joint=%d\n"
              k (str_of cl) s1 c1 n1 j1 s2 c2 n2 j2));
        if o.max_checks = 20_000 && Stdlib.(a <> run_ref ~joint_max_seeds:1 o cl) then
          incr mutant)
  done;
  check
    (sprintf
       "random: %d of %d runs (%d clauses x %d option sets) give the same clause, normalisations, \
        search calls and joint drops (of those differing, %d with the merge-pattern prune); %d runs \
        dropped atoms jointly, %d cut by the budget"
       (!runs - !differ) !runs n (List.length all_opts) !differ_merge !jdrop !cut)
    (!differ = 0 && !jdrop > !runs / 20 && !cut > 0);
  check (sprintf "mutant (reference with one joint seed pair) told apart in %d runs" !mutant)
    (!mutant > 0);
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
