(* Does the merge-pattern prune of the pure-part condensation rest on a premise that holds, and
 * does it keep the condensation's result?
 *
 * [ClauseOld.condense_pure ~merge_pattern_prune] fails a search call as soon as some touched
 * disjunct can have no acceptable image: it normalises the disjunct once under each merge
 * pattern of its variables and asks whether a live disjunct free of the domain has the bag
 * ([ClauseOld.condense_cbag]) of one of the results.  That is exact under one premise about the
 * simplifier followed by the normaliser [nf]: an injective renaming of a formula's free
 * variables before [nf] gives the bag [nf] gives without it.  The maintainer's statement of the
 * premise also says that [nf] introduces no datatype constructor, selector or tester the input
 * lacks; both are checked here.
 *
 *   1. The premise, on random formulas over integers and over two datatypes, read from SMT-LIB
 *      text ([ClauseOld.condense_premise_ok]: (P1) the symbols, (P2) the bag after a renaming
 *      to fresh variables; how often [nf] commutes with the renaming syntactically is printed).
 *      The dumped condensation calls of real inputs are checked by the instrument
 *      [COAR_CONDENSE_PREMISE] of the same function, run through test/preproc_repeat.exe.
 *   2. Where no budget cuts either search, the condensation with the prune returns the clause
 *      and the joint drops it returns without, on random clauses under every combination of the search's options; with the default budgets the result is checked
 *      equivalent to the input by Z3 (each predicate an array of Booleans) and the numbers of
 *      dropped disjuncts with and without the prune are printed.  The prune must fire.  The
 *      prune's own normalisations are charged to the budgets, so under a budget that cuts the
 *      search it can drop fewer literals than the search without it; only equivalence is
 *      required there.
 *   3. A hand-made datatype decomposition tree (a root disjunct holding every child variable,
 *      children in same-shaped families) where the prune ends every seed at once: fewer
 *      search calls, the same clause.
 *   4. A mutant -- the prune with the unmerged pattern alone -- must differ somewhere.
 *   5. Every normalisation the condensation runs is charged to its budget: on random clauses
 *      under every option set, with the prune asked from the first call and budgets that cut,
 *      the normalisations counted by the profile equal those reported as charged.  A prune
 *      whose pattern normalisations were not charged left a search whose every branch it
 *      pruned without any bound: such a seed never reached its budget.
 *
 * Build and run with
 *   dune build test/condense_merge_prune.exe && ./_build/default/test/condense_merge_prune.exe *)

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
  Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:Term.sort_of) args

let fresh k = Ident.Tvar (sprintf "#fr%d" k)

(* --- 1. the premise ----------------------------------------------------------------------- *)

let pick rand l = List.nth_exn l (Random.State.int rand (List.length l))

let random_int_formula rand =
  let vars = List.init 5 ~f:(fun k -> v (sprintf "i%d" k)) in
  let atom () =
    let c = num (Random.State.int rand 7 - 3) in
    let t () =
      match Random.State.int rand 3 with
      | 0 -> pick rand vars
      | 1 -> T_int.mk_add (pick rand vars) (pick rand vars)
      | _ -> T_int.mk_mul (num (Random.State.int rand 3 + 1)) (pick rand vars)
    in
    match Random.State.int rand 5 with
    | 0 -> Formula.leq (t ()) c
    | 1 -> Formula.geq (T_int.mk_add (t ()) c) (t ())
    | 2 -> Formula.neq (t ()) (T_int.mk_add (t ()) c)
    | 3 -> Formula.eq (t ()) (t ())
    | _ -> Formula.lt (T_int.mk_sub (t ()) (t ())) c
  in
  let rec go d =
    if d = 0 then atom ()
    else
      match Random.State.int rand 4 with
      | 0 -> Formula.mk_and (go (d - 1)) (go (d - 1))
      | 1 -> Formula.mk_or (go (d - 1)) (go (d - 1))
      | 2 -> Formula.mk_neg (go (d - 1))
      | _ -> atom ()
  in
  go (1 + Random.State.int rand 3)

let dt_header =
  "(set-logic ALL)\n\
   (declare-datatypes ((Lst 0) (Sh 0)) (((nil) (cons (hd Int) (tl Lst)))\n\
  \  ((pt) (circ (rad Int)) (rect (wd Int) (ht Int)))))\n"

let random_dt_text rand =
  let lst = [ "s"; "u"; "w" ] and sh = [ "g"; "h" ] and ints = [ "x"; "y"; "z" ] in
  let p = pick rand in
  let ilit () =
    match Random.State.int rand 4 with
    | 0 -> p ints
    | 1 -> sprintf "(hd %s)" (p lst)
    | 2 -> sprintf "(rad %s)" (p sh)
    | _ -> string_of_int (Random.State.int rand 5 - 2)
  in
  let llit () =
    match Random.State.int rand 3 with
    | 0 -> p lst
    | 1 -> sprintf "(tl %s)" (p lst)
    | _ -> sprintf "(cons %s %s)" (ilit ()) (p lst)
  in
  let slit () =
    match Random.State.int rand 3 with
    | 0 -> p sh
    | 1 -> sprintf "(rect %s %s)" (ilit ()) (ilit ())
    | _ -> sprintf "(circ %s)" (ilit ())
  in
  let atom () =
    match Random.State.int rand 8 with
    | 0 -> sprintf "(= %s %s)" (llit ()) (llit ())
    | 1 -> sprintf "(distinct %s %s)" (p lst) (llit ())
    | 2 -> sprintf "((_ is cons) %s)" (llit ())
    | 3 -> sprintf "(not ((_ is circ) %s))" (slit ())
    | 4 -> sprintf "(distinct %s %s)" (p sh) (slit ())
    | 5 -> sprintf "(>= (+ %s %s) %s)" (ilit ()) (ilit ()) (ilit ())
    | 6 -> sprintf "(= %s %s)" (slit ()) (slit ())
    | _ -> sprintf "(= %s %s)" (ilit ()) (ilit ())
  in
  let rec go d =
    if d = 0 then atom ()
    else
      match Random.State.int rand 4 with
      | 0 -> sprintf "(and %s %s)" (go (d - 1)) (go (d - 1))
      | 1 -> sprintf "(or %s %s)" (go (d - 1)) (go (d - 1))
      | 2 -> sprintf "(not %s)" (go (d - 1))
      | _ -> atom ()
  in
  sprintf
    "%s(assert (forall ((s Lst) (u Lst) (w Lst) (g Sh) (h Sh) (x Int) (y Int) (z Int)) %s))\n"
    dt_header
    (go (1 + Random.State.int rand 3))

let initial_dtenv = get_dtenv ()
let initial_fenv = get_fenv ()

(* the body of the one universally closed assertion of [text] *)
let read_body text =
  set_dtenv initial_dtenv;
  set_fenv initial_fenv;
  let phis, _ =
    SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:true
      ~decl_reading:SMT.Problem.Uninterpreted text
  in
  match phis with
  | [ phi ] when Formula.is_forall phi ->
      let _, body, _ = Formula.let_forall phi in
      (* the reader leaves numerals at a sort variable; resolve it as the solver's
         front end does *)
      Some (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_int.SInt) body)
  | _ -> None

let () =
  let rand = Random.State.make [| 20261021; 1 |] in
  let n = ref 0 and p1 = ref 0 and p2 = ref 0 and syn = ref 0 and with_dt = ref 0 in
  let try_one phi =
    incr n;
    let a, b, c = ClauseOld.condense_premise_ok ~fresh phi in
    if a then incr p1
    else printf "P1 fails: %s\n" (Formula.str_of phi);
    if b then incr p2
    else printf "P2 fails: %s\n" (Formula.str_of phi);
    if c then incr syn;
    if not (Set.is_empty (ClauseOld.condense_dt_symbols phi)) then incr with_dt
  in
  for _ = 1 to 2000 do
    try_one (random_int_formula rand)
  done;
  let unread = ref 0 in
  for _ = 1 to 2000 do
    match (try read_body (random_dt_text rand) with _ -> None) with
    | Some body -> try_one body
    | None -> incr unread
  done;
  check
    (sprintf
       "premise on %d random formulas (%d with datatype symbols, %d texts unread): P1 holds on %d, \
        P2 on %d; nf commutes with the renaming syntactically on %d"
       !n !with_dt !unread !p1 !p2 !syn)
    (!n >= 3000 && !with_dt >= 1000 && !p1 = !n && !p2 = !n)

(* --- 2. the prune on random clauses ------------------------------------------------------- *)

(* a random clause (as test/condense_pure_ids.ml builds them): atoms over a few anchored and
   private variables, a pure part of linear literals, renamed copies of random subsets of both,
   and sometimes a root literal holding every private variable *)
let random_clause rand =
  let anch = List.init (1 + Random.State.int rand 2) ~f:(fun k -> v (sprintf "a%d" k)) in
  let priv = List.init (2 + Random.State.int rand 4) ~f:(fun k -> v (sprintf "x%d" k)) in
  let vars = anch @ priv in
  let lit vars =
    let c = num (Random.State.int rand 5 - 2) in
    match Random.State.int rand 4 with
    | 0 -> Formula.leq (pick rand vars) c
    | 1 -> Formula.geq (T_int.mk_add (pick rand vars) c) (pick rand vars)
    | 2 -> Formula.neq (pick rand vars) (T_int.mk_add (pick rand vars) c)
    | _ -> Formula.eq (T_int.mk_add (pick rand vars) (pick rand vars)) c
  in
  let base = List.init (2 + Random.State.int rand 7) ~f:(fun _ -> lit vars) in
  let preds = [| "P"; "Q" |] in
  let atoms =
    List.init (1 + Random.State.int rand 2) ~f:(fun _ ->
        (Random.State.bool rand, app preds.(Random.State.int rand 2) [ pick rand vars; pick rand vars ]))
  in
  let ren =
    Map.Poly.of_alist_exn
      (List.filter_mapi priv ~f:(fun k _ ->
           if Random.State.bool rand then Some (Ident.Tvar (sprintf "x%d" k), v (sprintf "y%d" k))
           else None))
  in
  let copies =
    List.filter base ~f:(fun _ -> Random.State.int rand 3 > 0) |> List.map ~f:(Formula.subst ren)
  in
  let root =
    if Random.State.int rand 3 = 0 then
      [
        Formula.geq
          (List.fold (priv @ Map.Poly.data ren) ~init:(pick rand anch) ~f:T_int.mk_add)
          (num (Random.State.int rand 5));
      ]
    else []
  in
  let atom_copies =
    if Random.State.bool rand then
      List.filter_map atoms ~f:(fun (pos, a) ->
          if Random.State.bool rand then Some (pos, Atom.subst ren a) else None)
    else []
  in
  let all_atoms = atoms @ atom_copies in
  let ps = Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then Some a else None)) in
  let ns = Set.Poly.of_list (List.filter_map all_atoms ~f:(fun (p, a) -> if p then None else Some a)) in
  (ps, ns, Formula.or_of (List.permute ~random_state:rand (base @ copies @ root)))

type opts = { inclusion : bool; shape : bool; memo : bool; joint : bool }

let all_opts =
  List.concat_map [ false; true ] ~f:(fun inclusion ->
      List.concat_map [ false; true ] ~f:(fun shape ->
          List.concat_map [ false; true ] ~f:(fun memo ->
              List.map [ false; true ] ~f:(fun joint -> { inclusion; shape; memo; joint }))))

let str_of (ps, ns, phi) =
  sprintf "%s | %s | %s"
    (String.concat ~sep:"," (List.map (Set.to_list ps) ~f:Atom.str_of))
    (String.concat ~sep:"," (List.map (Set.to_list ns) ~f:Atom.str_of))
    (Formula.str_of phi)

(* the search calls one condensation may make: an image already normalised costs
   no normalisation, so without it a search over remembered images is bounded by
   nothing *)
let node_bound = 4_000

let run ?bound ?(gate = 0) ?(prune = false) ?(identity_only = false) ?(max_checks = 20_000) ?(seed_checks = 500) o
    cl =
  let checks = ref 0 and jd = ref 0 and nodes = ref 0 in
  let r =
    ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~max_checks ~seed_checks
      ?max_search_nodes:bound ~nodes_used:nodes
      ~joint_seed_checks:(if seed_checks >= 20_000 then seed_checks else min 5_000 (4 * seed_checks)) ~inclusion_candidates:o.inclusion
      ~shape_candidates:o.shape ~memo_failures:o.memo ~joint:o.joint ~merge_pattern_prune:prune ~merge_pattern_gate:gate
      ~merge_pattern_identity_only:identity_only ~checks_used:checks ~joint_dropped:jd cl
  in
  (* a run that reached a budget, the search-call bound included, reports
     [max_int] normalisations, so that the comparison below skips it *)
  (r, (match bound with Some b when !nodes > b -> Int.max_value | _ -> !checks), !jd)

let encode_atom = function
  | Atom.App (Predicate.Var (Ident.Pvar p, sargs), args, _) ->
      let sort =
        List.fold_right sargs ~init:T_bool.SBool ~f:(fun s acc -> T_array.mk_array_sort s acc)
      in
      let arr = Term.mk_var (Ident.Tvar ("arr_" ^ p)) sort in
      Formula.eq (T_array.mk_select_app arr args) (T_bool.mk_true ())
  | a -> Formula.mk_atom a

let closure (ps, ns, phi) =
  let body =
    Formula.or_of
      (List.map (Set.to_list ps) ~f:encode_atom
      @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (encode_atom a))
      @ [ phi ])
  in
  let fv =
    Set.to_list (Formula.term_sort_env_of body)
    |> List.filter ~f:(fun (x, _) -> not (String.is_prefix (Ident.name_of_tvar x) ~prefix:"arr_"))
  in
  Formula.forall fv body

let equivalent c c' =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ Formula.mk_neg (Formula.mk_iff (closure c) (closure c')) ]
  with
  | `Unsat -> `Eq
  | `Sat _ -> `Neq
  | _ -> `Unknown

let ndisj (_, _, phi) = List.length (Formula.disjuncts_list_of phi)
let natoms (ps, ns, _) = Set.length ps + Set.length ns

let part2 () =
  let nclauses =
    Option.value_map (Sys.getenv "CONDENSE_MERGE_PRUNE_CLAUSES") ~default:40 ~f:Int.of_string
  in
  let rand = Random.State.make [| 20261021; 2 |] in
  let runs = ref 0 and same = ref 0 and dropped = ref 0 and mutant = ref 0 in
  let pruned_total = ref 0 in
  let capped = ref 0 and eq = ref 0 and neq = ref 0 and unk = ref 0 in
  let more = ref 0 and fewer = ref 0 and equal_drops = ref 0 in
  let drops_on = ref 0 and drops_off = ref 0 and checks_on = ref 0 and checks_off = ref 0 in
  let uncut = ref 0 and gated_differ = ref 0 in
  let t0 = Time_float.now () in
  for k = 1 to nclauses do
    if k mod 10 = 0 then
      printf "  clause %d, %.0f s\n%!" k
        (Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0));
    let cl = random_clause rand in
    List.iter all_opts ~f:(fun o ->
        incr runs;
        (* one budget per call and per seed, [big]: a run that charged fewer
           normalisations than [big] in all was cut by neither, so the two runs are
           compared where both were not cut *)
        let big = 20_000 in
        ClauseOld.condense_profile_reset ();
        let r_on, c_on, j_on = run ~bound:node_bound ~prune:true ~max_checks:big ~seed_checks:big o cl in
        pruned_total := !pruned_total + ClauseOld.condense_profile.pruned;
        let r_off, c_off, j_off = run ~bound:node_bound ~max_checks:big ~seed_checks:big o cl in
        (* a gate at a tenth of the call budget, as the preprocessor's default *)
        let r_g, c_g, j_g =
          run ~bound:node_bound ~gate:(big / 10) ~prune:true ~max_checks:big ~seed_checks:big o cl
        in
        if c_g < big && c_off < big
           && not (String.equal (str_of r_g) (str_of r_off) && j_g = j_off)
        then incr gated_differ;
        if c_on >= big || c_off >= big then incr same
        else if (incr uncut; String.equal (str_of r_on) (str_of r_off) && j_on = j_off) then incr same
        else if !runs - !same <= 5 then
          printf "differ %d: %s\n  on  %s checks=%d\n  off %s checks=%d\n" k (str_of cl)
            (str_of r_on) c_on (str_of r_off) c_off;
        if ndisj r_off < ndisj cl || j_off > 0 then incr dropped;
        let r_mut, _, _ =
          run ~bound:node_bound ~prune:true ~identity_only:true ~max_checks:big ~seed_checks:big o cl
        in
        if c_off < big && not (String.equal (str_of r_mut) (str_of r_off)) then incr mutant;
        (* the default budgets, and a budget that cuts (both with 20,000 search calls
           at most, so that no search runs on over remembered images) *)
        List.iter [ (20_000, 500); (60, 7) ] ~f:(fun (max_checks, seed_checks) ->
            incr capped;
            let r1, c1, _ = run ~bound:20_000 ~prune:true ~max_checks ~seed_checks o cl in
            let r0, c0, _ = run ~bound:20_000 ~max_checks ~seed_checks o cl in
            let d1 = ndisj cl - ndisj r1 + natoms cl - natoms r1
            and d0 = ndisj cl - ndisj r0 + natoms cl - natoms r0 in
            drops_on := !drops_on + d1;
            drops_off := !drops_off + d0;
            checks_on := !checks_on + Int.min c1 max_checks;
            checks_off := !checks_off + Int.min c0 max_checks;
            if d1 > d0 then incr more else if d1 < d0 then incr fewer else incr equal_drops;
            if d1 > 0 then
              match equivalent cl r1 with
              | `Eq -> incr eq
              | `Neq ->
                  incr neq;
                  printf "NOT EQUIVALENT %d: %s\n  ==> %s\n" k (str_of cl) (str_of r1)
              | `Unknown -> incr unk))
  done;
  check
    (sprintf
       "no budget cut: %d of %d runs (%d clauses x %d option sets) are cut by neither \
        budget, and %d differ in clause or joint drops with the prune and without; %d \
        condense something; %d search calls pruned"
       !uncut !runs nclauses (List.length all_opts) (!runs - !same) !dropped !pruned_total)
    (!same = !runs && !uncut > !runs / 2 && !dropped > !runs / 10 && !pruned_total > 0);
  check
    (sprintf "gated at a tenth of the call budget: %d uncut runs differ from the search without the prune"
       !gated_differ)
    (!gated_differ = 0);
  check
    (sprintf
       "budgets kept (%d runs): with the prune %d drops more, %d fewer, %d the same (literals \
        dropped %d against %d, normalisations %d against %d); Z3 on the runs that drop: %d \
        equivalent, %d not, %d undecided"
       !capped !more !fewer !equal_drops !drops_on !drops_off !checks_on !checks_off !eq !neq !unk)
    (* Z3 leaves some of these closures undecided (a quantifier over Boolean arrays); only a
       refutation counts against the result.  Fewer drops with the prune are allowed: its
       pattern normalisations are charged, so a budget can cut it before a condensation the
       search without it reaches. *)
    (!neq = 0 && !eq > 0);
  printf "mutant (the unmerged pattern alone) differs on %d of the uncut runs\n" !mutant

(* --- 3. a datatype decomposition tree --------------------------------------------------- *)

let () =
  let text =
    "(set-logic ALL)\n\
     (declare-datatypes ((St 0) (Ch 0)) (((k1 (f1 Ch)) (k2 (f2 Ch) (f3 Ch)) (k3 (f4 Ch) (f5 Ch) (f6 Ch)))\n\
    \  ((c1 (g1 Int)) (c2 (g2 Int) (g3 Int)))))\n\
     (assert (forall ((X St) (v1 Ch) (v2 Ch) (v3 Ch) (v4 Ch) (v5 Ch) (v6 Ch)\n\
    \   (w1 Int) (w2 Int) (w3 Int) (w4 Int) (w5 Int) (w6 Int)\n\
    \   (p1 Int) (p2 Int) (p3 Int) (p4 Int) (p5 Int) (p6 Int)\n\
    \   (q1 Int) (q2 Int) (q3 Int) (q4 Int) (q5 Int) (q6 Int))\n\
    \  (or (and (distinct X (k1 v1)) (distinct X (k2 v2 v3)) (distinct X (k3 v4 v5 v6)))\n"
    ^ String.concat
        (List.init 6 ~f:(fun i ->
             let i = i + 1 in
             sprintf
               "   (and (distinct v%d (c1 w%d)) (distinct v%d (c2 p%d q%d)))\n\
               \   (>= w%d 0) (>= (+ p%d q%d) 1)\n"
               i i i i i i i i))
    ^ "  )))\n"
  in
  match read_body text with
  | None -> check "decomposition tree: read" false
  | Some phi ->
      let x = List.find_exn (Set.to_list (Formula.term_sort_env_of phi)) ~f:(fun (y, _) ->
                  String.equal (Ident.name_of_tvar y) "X") in
      let cl =
        (Set.Poly.empty, Set.Poly.singleton (app "P" [ Term.mk_var (fst x) (snd x) ]), phi)
      in
      let o = { inclusion = true; shape = true; memo = true; joint = true } in
      let go prune =
        ClauseOld.condense_profile_reset ();
        let nodes = ref 0 in
        let checks = ref 0 in
        let r =
          ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~inclusion_candidates:o.inclusion
            ~shape_candidates:o.shape ~memo_failures:o.memo ~joint:o.joint
            ~merge_pattern_prune:prune ~checks_used:checks ~nodes_used:nodes cl
        in
        (str_of r, !checks, !nodes, ClauseOld.condense_profile.pruned)
      in
      let s0, c0, n0, _ = go false and s1, c1, n1, p1 = go true in
      if n0 = 0 then printf "clause: %s\n" (str_of cl);
      (* the normalisations include the prune's own, which here outnumber those the
         search without it charges; what the prune saves is search calls *)
      check
        (sprintf
           "decomposition tree (%d disjuncts): same clause with the prune (%b); normalisations \
            %d against %d, search calls %d against %d, %d pruned"
           (List.length (Formula.disjuncts_list_of phi)) (String.equal s0 s1) c1 c0 n1 n0 p1)
        (String.equal s0 s1 && n1 < n0 && p1 > 0)

(* --- 4. a condensation that needs a merge -------------------------------------------------- *)

(* [P(a) \/ a >= 1 \/ D \/ x1 >= 1] with [D] = [5 x1 != 5 x2] spelled as two sums of five: under
   [x1 -> a, x2 -> a] the copy [x1 >= 1] becomes [a >= 1] and [D] becomes [false], so both are
   dropped (with [joint], where a false image is accepted).  [D] is too large to seed a merge of
   its own variables, so the only seed is [x1 -> a], after which [D] reads [5 a != 5 x2] with [x2]
   undecided; only the pattern merging [x2] into [a] shows that its image can be [false], so the
   mutant that takes the unmerged pattern alone prunes the seed and drops nothing. *)
let () =
  let a = v "a" and x1 = v "x1" and x2 = v "x2" in
  let cl =
    ( Set.Poly.singleton (app "P" [ a ]),
      Set.Poly.empty,
      let five t = List.fold (List.init 4 ~f:(fun _ -> t)) ~init:t ~f:T_int.mk_add in
      Formula.or_of
        [ Formula.geq a (num 1); Formula.neq (five x1) (five x2); Formula.geq x1 (num 1) ] )
  in
  let o = { inclusion = false; shape = false; memo = true; joint = true } in
  let r_off, _, _ = run o cl in
  let r_on, _, _ = run ~prune:true o cl in
  let r_mut, _, _ = run ~prune:true ~identity_only:true o cl in
  check
    (sprintf "a merge into a decided variable: off keeps %d disjuncts, on %d, mutant %d"
       (ndisj r_off) (ndisj r_on) (ndisj r_mut))
    (ndisj r_off = 1 && String.equal (str_of r_on) (str_of r_off) && ndisj r_mut = 3)

(* --- 5. every normalisation charged ------------------------------------------------------- *)

let part5 () =
  let rand = Random.State.make [| 20261031; 5 |] in
  let runs = ref 0 and differ = ref 0 and pattern = ref 0 in
  for _ = 1 to 20 do
    let cl = random_clause rand in
    List.iter all_opts ~f:(fun o ->
        List.iter [ (20_000, 500); (60, 7) ] ~f:(fun (max_checks, seed_checks) ->
            incr runs;
            ClauseOld.condense_profile_reset ();
            let checks = ref 0 in
            ignore
              (ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~max_checks ~seed_checks
                 ~max_search_nodes:node_bound ~inclusion_candidates:o.inclusion
                 ~shape_candidates:o.shape ~memo_failures:o.memo ~joint:o.joint
                 ~merge_pattern_prune:true ~merge_pattern_gate:0 ~checks_used:checks cl);
            let counted = Array.fold ClauseOld.condense_profile.nf_n ~init:0 ~f:( + ) in
            pattern := !pattern + ClauseOld.condense_profile.pattern_nf;
            if counted <> !checks then (
              incr differ;
              if !differ <= 3 then
                printf "uncharged: %s\n  %d normalisations, %d charged\n" (str_of cl) counted
                  !checks)))
  done;
  check
    (sprintf
       "every normalisation charged: %d runs, %d where the normalisations run differ from those \
        charged (%d pattern normalisations in all)"
       !runs !differ !pattern)
    (!differ = 0 && !pattern > 0)

let () =
  part2 ();
  part5 ();
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
