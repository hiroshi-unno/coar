(* Does the condensation's bag memo ([ClauseOld.condense_cbag_memo]) keep the condensation
 * exactly as it is without it?
 *
 *   1. The fact the memo rests on: [ClauseOld.condense_cbag ~keep] is unchanged by an injective
 *      renaming of the free variables [keep] does not hold, which rests on three facts about the
 *      printer -- a free variable is printed only as its name at its occurrences and nothing else
 *      in the print depends on that name, a placeholder is never followed by printed digits (so
 *      the occurrence count reads each placeholder whole), and the bound variables are renamed in
 *      traversal order whatever the free names are.  Checked on random integer, datatype and
 *      quantified formulas under random renamings to names chosen to collide with the bag's own
 *      prefixes and with digits ("#cbf3", "#cbv1", "#cbk0", "x10", the formula's own names),
 *      with random [keep] sets.
 *   2. The key's contract: two formulas with one key ([ClauseOld.condense_cbag_key]) have one
 *      bag; how often a renamed copy meets its original's key is printed.
 *   3. The condensation with the memo and without it, on random clauses under every
 *      combination of the search's options, with and without the prune and its gate: the same
 *      clause, the same normalisations, search calls and joint drops, the same fresh-name
 *      counter at the end.  The memo must be used (hits counted).
 *   4. A mutant -- a key that forgets which free variable is which -- returns the wrong bag for
 *      a formula whose image merges two variables, so the check can fail.
 *
 *   5. The cross-call pattern memo ([ClauseOld.condense_pattern_memo], part 3e): with it and
 *      without, the same condensation, also on a clause met again and on its disjuncts
 *      permuted; and a mutant key that forgets the renaming makes some condensation differ.
 *
 * Build and run with
 *   dune build test/condense_cbag_memo.exe && ./_build/default/test/condense_cbag_memo.exe *)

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

(* A generated key name must not alias an original variable retained by keep. *)
let prefix_scope_controls () =
  let retained = Ident.Tvar "#cbk0" in
  let keep x = Ident.tvar_equal x retained in
  let a = Formula.gt (v "cache_scope_x") (num 0) in
  let b = Formula.gt (Term.mk_var retained int_s) (num 0) in
  let ba = ClauseOld.condense_cbag ~keep a
  and bb = ClauseOld.condense_cbag ~keep b in
  let ka = ClauseOld.condense_cbag_key ~keep a
  and kb = ClauseOld.condense_cbag_key ~keep b in
  printf "prefix scope: same key=%b, same direct bag=%b\n%!"
    Stdlib.(ka = kb) (String.equal ba bb);
  check "retaining an original prefix variable changes the direct bag"
    (not (String.equal ba bb));
  check "generated key names differ from retained original names"
    Stdlib.(ka <> kb);
  let table = Common.Ext.Hashtbl.PolyDeep.create () in
  ignore (ClauseOld.condense_cbag_through table ~keep a);
  check "memo preserves the retained variable after an erased variable"
    (String.equal (ClauseOld.condense_cbag_through table ~keep b) bb);
  let table = Common.Ext.Hashtbl.PolyDeep.create () in
  ignore (ClauseOld.condense_cbag_through table ~keep b);
  check "memo preserves the erased variable after a retained variable"
    (String.equal (ClauseOld.condense_cbag_through table ~keep a) ba)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--prefix-scope-only") then (
    prefix_scope_controls ();
    printf "cbag prefix scope: %d ok, %d failed\n%!" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

let app p args =
  Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:Term.sort_of) args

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

(* integer formulas with applications of function variables: [\f] (unary) and [\c] (nullary)
   uninterpreted, [\g] (binary) a defined function ([defined_fvars]), and now and then a term
   variable named [f] beside the head [\f] (a name standing for two things) *)
let fvar_g = Ident.Tvar "g"
let () = Hash_set.add defined_fvars fvar_g

let random_fvar_formula rand =
  let vars = List.init 4 ~f:(fun k -> v (sprintf "i%d" k)) in
  let clash = Random.State.int rand 20 = 0 in
  let vars = if clash then v "f" :: vars else vars in
  let fapp name args = Term.mk_fvar_app (Ident.Tvar name) (List.map args ~f:(fun _ -> int_s)) int_s args in
  let rec t d =
    match Random.State.int rand (if d = 0 then 2 else 6) with
    | 0 -> pick rand vars
    | 1 -> fapp "c" []
    | 2 -> fapp "f" [ t (d - 1) ]
    | 3 -> Term.mk_fvar_app fvar_g [ int_s; int_s ] int_s [ t (d - 1); t (d - 1) ]
    | 4 -> T_int.mk_add (t (d - 1)) (pick rand vars)
    | _ -> T_int.mk_mul (num (Random.State.int rand 3 + 1)) (t (d - 1))
  in
  let atom () =
    let c = num (Random.State.int rand 7 - 3) in
    match Random.State.int rand 4 with
    | 0 -> Formula.leq (t 2) c
    | 1 -> Formula.geq (T_int.mk_add (t 2) c) (t 2)
    | 2 -> Formula.neq (t 2) (T_int.mk_add (t 1) c)
    | _ -> Formula.eq (t 2) (t 1)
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
    match Random.State.int rand 10 with
    | 0 -> sprintf "(= %s %s)" (llit ()) (llit ())
    | 1 -> sprintf "(distinct %s %s)" (p lst) (llit ())
    | 2 -> sprintf "((_ is cons) %s)" (llit ())
    | 3 -> sprintf "(not ((_ is circ) %s))" (slit ())
    | 4 -> sprintf "(distinct %s %s)" (p sh) (slit ())
    | 5 -> sprintf "(>= (+ %s %s) %s)" (ilit ()) (ilit ()) (ilit ())
    | 6 -> sprintf "(= %s %s)" (slit ()) (slit ())
    | 7 -> sprintf "(= %s %s)" (ilit ()) (ilit ())
    (* Boolean terms: formulas embedded as terms, one with its own binder *)
    | 8 -> sprintf "(= (>= %s %s) (= %s %s))" (ilit ()) (ilit ()) (llit ()) (llit ())
    | _ -> sprintf "(= (>= %s 0) (exists ((k Int)) (>= k %s)))" (ilit ()) (ilit ())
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


(* a quantified formula: some free variables of [phi] bound by a forall or an exists *)
let quantify rand phi =
  let fv = Set.to_list (Formula.term_sort_env_of phi) in
  let bs = List.filter fv ~f:(fun _ -> Random.State.int rand 3 = 0) in
  if List.is_empty bs then phi
  else if Random.State.bool rand then Formula.mk_forall bs phi
  else Formula.mk_and (Formula.mk_exists bs phi) (Formula.leq (pick rand (List.map fv ~f:(fun (x, s) -> Term.mk_var x s))) (num 1))

let tricky = [| "#cbf3"; "#cbv1"; "#cbk0"; "#cbk1"; "x10"; "i1"; "i2"; "y0"; "z9"; "#occ:1"; "a_b" |]

(* a random injective renaming of the free variables of [phi] outside [keep], to tricky
   names and to the formula's own names (a permutation), never to a kept name or to a name
   a binder of [phi] uses *)
let random_renaming rand ~keep phi =
  let fv = Set.to_list (Formula.term_sort_env_of phi) in
  let movable = List.filter fv ~f:(fun (x, _) -> not (keep x)) in
  let bound = Set.Poly.map (Formula.quantified_sort_env_of phi) ~f:fst in
  let kept = Set.Poly.of_list (List.filter_map fv ~f:(fun (x, _) -> if keep x then Some x else None)) in
  let pool =
    Array.to_list tricky @ List.map movable ~f:(fun (x, _) -> Ident.name_of_tvar x)
    |> List.dedup_and_sort ~compare:String.compare
    |> List.filter ~f:(fun n ->
           (not (Set.mem bound (Ident.Tvar n))) && not (Set.mem kept (Ident.Tvar n)))
    |> List.permute ~random_state:rand
  in
  if
    List.length pool < List.length movable
    (* one name with two sorts (a function variable's head named like a term variable) *)
    || List.contains_dup movable ~compare:(fun (x, _) (y, _) -> Ident.tvar_compare x y)
  then None
  else
    let targets = List.take pool (List.length movable) in
    Some
      (Map.Poly.of_alist_exn
         (List.map2_exn movable targets ~f:(fun (x, s) n -> (x, Term.mk_var (Ident.Tvar n) s))))

let rename_keep ren keep x =
  (* [keep] after the renaming: a kept variable is never renamed *)
  ignore ren;
  keep x

let () =
  let rand = Random.State.make [| 20261023; 7 |] in
  let n = ref 0 and same = ref 0 and keyhit = ref 0 and keyok = ref 0 and quant = ref 0 in
  let try_one phi =
    let phi = if Random.State.int rand 3 = 0 then quantify rand phi else phi in
    if not (Set.is_empty (Formula.quantified_sort_env_of phi)) then incr quant;
    let fv = Set.to_list (Formula.term_sort_env_of phi) in
    let kept = Set.Poly.of_list (List.filter_map fv ~f:(fun (x, _) -> if Random.State.int rand 4 = 0 then Some x else None)) in
    let keep = Set.mem kept in
    match random_renaming rand ~keep phi with
    | None -> ()
    | Some ren ->
        incr n;
        let phi' = Formula.subst ren phi in
        let b = ClauseOld.condense_cbag ~keep phi in
        let b' = ClauseOld.condense_cbag ~keep:(rename_keep ren keep) phi' in
        if String.equal b b' then incr same
        else printf "bag moved by renaming: %s  vs  %s\n" (Formula.str_of phi) (Formula.str_of phi');
        let k = ClauseOld.condense_cbag_key ~keep phi
        and k' = ClauseOld.condense_cbag_key ~keep phi' in
        if Stdlib.(k = k') then (
          incr keyhit;
          if String.equal b b' then incr keyok)
        else incr keyok
  in
  for _ = 1 to 3000 do
    try_one (random_int_formula rand)
  done;
  for _ = 1 to 3000 do
    match (try read_body (random_dt_text rand) with _ -> None) with
    | Some body -> try_one body
    | None -> ()
  done;
  check
    (sprintf "bag unchanged by an injective renaming outside keep: %d of %d (%d quantified)" !same !n !quant)
    (!n >= 5000 && !same = !n && !quant > 500);
  check
    (sprintf "one key, one bag: %d of %d pairs; a renamed copy met its original's key %d times" !keyok !n !keyhit)
    (!keyok = !n && !keyhit > 0)

(* --- 3. the condensation with and without the memo -------------------------------------- *)

let random_clause ?(fvar = false) rand =
  let anch = List.init (1 + Random.State.int rand 2) ~f:(fun k -> v (sprintf "a%d" k)) in
  let priv = List.init (2 + Random.State.int rand 4) ~f:(fun k -> v (sprintf "x%d" k)) in
  let vars = anch @ priv in
  (* with [fvar], a variable is now and then read through [\f] or the defined [\g] *)
  let pick rand vars =
    let x = pick rand vars in
    if not fvar then x
    else
      match Random.State.int rand 4 with
      | 0 -> Term.mk_fvar_app (Ident.Tvar "f") [ int_s ] int_s [ x ]
      | 1 -> Term.mk_fvar_app fvar_g [ int_s; int_s ] int_s [ x; pick rand vars ]
      | _ -> x
  in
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


let str_of (ps, ns, phi) =
  sprintf "%s | %s | %s"
    (String.concat ~sep:"," (List.map (Set.to_list ps) ~f:Atom.str_of))
    (String.concat ~sep:"," (List.map (Set.to_list ns) ~f:Atom.str_of))
    (Formula.str_of phi)

let run ~memo ~prune ~gate ~inclusion ~shape ~mfail ~joint cl =
  Atomic.set ClauseOld.condense_cbag_memo memo;
  let checks = ref 0 and jd = ref 0 and nodes = ref 0 in
  let t0 = Atomic.get Ident.tvar_count in
  let r =
    ClauseOld.condense_pure ~unknowns:Set.Poly.empty ~checks_used:checks ~nodes_used:nodes
      ~inclusion_candidates:inclusion ~shape_candidates:shape ~memo_failures:mfail ~joint
      ~joint_dropped:jd ~merge_pattern_prune:prune ~merge_pattern_gate:gate
      ~max_search_nodes:4_000 cl
  in
  Atomic.set ClauseOld.condense_cbag_memo true;
  (str_of r, !checks, !nodes, !jd, Atomic.get Ident.tvar_count - t0)

let () =
  let rand = Random.State.make [| 20261023; 11 |] in
  let runs = ref 0 and agree = ref 0 and pruned = ref 0 in
  ClauseOld.condense_profile_reset ();
  for _ = 1 to 400 do
    let cl = random_clause rand in
    List.iter [ false; true ] ~f:(fun inclusion ->
        List.iter [ false; true ] ~f:(fun shape ->
            List.iter [ (true, 0); (true, 3); (false, 0) ] ~f:(fun (prune, gate) ->
                let mfail = Random.State.bool rand and joint = Random.State.bool rand in
                incr runs;
                let a = run ~memo:false ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
                let p0 = ClauseOld.condense_profile.pruned in
                let b = run ~memo:true ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
                if ClauseOld.condense_profile.pruned > p0 then incr pruned;
                if Stdlib.(a = b) then incr agree
                else
                  let s, c, nd, j, t = a and s', c', nd', j', t' = b in
                  printf "differs: %s\n  off %s %d %d %d %d\n  on  %s %d %d %d %d\n"
                    (str_of cl) s c nd j t s' c' nd' j' t')))
  done;
  check
    (sprintf
       "condensation with the memo = without (clause, normalisations, search calls, joint drops, fresh names): %d of %d runs, the prune acting in %d"
       !agree !runs !pruned)
    (!agree = !runs && !pruned > 0)

(* --- 3b. the occurrence-profile filter ([ClauseOld.condense_occ_filter]) ------------------
 * (a) The fact it rests on: where [ClauseOld.condense_occ_profile] is defined it equals the
 *     [#occ:] tokens of the bag, on random integer, datatype and quantified formulas, renamed to
 *     tricky names ("#occ:1" among them) and normalised as the condensation normalises.
 * (b) The condensation with the filter and without it: the same clause, normalisations, search
 *     calls, joint drops and fresh names, and the filter must skip some image. *)

let occ_of_bag b =
  String.split b ~on:' '
  |> List.filter_map ~f:(String.chop_prefix ~prefix:"#occ:")
  |> List.map ~f:Int.of_string |> List.sort ~compare:Int.compare
  |> List.map ~f:Int.to_string |> String.concat ~sep:","

let () =
  let rand = Random.State.make [| 20261028; 5 |] in
  let n = ref 0 and defined = ref 0 and agree = ref 0 in
  let one phi =
    let phi = if Random.State.int rand 3 = 0 then quantify rand phi else phi in
    let phi =
      match random_renaming rand ~keep:(fun _ -> false) phi with
      | Some ren -> Formula.subst ren phi
      | None -> phi
    in
    (* a formula the normaliser refuses is tested only as it is *)
    let nfs = try [ Normalizer.normalize (Evaluator.simplify phi) ] with Failure _ -> [] in
    List.iter (phi :: nfs) ~f:(fun phi ->
        incr n;
        match ClauseOld.condense_occ_profile phi with
        | None -> ()
        | Some k ->
            incr defined;
            let g = occ_of_bag (ClauseOld.condense_cbag phi) in
            if String.equal k g then incr agree
            else printf "profile %s, bag says %s: %s\n" k g (Formula.str_of phi))
  in
  for _ = 1 to 3000 do
    one (random_int_formula rand)
  done;
  for _ = 1 to 3000 do
    match (try read_body (random_dt_text rand) with _ -> None) with
    | Some body -> one body
    | None -> ()
  done;
  check
    (sprintf "occurrence profile = the bag's occurrence tokens: %d of %d defined (of %d formulas)"
       !agree !defined !n)
    (!agree = !defined && !defined >= 10000);
  (* applications of function variables, defined and not, nullary and not, renamed to tricky
     names, bound by a quantifier now and then, beside a term variable of the head's name now
     and then *)
  let n0 = !n and d0 = !defined and a0 = !agree in
  for _ = 1 to 3000 do
    one (random_fvar_formula rand)
  done;
  check
    (sprintf
       "occurrence profile = the bag's occurrence tokens, with function variables: %d of %d \
        defined (of %d formulas)"
       (!agree - a0) (!defined - d0) (!n - n0))
    (!agree = !defined && !defined - d0 >= 3000)

let () =
  let rand = Random.State.make [| 20261028; 3 |] in
  let runs = ref 0 and agree = ref 0 and pruned = ref 0 and skipped = ref 0 in
  let skipped_fv = ref 0 in
  ClauseOld.condense_profile_reset ();
  for k = 1 to 600 do
    (* the last 200 clauses read variables through function variables *)
    let cl = random_clause ~fvar:(k > 400) rand in
    List.iter [ false; true ] ~f:(fun inclusion ->
        List.iter [ false; true ] ~f:(fun shape ->
            List.iter [ (true, 0); (true, 3); (false, 0) ] ~f:(fun (prune, gate) ->
                let mfail = Random.State.bool rand and joint = Random.State.bool rand in
                incr runs;
                let once filter =
                  Atomic.set ClauseOld.condense_occ_filter filter;
                  let r = run ~memo:true ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
                  Atomic.set ClauseOld.condense_occ_filter true;
                  r
                in
                let a = once false in
                let p0 = ClauseOld.condense_profile.pruned
                and s0 = ClauseOld.condense_profile.occ_skipped in
                let b = once true in
                if ClauseOld.condense_profile.pruned > p0 then incr pruned;
                if ClauseOld.condense_profile.occ_skipped > s0 then (
                  incr skipped;
                  if k > 400 then incr skipped_fv);
                if Stdlib.(a = b) then incr agree
                else
                  let s, c, nd, j, t = a and s', c', nd', j', t' = b in
                  printf "differs: %s\n  off %s %d %d %d %d\n  on  %s %d %d %d %d\n"
                    (str_of cl) s c nd j t s' c' nd' j' t')))
  done;
  check
    (sprintf
       "condensation with the occurrence filter = without (clause, normalisations, search calls, joint drops, fresh names): %d of %d runs, the prune acting in %d, the filter skipping in %d (%d on clauses with function variables)"
       !agree !runs !pruned !skipped !skipped_fv)
    (!agree = !runs && !pruned > 0 && !skipped > 0 && !skipped_fv > 0)

(* --- 3c. the formula tables' hash ([ClauseOld.condense_formula_hash]) ---------------------- *)

(* Consistency with the tables' equality: two formulas built independently from the same
   random draws (two parses of one text, so their datatype sorts are distinct values) compare
   equal and must get one hash.  Discrimination, which is what the hash is for: a copy whose
   free variables are injectively renamed is a different key, and should mostly land elsewhere. *)
let () =
  let n = ref 0 and same = ref 0 and quant = ref 0 and ren_n = ref 0 and ren_apart = ref 0 in
  let one mk seed =
    let build () =
      let rand = Random.State.make [| 20261102; seed |] in
      match mk rand with
      | None -> None
      | Some phi -> Some ((if Random.State.int rand 2 = 0 then quantify rand phi else phi), rand)
    in
    match (build (), build ()) with
    | Some (a, rand), Some (b, _) ->
        if Stdlib.compare a b = 0 then (
          incr n;
          if not (Set.is_empty (Formula.quantified_sort_env_of a)) then incr quant;
          if ClauseOld.condense_formula_hash a = ClauseOld.condense_formula_hash b then incr same
          else printf "equal formulas, different hashes: %s\n" (Formula.str_of a);
          match random_renaming rand ~keep:(fun _ -> false) a with
          | Some ren ->
              let a' = Formula.subst ren a in
              if Stdlib.compare a a' <> 0 then (
                incr ren_n;
                if ClauseOld.condense_formula_hash a <> ClauseOld.condense_formula_hash a' then
                  incr ren_apart)
          | None -> ())
    | _ -> ()
  in
  for seed = 1 to 2000 do
    one (fun rand -> Some (random_int_formula rand)) seed;
    one (fun rand -> Some (random_fvar_formula rand)) (100_000 + seed);
    one (fun rand -> try read_body (random_dt_text rand) with _ -> None) (200_000 + seed)
  done;
  check
    (sprintf
       "formula hash consistent with comparison: %d of %d equal pairs (%d quantified); renamed copies hashed apart %d of %d"
       !same !n !quant !ren_apart !ren_n)
    (!n >= 5000 && !same = !n && !quant > 500 && !ren_apart * 10 >= !ren_n * 9)

(* --- 3e. the cross-call pattern memo ([ClauseOld.condense_pattern_memo]) ------------------
 * The condensation with the memo and without: the same clause, normalisations, search calls,
 * joint drops and fresh names, on random clauses under the option combinations of part 3, each
 * clause condensed with the memo three times -- cold or warm from earlier clauses, again (every
 * image remembered), and with its disjuncts permuted (the same disjuncts in another order, so
 * the search visits them differently) -- and the memo must answer some images.  A mutant key
 * that leaves out the renaming must make some run differ. *)

let run_pattern ~memo ~prune ~gate ~inclusion ~shape ~mfail ~joint cl =
  (* the memo is off by default; each run sets it and restores the default *)
  Atomic.set ClauseOld.condense_pattern_memo memo;
  let r = run ~memo:true ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
  Atomic.set ClauseOld.condense_pattern_memo false;
  r

let permute_clause rand (ps, ns, phi) =
  (ps, ns, Formula.or_of (List.permute ~random_state:rand (Formula.disjuncts_list_of phi)))

let pattern_ab ~mutant seed n =
  let rand = Random.State.make [| 20261107; seed |] in
  let runs = ref 0 and agree = ref 0 and hits = ref 0 in
  ClauseOld.condense_pattern_memo_mutant := mutant;
  for k = 1 to n do
    let cl = random_clause ~fvar:(k > 2 * n / 3) rand in
    let cl' = permute_clause rand cl in
    List.iter [ false; true ] ~f:(fun inclusion ->
        List.iter [ false; true ] ~f:(fun shape ->
            List.iter [ (true, 0); (true, 3) ] ~f:(fun (prune, gate) ->
                let mfail = Random.State.bool rand and joint = Random.State.bool rand in
                let one cl =
                  incr runs;
                  let a = run_pattern ~memo:false ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
                  let h0 = ClauseOld.condense_profile.pattern_hit in
                  let b = run_pattern ~memo:true ~prune ~gate ~inclusion ~shape ~mfail ~joint cl in
                  hits := !hits + (ClauseOld.condense_profile.pattern_hit - h0);
                  if Stdlib.(a = b) then incr agree
                  else if not mutant then
                    let s, c, nd, j, t = a and s', c', nd', j', t' = b in
                    printf "differs: %s\n  off %s %d %d %d %d\n  on  %s %d %d %d %d\n"
                      (str_of cl) s c nd j t s' c' nd' j' t'
                in
                one cl;
                one cl;
                one cl')))
  done;
  ClauseOld.condense_pattern_memo_mutant := false;
  ClauseOld.condense_pattern_memo_reset ();
  (!agree, !runs, !hits)

let () =
  ClauseOld.condense_profile_reset ();
  let agree, runs, hits = pattern_ab ~mutant:false 1 600 in
  check
    (sprintf
       "condensation with the cross-call pattern memo = without (clause, normalisations, search \
        calls, joint drops, fresh names): %d of %d runs, %d images answered by the memo"
       agree runs hits)
    (agree = runs && hits > 0);
  let agree, runs, _ = pattern_ab ~mutant:true 2 600 in
  check
    (sprintf "a pattern-memo key without the renaming changes the condensation: %d of %d runs differ"
       (runs - agree) runs)
    (agree < runs)

(* --- 4. a mutant ---------------------------------------------------------------------------- *)

let () =
  let x = v "x" and y = v "y" in
  let p a b = Formula.mk_atom (app "P" [ a; b ]) in
  let apart = p x y and merged = p x x in
  let direct_differ =
    not (String.equal (ClauseOld.condense_cbag apart) (ClauseOld.condense_cbag merged))
  in
  let tbl = Common.Ext.Hashtbl.PolyDeep.create () in
  let honest =
    let _ = ClauseOld.condense_cbag_through tbl apart in
    String.equal (ClauseOld.condense_cbag_through tbl merged) (ClauseOld.condense_cbag merged)
  in
  ClauseOld.condense_cbag_memo_mutant := true;
  let tbl = Common.Ext.Hashtbl.PolyDeep.create () in
  let mutant_wrong =
    let _ = ClauseOld.condense_cbag_through tbl apart in
    not (String.equal (ClauseOld.condense_cbag_through tbl merged) (ClauseOld.condense_cbag merged))
  in
  ClauseOld.condense_cbag_memo_mutant := false;
  check "a merge changes the bag, the memo keeps it apart, and the mutant key does not"
    (direct_differ && honest && mutant_wrong)

let () =
  prefix_scope_controls ();
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
