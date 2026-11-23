(* Do four repairs of MuStrat's refinement keep their contracts?

   A refinement problem whose ranking copy was solved in advance keeps that
   copy declared although no formula mentions it; model-guided selection
   tested every declared unknown for kind FN and refused such a problem.  A
   region read off a derivation segment by model-based projection repeats
   many of its conjuncts in weaker forms, and every conjunct becomes
   qualifiers.  And the linear-programming ranking candidate asked its
   questions without a coefficient bound, so the magnitude of what it offered
   was the solver's choice of model.  Each part checks one repair:

   (a) [SkolemTerms.mentioned_only] (behind [mentioned_only] of [Terms_select]):
       on problems whose every unknown is mentioned it returns the problem
       itself, so the selection's answer is the one without the field; a
       problem whose only non-FN unknown is unmentioned is refused as given
       and admitted after the restriction, its solution valid on the original
       formulas; a non-FN unknown some formula mentions is still refused.
   (b) [MbpRegion.drop_implied] (behind [chain_pair_region_drop_implied]): on
       random regions -- independent one-sided bounds on distinct variables,
       with planted conjuncts each implied by two of them, shuffled -- the
       result is a sub-list of the conjuncts, Z3 proves it equivalent to the
       region, and it is exactly the independent bounds (every planted one
       dropped, every needed one kept); a mutant that drops one needed
       conjunct is caught by the same equivalence test.
   (c) [RankingCheck.lex_ranking_small_first] (behind
       [chain_pair_lex_candidate_small_first]): on random regions between two
       states, whenever the unbounded construction finds a ranking the
       small-first one finds one too, its components satisfy every region's
       conditions (Z3), and when tagged with a bound every coefficient is
       within it and no smaller bound found anything; a region where the
       energy falls by 61/64 is ranked at bound 2 by [2 * e].
   (d) [RankingCheck.lex_ranking ~const_first] (behind
       [chain_pair_lex_candidate_const_first]): on the same random integer
       regions at unit coefficients, it finds components exactly when the
       construction without it does (each question is decided alike, so the
       levels rank the same regions), and they satisfy every region's
       conditions; on the inner loop of a nested loop whose plays all kept
       the outer bound below 35 ([j < acc <= 34], [j' = j + 1]) its component
       has a constant within the bound, where the construction without it may
       answer [33 - j]; the two-rung ladder [1; 5]
       ([chain_pair_lex_candidate_const_ladder]) decides alike too, and on a
       counting-up loop that needs a constant of 3 its component's constant
       is within the second rung.

   No benchmark states these: the problems and regions are what a play's
   refinement builds. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module R = PCSatCommon.RankingCheck

let oks = ref 0
let fails = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s

let valid ?(timeout = 5000) phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some timeout) ~id:None (get_fenv ())
      phi
  with
  | `Valid -> true
  | _ -> false

(* ---------- (a) the selection gate ---------- *)

(* One formula [not C_1(s_1) \/ ... \/ (phi /\ K(args, r))] over integer
   universals, every mentioned unknown of kind FN; [extra] adds unknowns of the
   given kind over two integers, [extra_formula] a formula [W(x, x)] mentioning
   the first of them. *)
let problem ?(extra = []) ?(extra_formula = false) ~vars ~phi ~key_args ~key_res
    () =
  let sort = Logic.IntTerm.SInt and old_sort = T_int.SInt in
  let consts = List.map vars ~f:(fun s -> ("C_" ^ s, s)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ old_sort ] [ Term.mk_var (tv s) old_sort ])
  in
  let key_atom =
    Formula.mk_atom
    @@ Atom.mk_pvar_app (pv "K")
         (List.map (key_args @ [ key_res ]) ~f:(fun _ -> old_sort))
         (key_args @ [ key_res ])
  in
  let body =
    Formula.or_of (skolem_lits @ [ Formula.and_of [ phi; key_atom ] ])
  in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vars ~f:(fun s -> (tv s, sort)))
  in
  let fn_sort n =
    Logic.Sort.mk_fun (List.init n ~f:(fun _ -> sort) @ [ Logic.BoolTerm.SBool ])
  in
  let fns =
    ("K", List.length key_args + 1) :: List.map consts ~f:(fun (c, _) -> (c, 1))
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map fns ~f:(fun (u, n) -> (tv u, fn_sort n))
      @ List.map extra ~f:(fun (u, _) -> (tv u, fn_sort 2)))
  in
  let kind_map =
    Map.Poly.of_alist_exn
      (List.map fns ~f:(fun (u, _) -> (tv u, Kind.FN))
      @ List.map extra ~f:(fun (u, k) -> (tv u, k)))
  in
  let params = PCSP.Params.make ~kind_map senv in
  let extra_fml =
    match extra with
    | (w, _) :: _ when extra_formula ->
        let x = Term.mk_var (tv "wx") old_sort in
        [
          ( Map.Poly.singleton (tv "wx") sort,
            Logic.ExtTerm.of_old_formula
              (Formula.mk_atom
                 (Atom.mk_pvar_app (pv w) [ old_sort; old_sort ] [ x; x ])) );
        ]
    | _ -> []
  in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas ~params
       (Set.Poly.of_list
          ((uni_senv, Logic.ExtTerm.of_old_formula body) :: extra_fml))

let valid_solution pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      valid
        (Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
        @@ Logic.ExtTerm.subst sol phi))

let outcome p =
  match MuStrat.Solver.SkolemTerms.solve p with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason -> Error reason
  | sol, _, _ -> Ok sol

(* fresh names renumbered by first occurrence, so two answers that differ
   only in the names of their bound parameters print alike *)
let normalise_names str =
  let tbl = Hashtbl.create (module String) in
  Str.global_substitute (Str.regexp "#tvar[0-9]+")
    (fun s ->
      let v = Str.matched_string s in
      match Hashtbl.find tbl v with
      | Some k -> k
      | None ->
          let k = sprintf "#p%d" (Hashtbl.length tbl) in
          Hashtbl.set tbl ~key:v ~data:k;
          k)
    str

let str_of_outcome = function
  | Error r -> "refused: " ^ r
  | Ok sol ->
      String.concat_map_list ~sep:"; " (Map.Poly.to_alist sol) ~f:(fun (k, t) ->
          Ident.name_of_tvar k ^ " := " ^ Logic.ExtTerm.str_of t)

let ivar s = Term.mk_var (tv s) T_int.SInt
let int k = T_int.mk_int (Z.of_int k)

let part_a () =
  let cases =
    [
      ( "s1 = 3, K(s1, s2)",
        [ "s1"; "s2" ],
        Formula.eq (ivar "s1") (int 3),
        [ ivar "s1" ],
        ivar "s2" );
      ( "s2 >= s1 + 1, K(s1, s2)",
        [ "s1"; "s2" ],
        Formula.geq (ivar "s2") (T_int.mk_add (ivar "s1") (int 1)),
        [ ivar "s1" ],
        ivar "s2" );
      ( "0 <= s1 <= 4 /\\ s2 = s1 - 2, K(s1, s2)",
        [ "s1"; "s2" ],
        Formula.and_of
          [
            Formula.geq (ivar "s1") (int 0);
            Formula.leq (ivar "s1") (int 4);
            Formula.eq (ivar "s2") (T_int.mk_sub (ivar "s1") (int 2));
          ],
        [ ivar "s1" ],
        ivar "s2" );
    ]
  in
  List.iter cases ~f:(fun (name, vars, phi, key_args, key_res) ->
      (* every unknown mentioned: the restriction is the identity *)
      let p = problem ~vars ~phi ~key_args ~key_res () in
      let p', removed = MuStrat.Solver.SkolemTerms.mentioned_only p in
      check
        (name ^ ": nothing removed when every unknown is mentioned")
        ((not removed) && phys_equal p p');
      let o = outcome p and o' = outcome p' in
      check
        (sprintf "%s: the same answer with and without the restriction (%s)"
           name (str_of_outcome o))
        (String.equal
           (normalise_names (str_of_outcome o))
           (normalise_names (str_of_outcome o')));
      (* an unmentioned ranking copy: refused as given, admitted restricted *)
      let q =
        problem ~extra:[ ("W", Kind.WF) ] ~vars ~phi ~key_args ~key_res ()
      in
      (match outcome q with
      | Error r ->
          check
            (name ^ ": with an unmentioned WF copy the gate refuses")
            (String.is_substring r ~substring:"not of kind FN")
      | Ok _ ->
          check (name ^ ": with an unmentioned WF copy the gate refuses") false);
      let q', removed = MuStrat.Solver.SkolemTerms.mentioned_only q in
      check (name ^ ": the unmentioned copy is removed") removed;
      check
        (name ^ ": the restricted signature has no W")
        (not (Map.Poly.mem (PCSP.Problem.senv_of q') (tv "W")));
      (match outcome q' with
      | Ok sol ->
          check
            (name
           ^ ": the restricted problem's solution is valid on the original")
            (valid_solution q sol);
          check
            (name ^ ": the restricted answer is the answer without the copy")
            (String.equal
               (normalise_names (str_of_outcome (Ok sol)))
               (normalise_names (str_of_outcome o)))
      | Error r ->
          check
            (sprintf "%s: the restricted problem is admitted (%s)" name r)
            false);
      (* a mentioned ranking copy: still refused after the restriction *)
      let m =
        problem
          ~extra:[ ("W", Kind.WF) ]
          ~extra_formula:true ~vars ~phi ~key_args ~key_res ()
      in
      let m', removed = MuStrat.Solver.SkolemTerms.mentioned_only m in
      check (name ^ ": a mentioned WF copy is kept") (not removed);
      check
        (name ^ ": a mentioned WF copy is still refused")
        (Result.is_error (outcome m')))

(* ---------- (b) dropping implied conjuncts ---------- *)

let shuffle st l =
  List.map l ~f:(fun x -> (Random.State.bits st, x))
  |> List.sort ~compare:(fun (a, _) (b, _) -> Int.compare a b)
  |> List.map ~f:snd

let equivalent a b =
  valid (Formula.mk_imply a b) && valid (Formula.mk_imply b a)

let part_b () =
  let st = Random.State.make [| 20261017 |] in
  let caught = ref 0 and trials = ref 0 in
  for trial = 1 to 40 do
    let nv = 2 + Random.State.int st 4 in
    let xs = List.init nv ~f:(fun j -> ivar (sprintf "bx%d" j)) in
    (* the independent bounds: x_j >= a_j (dir +1) or x_j <= a_j (dir -1) *)
    let bounds =
      List.map xs ~f:(fun x ->
          let a = Random.State.int st 11 - 5 in
          let up = Random.State.bool st in
          (x, a, up))
    in
    let atom_of (x, a, up) =
      if up then Formula.geq x (int a) else Formula.leq x (int a)
    in
    let base = List.map bounds ~f:atom_of in
    (* a planted conjunct: s_i x_i + s_j x_j >= s_i a_i + s_j a_j - k, with
       s = +1 for a lower bound and -1 for an upper one, implied by the two
       bounds and implying neither *)
    let planted =
      List.init
        (1 + Random.State.int st 6)
        ~f:(fun _ ->
          let i = Random.State.int st nv and j = Random.State.int st nv in
          let side (x, a, up) = if up then (x, a) else (T_int.mk_neg x, -a) in
          let ti, ai = side (List.nth_exn bounds i)
          and tj, aj = side (List.nth_exn bounds j) in
          (* strictly weaker when it repeats one bound, so no planted
             conjunct is equivalent to a needed one *)
          let k =
            if i = j then 1 + Random.State.int st 3 else Random.State.int st 4
          in
          if i = j then Formula.geq ti (int (ai - k))
          else Formula.geq (T_int.mk_add ti tj) (int (ai + aj - k)))
    in
    let conjuncts = shuffle st (base @ planted) in
    let region = Formula.and_of conjuncts in
    let result = MuStrat.MbpRegion.drop_implied ~timeout_ms:5000 region in
    let kept = Formula.conjuncts_list_of result in
    let tag =
      sprintf "trial %d (%d bounds, %d planted)" trial nv (List.length planted)
    in
    check
      (tag ^ ": the result is a sub-list of the conjuncts")
      (List.for_all kept ~f:(fun c -> List.mem conjuncts c ~equal:Stdlib.( = )));
    check
      (tag ^ ": the result is equivalent to the region (Z3)")
      (equivalent region result);
    check
      (tag ^ ": the result is exactly the independent bounds")
      (List.length kept = nv
      && List.for_all base ~f:(fun c -> List.mem kept c ~equal:Stdlib.( = )));
    (* the mutant: one needed conjunct dropped as well *)
    incr trials;
    let victim = Random.State.int st nv in
    let mutant =
      Formula.and_of
        (List.filter kept ~f:(fun c ->
             not (Stdlib.( = ) c (List.nth_exn base victim))))
    in
    if not (equivalent region mutant) then incr caught
  done;
  check
    (sprintf "a mutant dropping a needed conjunct is caught (%d of %d)" !caught
       !trials)
    (!caught = !trials);
  (* the injected oracle is the only judge: a lying one that calls everything
     implied leaves one conjunct, which the equivalence test refuses *)
  let x = ivar "lx" and y = ivar "ly" in
  let region =
    Formula.and_of [ Formula.geq x (int 0); Formula.leq y (int 3) ]
  in
  let lied = MuStrat.MbpRegion.drop_implied ~implies:(fun _ _ -> true) region in
  check "a lying oracle's result is caught by the equivalence test"
    (not (equivalent region lied));
  (* a single conjunct is returned as it is *)
  let one = Formula.geq x (int 0) in
  check "a one-conjunct region is returned unchanged"
    (phys_equal (MuStrat.MbpRegion.drop_implied one) one)

(* ---------- (c) small coefficient bounds first ---------- *)

let var (v, s) = Term.mk_var v s

let num s k =
  if Term.is_real_sort s then T_real.mk_real (Q.of_int k)
  else T_int.mk_int (Z.of_int k)

let num_z s z =
  if Term.is_real_sort s then T_real.mk_real (Q.of_bigint z) else T_int.mk_int z

let add s a b =
  if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b

let sub s a b =
  if Term.is_real_sort s then T_real.mk_rsub a b else T_int.mk_sub a b

let mul s k t =
  if Term.is_real_sort s then T_real.mk_rmul (num_z s k) t
  else T_int.mk_mul (num_z s k) t

let names s pre k =
  List.init k ~f:(fun j -> (Ident.Tvar (sprintf "%s%d" pre (j + 1)), s))

let apply s (cs, c0) ts =
  List.fold2_exn cs ts ~init:(num_z s c0) ~f:(fun acc c t ->
      add s acc (mul s c (var t)))

(* the conditions [lex_ranking] asks of [fs] on [region] *)
let satisfies s xs ys fs region =
  List.existsi fs ~f:(fun i fi ->
      let fx = apply s fi xs and fy = apply s fi ys in
      valid
        (Formula.mk_imply region
           (Formula.and_of
              (Formula.geq fx (num s 0)
              :: Formula.geq (sub s fx fy) (num s 1)
              :: List.map (List.take fs i) ~f:(fun fl ->
                  Formula.geq (apply s fl xs) (apply s fl ys))))))

let region st s xs ys =
  let n = List.length xs in
  let x j = var (List.nth_exn xs j) and y j = var (List.nth_exn ys j) in
  let rnd k = Random.State.int st k in
  match rnd 4 with
  | 0 ->
      Formula.and_of
        (List.map (xs @ ys) ~f:(fun v -> Formula.eq (var v) (num s (rnd 9 - 4))))
  | _ ->
      let p = rnd n in
      let lo = rnd 5 - 2 in
      let main =
        match rnd 4 with
        | 0 ->
            [
              Formula.geq (x p) (num s lo);
              Formula.leq (y p) (sub s (x p) (num s (1 + rnd 3)));
            ]
        | 1 ->
            [
              Formula.geq (x p) (num s (1 + rnd 3));
              Formula.leq (mul s (Z.of_int 2) (y p)) (x p);
            ]
        | 2 ->
            let q = rnd n in
            [
              Formula.geq (add s (x p) (x q)) (num s lo);
              Formula.eq (y p) (sub s (x p) (num s 1));
            ]
        | _ ->
            [
              Formula.geq (x p) (num s lo);
              Formula.eq (y p) (add s (x p) (num s (rnd 2)));
            ]
      in
      let others =
        List.concat
          (List.init n ~f:(fun j ->
               if j = p then []
               else
                 match rnd 3 with
                 | 0 -> []
                 | 1 -> [ Formula.eq (y j) (add s (x j) (num s (rnd 5 - 2))) ]
                 | _ ->
                     [ Formula.leq (y j) (mul s (Z.of_int (1 + rnd 3)) (x j)) ]))
      in
      Formula.and_of (main @ others)

let within b fs =
  List.for_all fs ~f:(fun (cs, _) ->
      List.for_all cs ~f:(fun c -> Z.(leq (abs c) (of_int b))))

let small_first ~n rows =
  let asked = Hashtbl.Poly.create () in
  let bounded b =
    let r =
      R.lex_ranking ~timeout_ms:5000 ~rational:true ~integral:true
        ~coef_bound:(Z.of_int b) ~depth:3 ~n rows
    in
    Hashtbl.set asked ~key:b ~data:r;
    r
  in
  let r =
    R.lex_ranking_small_first ~bounded ~bounds:[ 1; 2; 3 ]
      ~unbounded:(fun () -> R.lex_ranking ~timeout_ms:5000 ~depth:3 ~n rows)
      ~depth:3 ~n rows
  in
  (r, asked)

let part_c () =
  let st = Random.State.make [| 20261017 |] in
  let tags = Array.create ~len:4 0 in
  for trial = 1 to 60 do
    let s = if trial % 4 = 0 then T_real.SReal else T_int.SInt in
    let n = 1 + Random.State.int st 3 in
    let xs = names s "cx" n and ys = names s "cy" n in
    let m = 1 + Random.State.int st 4 in
    let regions = List.init m ~f:(fun _ -> region st s xs ys) in
    let read =
      List.filter_map regions ~f:(fun phi ->
          Option.map (R.region_rows xs ys phi) ~f:(fun rows -> (phi, rows)))
    in
    let rows = List.map read ~f:snd in
    if not (List.is_empty rows) then (
      let tag =
        sprintf "trial %d (n=%d, %d region(s))" trial n (List.length rows)
      in
      let unb = R.lex_ranking ~timeout_ms:5000 ~depth:3 ~n rows in
      let r, asked = small_first ~n rows in
      check
        (tag ^ ": small-first finds a ranking whenever the unbounded one does")
        (Option.is_none unb || Option.is_some r);
      Option.iter r ~f:(fun (b, fs) ->
          tags.(match b with Some b -> b - 1 | None -> 3) <-
            tags.(match b with Some b -> b - 1 | None -> 3) + 1;
          check
            (tag ^ ": its components satisfy every region's conditions")
            (List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi));
          match b with
          | Some b ->
              check
                (sprintf "%s: every coefficient within the bound %d" tag b)
                (within b fs);
              check
                (sprintf "%s: no bound below %d found components" tag b)
                (List.for_all
                   (List.init (b - 1) ~f:(( + ) 1))
                   ~f:(fun b' ->
                     match Hashtbl.find asked b' with
                     | Some None -> true
                     | _ -> false))
          | None ->
              check
                (tag ^ ": unbounded only after every bound failed")
                (List.for_all [ 1; 2; 3 ] ~f:(fun b' ->
                     match Hashtbl.find asked b' with
                     | Some None -> true
                     | _ -> false))))
  done;
  printf
    "small-first answers: bound 1 %d, bound 2 %d, bound 3 %d, unbounded %d\n"
    tags.(0) tags.(1) tags.(2) tags.(3);
  (* the warehouse shape: energy falls by 61/64 from a non-negative value *)
  let s = T_real.SReal in
  let xs = names s "we" 1 and ys = names s "wf" 1 in
  let e = var (List.hd_exn xs) and e' = var (List.hd_exn ys) in
  let phi =
    Formula.and_of
      [
        Formula.geq e (num s 0);
        Formula.leq e' (T_real.mk_rsub e (T_real.mk_real (Q.of_ints 61 64)));
      ]
  in
  match R.region_rows xs ys phi with
  | None -> check "the warehouse region is read" false
  | Some rows -> (
      match fst (small_first ~n:1 [ rows ]) with
      | Some (Some 2, ([ ([ c ], _) ] as fs)) ->
          check
            (sprintf "the warehouse region is ranked at bound 2 by %s"
               (R.str_of_components fs))
            (Z.equal c (Z.of_int 2) && satisfies s xs ys fs phi)
      | Some (b, fs) ->
          check
            (sprintf "the warehouse region is ranked at bound 2 (got %s at %s)"
               (R.str_of_components fs)
               (match b with Some b -> string_of_int b | None -> "none"))
            false
      | None -> check "the warehouse region is ranked" false)

let part_d () =
  let st = Random.State.make [| 20261030 |] in
  let found = ref 0 in
  for trial = 1 to 60 do
    let s = T_int.SInt in
    let n = 1 + Random.State.int st 3 in
    let xs = names s "dx" n and ys = names s "dy" n in
    let m = 1 + Random.State.int st 4 in
    let regions = List.init m ~f:(fun _ -> region st s xs ys) in
    let read =
      List.filter_map regions ~f:(fun phi ->
          Option.map (R.region_rows xs ys phi) ~f:(fun rows -> (phi, rows)))
    in
    let rows = List.map read ~f:snd in
    if not (List.is_empty rows) then (
      let tag =
        sprintf "trial %d (n=%d, %d region(s))" trial n (List.length rows)
      in
      let plain =
        R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~depth:3 ~n rows
      in
      let cf =
        R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~const_first:[ Z.one ]
          ~depth:3 ~n rows
      in
      let ladder =
        R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one
          ~const_first:[ Z.one; Z.of_int 5 ] ~depth:3 ~n rows
      in
      check
        (tag ^ ": const-first finds components exactly when the plain one does")
        (Bool.equal (Option.is_some plain) (Option.is_some cf));
      check
        (tag ^ ": the two-rung ladder finds components exactly when the plain one does")
        (Bool.equal (Option.is_some plain) (Option.is_some ladder));
      Option.iter ladder ~f:(fun fs ->
          check
            (tag ^ ": ladder components satisfy every region's conditions")
            (List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi)));
      Option.iter cf ~f:(fun fs ->
          incr found;
          check
            (tag ^ ": const-first components satisfy every region's conditions")
            (List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi))))
  done;
  printf "const-first answers: %d\n" !found;
  (* the nested loop's inner step, as read from plays that kept acc <= 34:
     positions (acc, j) *)
  let s = T_int.SInt in
  let xs = names s "na" 2 and ys = names s "nb" 2 in
  let x j = var (List.nth_exn xs j) and y j = var (List.nth_exn ys j) in
  let phi =
    Formula.and_of
      [
        Formula.leq (T_int.mk_add (x 1) (num s 1)) (x 0);
        Formula.leq (x 0) (num s 34);
        Formula.eq (y 0) (x 0);
        Formula.eq (y 1) (T_int.mk_add (x 1) (num s 1));
      ]
  in
  (match R.region_rows xs ys phi with
  | None -> check "the nested-loop region is read" false
  | Some rows -> (
      match
        R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~const_first:[ Z.one ]
          ~depth:3 ~n:2 [ rows ]
      with
      | Some fs ->
          check
            (sprintf "the nested-loop region is ranked with a small constant by %s"
               (R.str_of_components fs))
            (List.for_all fs ~f:(fun (_, c0) -> Z.(leq (abs c0) one))
            && satisfies s xs ys fs phi)
      | None -> check "the nested-loop region is ranked" false));
  (* a counting-up loop [x <= 3, x' = x + 1] at unit coefficients needs a
     constant of at least 3 ([3 - x]): the first rung finds nothing, the
     literal rung 5 does, and the component's constant is within it *)
  let xs = names s "ua" 1 and ys = names s "ub" 1 in
  let phi =
    Formula.and_of
      [
        Formula.leq (var (List.hd_exn xs)) (num s 3);
        Formula.eq (var (List.hd_exn ys)) (T_int.mk_add (var (List.hd_exn xs)) (num s 1));
      ]
  in
  (match R.region_rows xs ys phi with
  | None -> check "the counting-up region is read" false
  | Some rows -> (
      check "the first rung alone does not bound the counting-up ranking"
        (Option.is_none
           (R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one
              ~const_bound:Z.one ~depth:1 ~n:1 [ rows ]));
      match
        R.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one
          ~const_first:(R.const_ladder ~first:Z.one ~literal:(Z.of_int 5) ())
          ~depth:1 ~n:1 [ rows ]
      with
      | Some fs ->
          check
            (sprintf "the counting-up region is ranked within the literal rung by %s"
               (R.str_of_components fs))
            (List.for_all fs ~f:(fun (_, c0) -> Z.(leq (abs c0) (of_int 5)))
            && satisfies s xs ys fs phi)
      | None -> check "the counting-up region is ranked under the ladder" false));
  check "the ladder skips a literal rung not above the first"
    (List.equal Z.equal (R.const_ladder ~first:Z.one ~literal:Z.one ()) [ Z.one ]
    && List.equal Z.equal
         (R.const_ladder ~first:Z.one ~literal:(Z.of_int 7) ())
         [ Z.one; Z.of_int 7 ]);
  check "the largest literal of [x <= 3 /\\ x' = x - 285] is 285"
    (Z.equal
       (R.largest_literal
          [
            Formula.and_of
              [
                Formula.leq (var (List.hd_exn xs)) (num s 3);
                Formula.eq (var (List.hd_exn ys))
                  (T_int.mk_sub (var (List.hd_exn xs)) (num s 285));
              ];
          ])
       (Z.of_int 285))

let () =
  part_a ();
  part_b ();
  part_c ();
  part_d ();
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
