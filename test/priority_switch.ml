(* The parity reduction's priority switch: a component with no greatest
   fixpoint may start with alternation depth's priorities and move to its
   loop-hierarchy priorities during the search.  What is checked, on a muCLP
   with a nested-loop component {Q, R} (Q the outer loop, entered by the
   query; R the inner one, calling itself and returning to Q) and a flat one
   {P} (one self-recursive least fixpoint):

   1. With the switch configured, a family's initial priorities, component
      count, accepting set and unknown names are exactly those of the
      reduction without loop levels, and its switch's target is exactly the
      priorities of the reduction with loop levels from the start.
   2. The flat component, whose two priority functions coincide, carries no
      switch.
   3. The switch is taken once: the first call takes it and changes the
      active priorities, every later call finds it taken.
   4. The switch's contract on the nested component: every closed walk over
      the family's call edges up to length 6 has a rejecting least priority
      under the initial priorities exactly when it has one under the target.
   5. [Kind.drop_priority_switches], which the second primal of
      [alternation_depth_primal] applies to the switch reduction: it reports
      a switch, leaves none, keeps every family's initial priorities (those
      of alternation depth), keeps one family record per family, and returns
      a map without switches unchanged.

   6. [First_rankable_shape_failure] builds the same families as
      [First_shape_failure] (initial priorities, target, which families carry
      a switch), with the gate [Rankable_shape_failure] where
      [First_shape_failure] has [Any_shape_failure]; the gate is read by the
      template, which this test does not run.

   7. [Reduction_unless_unrankable] builds [Reduction]'s families (the same
      family names, unknowns' names and initial priorities), and carries a
      switch exactly on the families where [First_shape_failure] does, with
      the two priority functions exchanged (initial: the loop levels; target:
      alternation depth's) and the gate [Unrankable_at_start]; the gate is
      read by the template, which this test does not run.

   8. [loop_levels_self_loops], on a variant whose outer loop Q also calls
      itself: Q takes one level more (priority 3), the self-calling
      innermost loop R and the lone self-loop P keep theirs (3 and 1), and
      every closed walk up to length 6 is refuted exactly when it is under
      the plain loop levels.

   9. [loop_levels_self_loops_root = Root_raised_unless_nested_raised]: on
      check 8's input (no nested head is raised) it gives [Root_raised]'s
      priorities; on a nest Q > R > S whose middle head R calls itself and
      shares its node with S, R is raised, so the outermost head Q keeps its
      level as under [Root_kept], and Q is below [Root_raised]'s; every closed
      walk up to length 6 is refuted exactly when it is under the plain loop
      levels.

   Exit status 0 when every check holds.  Run from the repository root. *)
open Core
open Ast

let text =
  {|Q 0 0 /\ P 0
s.t.
Q (i: int) (j: int): bool =mu i >= 10 \/ R i 0;
R (i: int) (j: int): bool =mu (j >= 10 /\ Q (i + 1) 0) \/ (j < 10 /\ R i (j + 1));
P (x: int): bool =mu x <= 0 \/ P (x - 1);
|}

(* for check 8: Q, the outer loop, also calls itself directly *)
let text8 =
  {|Q 0 0 /\ P 0
s.t.
Q (i: int) (j: int): bool =mu i >= 10 \/ (j < 0 /\ Q (i + 1) j) \/ (j >= 0 /\ R i 0);
R (i: int) (j: int): bool =mu (j >= 10 /\ Q (i + 1) 0) \/ (j < 10 /\ R i (j + 1));
P (x: int): bool =mu x <= 0 \/ P (x - 1);
|}

(* for check 9: the middle loop R also calls itself and shares its node with
   the innermost loop S *)
let text9 =
  {|Q 0 0 0
s.t.
Q (i: int) (j: int) (k: int): bool =mu i >= 10 \/ (j < 0 /\ Q (i + 1) j k) \/ (j >= 0 /\ R i 0 0);
R (i: int) (j: int) (k: int): bool =mu (j >= 10 /\ Q (i + 1) 0 0) \/ (j < 10 /\ k < 0 /\ R i (j + 1) k) \/ (j < 10 /\ k >= 0 /\ S i j 0);
S (i: int) (j: int) (k: int): bool =mu (k >= 10 /\ R i (j + 1) 0) \/ (k < 10 /\ S i j (k + 1));
|}

let failures = ref 0

let check what ok =
  printf "%s: %s\n" (if ok then "ok" else "FAILED") what;
  if not ok then incr failures

let reduce_map ?(loop_levels_self_loops = false)
    ?(loop_levels_self_loops_root = MuCLP.Reducer.Config.Root_raised)
    ~loop_levels ~loop_levels_from muclp =
  let module R = MuCLP.Reducer.Make (struct
    let config =
      MuCLP.Reducer.Config.
        {
          verbose = false;
          use_dwf = false;
          reduction =
            Parity_progress_measure
              {
                use_scc = true;
                alternation_depth = true;
                pack_rank_components = true;
                loop_levels;
                loop_levels_packed = true;
                loop_levels_per_node = false;
                loop_levels_self_loops;
                loop_levels_self_loops_root;
                loop_levels_from;
              };
        }
  end) in
  let _, (_, kind_map) =
    R.elim_mu muclp (Map.Poly.empty, Map.Poly.empty)
  in
  kind_map

(* the families by name, each with its unknowns' names and tag pairs *)
let families (kind_map : Kind.map) =
  Map.Poly.fold kind_map ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
      match data with
      | Kind.Parity (nwf, lr) ->
          Map.Poly.update acc (Ident.name_of_tvar nwf.Kind.name) ~f:(function
            | None -> (nwf, [ (Ident.name_of_tvar key, lr) ])
            | Some (n, l) -> (n, (Ident.name_of_tvar key, lr) :: l))
      | _ -> acc)

let reduce ~loop_levels ~loop_levels_from muclp =
  families (reduce_map ~loop_levels ~loop_levels_from muclp)

let same_priorities ((m1, s1, t1, a1) : Kind.priorities)
    ((m2, s2, t2, a2) : Kind.priorities) =
  m1 = m2
  && Map.Poly.equal Int.equal s1 s2
  && Set.equal a1 a2
  && List.for_all (List.init (m1 + 3) ~f:Fn.id) ~f:(fun i -> t1 i = t2 i)

(* equal as the template and the labeler read them: the component count and,
   per tag, the priority and whether it accepts *)
let same_reading ((m1, s1, _, a1) : Kind.priorities)
    ((m2, s2, _, a2) : Kind.priorities) =
  m1 = m2
  && Map.Poly.equal Int.equal s1 s2
  && Map.Poly.for_all s1 ~f:(fun p -> Bool.equal (Set.mem a1 p) (Set.mem a2 p))

let initial (nwf : Kind.nwf) : Kind.priorities =
  (nwf.max_pri, nwf.sigma, nwf.trunc, nwf.acc_set)

let names fam =
  List.sort ~compare:String.compare (List.map (snd fam) ~f:fst)

(* every closed walk of length 1..[n] over [edges], as its list of vertices *)
let closed_walks edges n =
  let succs v =
    List.filter_map edges ~f:(fun (a, b) ->
        if Ident.tvar_equal a v then Some b else None)
  in
  let starts =
    List.dedup_and_sort ~compare:Ident.tvar_compare (List.map edges ~f:fst)
  in
  let rec extend walk last k =
    (if Ident.tvar_equal last (List.hd_exn (List.rev walk)) && k > 0 then
       [ walk ]
     else [])
    @
    if k >= n then []
    else List.concat_map (succs last) ~f:(fun s -> extend (walk @ [ s ]) s (k + 1))
  in
  List.concat_map starts ~f:(fun s ->
      List.filter_map (extend [ s ] s 0) ~f:(fun w ->
          (* drop the repeated start *)
          Some (List.tl_exn w)))

let refutes ((_, sigma, _, acc) : Kind.priorities) walk =
  let least =
    List.fold walk ~init:Int.max_value ~f:(fun m v ->
        min m (Map.Poly.find_exn sigma v))
  in
  not (Set.mem acc least)

let () =
  let muclp =
    match MuCLP.Util.from_string ~print:(fun _ -> ()) text with
    | Ok muclp -> muclp
    | Error e -> failwith (Error.to_string_hum e)
  in
  let ad = reduce ~loop_levels:false ~loop_levels_from:Reduction muclp in
  let loop = reduce ~loop_levels:true ~loop_levels_from:Reduction muclp in
  let sw = reduce ~loop_levels:true ~loop_levels_from:First_shape_failure muclp in
  check "three reductions give the same families"
    (List.equal String.equal (Map.Poly.keys ad) (Map.Poly.keys sw)
    && List.equal String.equal (Map.Poly.keys loop) (Map.Poly.keys sw));
  let switched_families = ref 0 in
  Map.Poly.iteri sw ~f:(fun ~key ~data:((nwf, _) as fam) ->
      let ad_nwf, _ = Map.Poly.find_exn ad key in
      let loop_nwf, _ = Map.Poly.find_exn loop key in
      check
        (sprintf "%s: initial priorities are alternation depth's" key)
        (same_priorities (initial nwf) (initial ad_nwf));
      check
        (sprintf "%s: unknown names are alternation depth's" key)
        (List.equal String.equal (names fam) (names (Map.Poly.find_exn ad key)));
      match nwf.Kind.priority_switch with
      | None ->
          check
            (sprintf "%s: no switch exactly when the two read alike" key)
            (same_reading (initial ad_nwf) (initial loop_nwf))
      | Some { target; _ } ->
          incr switched_families;
          check
            (sprintf "%s: a switch exactly when the two read differently" key)
            (not (same_reading (initial ad_nwf) (initial loop_nwf)));
          check
            (sprintf "%s: the switch's target is the loop levels" key)
            (same_priorities target (initial loop_nwf));
          check
            (sprintf "%s: active priorities before the switch are the initial"
               key)
            (same_priorities (Kind.active_priorities nwf) (initial nwf));
          let first = Kind.take_priority_switch nwf in
          let second = Kind.take_priority_switch nwf in
          check (sprintf "%s: the switch is taken once" key) (first && not second);
          check
            (sprintf "%s: active priorities after the switch are the target" key)
            (same_priorities (Kind.active_priorities nwf) target);
          let edges = List.map (snd fam) ~f:snd in
          let walks = closed_walks edges 6 in
          let disagree =
            List.filter walks ~f:(fun w ->
                Bool.(refutes (initial nwf) w <> refutes target w))
          in
          check
            (sprintf
               "%s: %d closed walks up to length 6, refuted alike under both"
               key (List.length walks))
            (List.length walks > 0 && List.is_empty disagree));
  check "exactly one family (the nested one) carries a switch"
    (!switched_families = 1);
  let sw_map =
    reduce_map ~loop_levels:true ~loop_levels_from:First_shape_failure muclp
  in
  let dropped, had = Kind.drop_priority_switches sw_map in
  check "dropping reports the switch" had;
  let dropped_fams = families dropped in
  check "no family keeps a switch after dropping"
    (Map.Poly.for_all dropped_fams ~f:(fun (nwf, _) ->
         Option.is_none nwf.Kind.priority_switch));
  check "after dropping, every family reads as alternation depth's"
    (Map.Poly.for_alli dropped_fams ~f:(fun ~key ~data:(nwf, _) ->
         same_priorities (initial nwf) (initial (fst (Map.Poly.find_exn ad key)))));
  check "after dropping, the relations of a family share one record"
    (Map.Poly.for_all dropped_fams ~f:(fun (_, rels) ->
         let records =
           List.map rels ~f:(fun (name, _) ->
               match Map.Poly.find_exn dropped (Ident.Tvar name) with
               | Kind.Parity (nwf, _) -> nwf
               | _ -> assert false)
         in
         List.for_all records ~f:(fun r -> phys_equal r (List.hd_exn records))));
  let ad_map = reduce_map ~loop_levels:false ~loop_levels_from:Reduction muclp in
  let ad_dropped, ad_had = Kind.drop_priority_switches ad_map in
  check "a map without switches is returned unchanged"
    ((not ad_had)
    && Map.Poly.equal phys_equal ad_map ad_dropped);
  let swr =
    reduce ~loop_levels:true ~loop_levels_from:First_rankable_shape_failure
      muclp
  in
  let sw0 = reduce ~loop_levels:true ~loop_levels_from:First_shape_failure muclp in
  check "the rankable variant builds the same families, gated"
    (List.equal String.equal (Map.Poly.keys swr) (Map.Poly.keys sw0)
    && Map.Poly.for_alli swr ~f:(fun ~key ~data:(nwf, _) ->
           let nwf0, _ = Map.Poly.find_exn sw0 key in
           same_priorities (initial nwf) (initial nwf0)
           &&
           match (nwf.Kind.priority_switch, nwf0.Kind.priority_switch) with
           | None, None -> true
           | Some s, Some s0 ->
               same_priorities s.target s0.target
               && Stdlib.( = ) s.gate Kind.Rankable_shape_failure
               && Stdlib.( = ) s0.gate Kind.Any_shape_failure
           | _ -> false));
  let un =
    reduce ~loop_levels:true ~loop_levels_from:Reduction_unless_unrankable
      muclp
  in
  let st = reduce ~loop_levels:true ~loop_levels_from:Reduction muclp in
  check "the unrankable-at-start variant builds Reduction's families"
    (List.equal String.equal (Map.Poly.keys un) (Map.Poly.keys st)
    && Map.Poly.for_alli un ~f:(fun ~key ~data:((nwf, _) as fam) ->
           let ((nwf_st, _) as fam_st) = Map.Poly.find_exn st key in
           List.equal String.equal (names fam) (names fam_st)
           && same_priorities (initial nwf) (initial nwf_st)));
  check "the unrankable-at-start variant switches where the switch does, \
         towards alternation depth"
    (Map.Poly.for_alli un ~f:(fun ~key ~data:(nwf, _) ->
         let nwf0, _ = Map.Poly.find_exn sw0 key in
         match (nwf.Kind.priority_switch, nwf0.Kind.priority_switch) with
         | None, None -> true
         | Some s, Some s0 ->
             same_priorities s.target (initial nwf0)
             && same_priorities (initial nwf) s0.target
             && Stdlib.( = ) s.gate Kind.Unrankable_at_start
             && not (Stdlib.Atomic.get s.switched)
         | _ -> false)
    && Map.Poly.exists un ~f:(fun (nwf, _) ->
           Option.is_some nwf.Kind.priority_switch));
  (* 8. [loop_levels_self_loops]: a self-calling head that shares its node
     takes the level below its node's; a lone self-loop and a self-calling
     innermost loop keep theirs *)
  let muclp8 =
    match MuCLP.Util.from_string ~print:(fun _ -> ()) text8 with
    | Ok muclp -> muclp
    | Error e -> failwith (Error.to_string_hum e)
  in
  let plain = reduce ~loop_levels:true ~loop_levels_from:Reduction muclp8 in
  let selfl =
    families
      (reduce_map ~loop_levels_self_loops:true ~loop_levels:true
         ~loop_levels_from:Reduction muclp8)
  in
  let pri fams name =
    Map.Poly.fold fams ~init:None ~f:(fun ~key:_ ~data:(nwf, _) acc ->
        match Map.Poly.find nwf.Kind.sigma (Ident.Tvar name) with
        | Some p -> Some (p, nwf.Kind.max_pri)
        | None -> acc)
  in
  check "self_loops: Q (self-calling, shares its node) 3, R (self-calling \
         innermost) 3, P (lone self-loop) 1; plain levels 1, 3, 1"
    (Stdlib.( = )
       (List.map [ "Q"; "R"; "P" ] ~f:(pri selfl))
       [ Some (3, 2); Some (3, 2); Some (1, 1) ]
    && Stdlib.( = )
         (List.map [ "Q"; "R"; "P" ] ~f:(pri plain))
         [ Some (1, 2); Some (3, 2); Some (1, 1) ]);
  check "self_loops: every closed walk up to length 6 is refuted exactly when \
         it is under the plain loop levels"
    (List.equal String.equal (Map.Poly.keys selfl) (Map.Poly.keys plain)
    && Map.Poly.for_alli selfl ~f:(fun ~key ~data:((nwf, _) as fam) ->
           let nwf_p, _ = Map.Poly.find_exn plain key in
           let walks = closed_walks (List.map (snd fam) ~f:snd) 6 in
           (not (List.is_empty walks))
           && List.for_all walks ~f:(fun w ->
                  Bool.equal (refutes (initial nwf) w)
                    (refutes (initial nwf_p) w))));
  (* 9. [Root_raised_unless_nested_raised]: the outermost head is raised
     exactly when no nested head is *)
  let muclp9 =
    match MuCLP.Util.from_string ~print:(fun _ -> ()) text9 with
    | Ok muclp -> muclp
    | Error e -> failwith (Error.to_string_hum e)
  in
  let with_root root muclp =
    families
      (reduce_map ~loop_levels_self_loops:true
         ~loop_levels_self_loops_root:root ~loop_levels:true
         ~loop_levels_from:Reduction muclp)
  in
  let pris fams = List.map [ "Q"; "R"; "S" ] ~f:(pri fams) in
  let unl8 =
    with_root MuCLP.Reducer.Config.Root_raised_unless_nested_raised muclp8
  in
  check "self_loops_root unless nested: no nested head raised -> Root_raised's \
         priorities"
    (Stdlib.( = )
       (List.map [ "Q"; "R"; "P" ] ~f:(pri unl8))
       (List.map [ "Q"; "R"; "P" ] ~f:(pri selfl)));
  let plain9 = reduce ~loop_levels:true ~loop_levels_from:Reduction muclp9 in
  let raised9 = with_root MuCLP.Reducer.Config.Root_raised muclp9 in
  let kept9 = with_root MuCLP.Reducer.Config.Root_kept muclp9 in
  let unl9 =
    with_root MuCLP.Reducer.Config.Root_raised_unless_nested_raised muclp9
  in
  let q_below a b =
    match (pri a "Q", pri b "Q") with
    | Some (p, _), Some (p', _) -> p < p'
    | _ -> false
  in
  check "self_loops_root unless nested: R raised -> Q kept (Root_kept's \
         priorities), below Root_raised's Q"
    (Stdlib.( = ) (pris unl9) (pris kept9)
    && (not (Stdlib.( = ) (pris unl9) (pris raised9)))
    && q_below unl9 raised9
    && List.for_all [ "Q"; "R"; "S" ] ~f:(fun n ->
           Option.is_some (pri unl9 n)));
  check "self_loops_root unless nested: every closed walk up to length 6 is \
         refuted exactly when it is under the plain loop levels"
    (List.for_all [ (unl9, plain9); (raised9, plain9); (kept9, plain9) ]
       ~f:(fun (cand, base) ->
         List.equal String.equal (Map.Poly.keys cand) (Map.Poly.keys base)
         && Map.Poly.for_alli cand ~f:(fun ~key ~data:((nwf, _) as fam) ->
                let nwf_p, _ = Map.Poly.find_exn base key in
                let walks = closed_walks (List.map (snd fam) ~f:snd) 6 in
                (not (List.is_empty walks))
                && List.for_all walks ~f:(fun w ->
                       Bool.equal (refutes (initial nwf) w)
                         (refutes (initial nwf_p) w)))));
  if !failures > 0 then (
    printf "%d check(s) failed\n" !failures;
    exit 1)
  else printf "all checks passed\n"
