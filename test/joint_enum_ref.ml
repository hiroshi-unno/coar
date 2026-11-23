(* The reference test/joint_enum_exact.ml compares [ClauseOld.condense_pure] with, made of two
   verbatim copies of earlier code:
   - [joint_atom_seeds] as it was before the joint enumeration compiled its atom matches,
     remembered the images of dropped atoms, read the pure part's disjuncts through a variable
     index and numbered its variables: the enumeration that names every variable and compares
     predicates, symbols and sorts at every match;
   - [condense_pure] as it was just before the enumeration was moved to variable numbers and its
     seeds handed on as [ClauseOld.joint_seed] (2026-11-01), so it already charges the
     merge-pattern prune's normalisations to the budgets, as the current one does; it calls the
     [joint_atom_seeds] above, whose seeds have the shape it reads.
   So the two differ in how the closures are enumerated and handed on, and in nothing that is
   meant to change a result or a count.  The helpers both use (the profile, the keys, the bags)
   are [ClauseOld]'s own. *)
[@@@warning "-26-27-32-33-35"]

open Core
open Common.Ext
open Common.Combinator
open Ast
open LogicOld
open ClauseOld

let joint_atom_seeds ~unknowns ~max_seeds ?(closure_steps = 2_000) ?(pure = [])
    ?(doomed = fun _ -> false) ~f ps ns =
  let same a b = try Stdlib.(a = b) with Invalid_argument _ -> false in
  let lits =
    List.map (Set.to_list ps) ~f:(fun a -> (true, a))
    @ List.map (Set.to_list ns) ~f:(fun a -> (false, a))
  in
  let lits = Array.of_list lits in
  let nl = Array.length lits in
  let pred_of = function
    | Atom.App (Predicate.Var (p, _), _, _) -> Some (Ident.name_of_pvar p)
    | _ -> None
  in
  let key i =
    let pos, a = lits.(i) in
    Option.map (pred_of a) ~f:(fun p -> (pos, p))
  in
  let keys = Array.init nl ~f:key in
  let tvs = Array.map lits ~f:(fun (_, a) -> Atom.tvs_of a) in
  let same_key i j =
    match (keys.(i), keys.(j)) with
    | Some k1, Some k2 -> Stdlib.(k1 = k2)
    | _ -> false
  in
  let verify (dropped, (sigma, fixed)) =
    let kept =
      List.filter (List.init nl ~f:Fn.id) ~f:(fun k -> not (Set.mem dropped k))
    in
    let sub_atom a =
      let m =
        Set.fold (Atom.term_sort_env_of a) ~init:Map.Poly.empty
          ~f:(fun acc (x, s) ->
            match Map.Poly.find sigma x with
            | Some y -> Map.Poly.set acc ~key:x ~data:(Term.mk_var y s)
            | None -> acc)
      in
      Atom.subst m a
    in
    (not (Map.Poly.is_empty sigma))
    && (not
          (Map.Poly.existsi sigma ~f:(fun ~key ~data:_ ->
               Set.mem fixed key || Set.mem unknowns key)))
    && List.for_all kept ~f:(fun k ->
           not (Set.exists tvs.(k) ~f:(fun x -> Map.Poly.mem sigma x)))
    && Set.for_all dropped ~f:(fun k ->
           let pos, a = lits.(k) in
           let a' = sub_atom a in
           List.exists kept ~f:(fun j ->
               let pos', b = lits.(j) in
               Bool.(pos = pos') && same a' b))
  in
  let to_seed (dropped, (sigma, fixed)) =
    let pick pos =
      Set.Poly.of_list
        (List.filter_map (Set.to_list dropped) ~f:(fun k ->
             if Bool.(fst lits.(k) = pos) then Some (snd lits.(k)) else None))
    in
    (pick true, pick false, Map.Poly.to_alist sigma, Set.to_list fixed)
  in
  (* [linked k sigma fixed]: atom [k] has a variable that is neither bound
     nor fixed and shares a disjunct of the pure part with a bound variable.
     Such an atom is not forced into the closure, but if it stays, that
     variable stays read by an atom and the disjunct's image keeps it: a copy
     of a callee precondition applied at a copied argument that a linking
     equation ties to the bound variables is only dropped together with the
     rest of its copy. *)
  let linked k (sigma, fixed) =
    let free = Set.filter tvs.(k) ~f:(fun x ->
        (not (Map.Poly.mem sigma x)) && not (Set.mem fixed x))
    in
    (not (Set.is_empty free))
    && List.exists pure ~f:(fun vs ->
           Set.exists vs ~f:(fun x -> Map.Poly.mem sigma x)
           && not (Set.are_disjoint vs free))
  in
  let steps = ref 0 in
  (* a depth-first search over the closures of the seed [i -> j]: an atom
     mentioning a bound variable must be dropped, onto a kept image of its
     predicate and polarity (each image tried in turn: the first that fits is
     not always the one the rest agrees with, a callee precondition applied
     at several arguments offering several of one shape); an atom [linked]
     to the bound variables is first tried dropped, then kept.  Each complete
     closure that passes [verify] is handed to [f], and the search goes on
     when [f] answers [None].  At most [closure_steps] atom matches per
     seed. *)
  let close i j =
    match
      joint_match_atom ~unknowns (Map.Poly.empty, Set.Poly.empty) (snd lits.(i))
        (snd lits.(j))
    with
    | None -> None
    | Some st ->
        steps := 0;
        let images c dropped st k =
          List.find_map (List.init nl ~f:Fn.id) ~f:(fun d ->
              if
                d = c || Set.mem dropped d || (not (same_key c d))
                || !steps >= closure_steps
              then None
              else (
                incr steps;
                match joint_match_atom ~unknowns st (snd lits.(c)) (snd lits.(d)) with
                | None -> None
                | Some st' -> k st'))
        in
        let rec loop dropped keep ((sigma, _) as st) =
          if doomed st then None else
          let dom_hit k =
            Set.exists tvs.(k) ~f:(fun x -> Map.Poly.mem sigma x)
          in
          let open_ k = (not (Set.mem dropped k)) && not (Set.mem keep k) in
          match List.find (List.init nl ~f:Fn.id) ~f:(fun k -> (not (Set.mem dropped k)) && dom_hit k) with
          | Some c -> (
              match images c dropped st (loop (Set.add dropped c) keep) with
              | Some _ as r -> r
              | None ->
                  joint_trace (fun () ->
                      sprintf "closure: no kept image for %s (seed %s -> %s)"
                        (Atom.str_of (snd lits.(c)))
                        (Atom.str_of (snd lits.(i)))
                        (Atom.str_of (snd lits.(j))));
                  None)
          | None -> (
              match
                List.find (List.init nl ~f:Fn.id) ~f:(fun k -> open_ k && linked k st)
              with
              | Some c -> (
                  match images c dropped st (loop (Set.add dropped c) keep) with
                  | Some _ as r -> r
                  | None -> loop dropped (Set.add keep c) st)
              | None ->
                  let r = (dropped, st) in
                  if verify r then f (to_seed r) else None)
        in
        loop (Int.Set.singleton i) Int.Set.empty st
  in
  let tried = ref 0 in
  let result = ref None in
  (try
     for i = 0 to nl - 1 do
       for j = 0 to nl - 1 do
         if i <> j && same_key i j && !tried < max_seeds then (
           incr tried;
           match close i j with
           | Some _ as r ->
               result := r;
               raise_notrace Exit
           | None -> ())
       done
     done
   with Exit -> ());
  !result

let condense_pure ~unknowns ?(max_checks = 20_000) ?(seed_checks = 500)
    ?(merge_seed_nodes = 16) ?(atom_free = true) ?(shape_candidates = false)
    ?(shape_commutative = false) ?(inclusion_candidates = false)
    ?max_search_nodes ?(memo_failures = false) ?checks_used ?nodes_used
    ?(joint = false) ?(joint_seed_checks = 5_000) ?(joint_max_seeds = 2_000)
    ?joint_dropped ?(joint_incl_before_refusal = false)
    ?(joint_prune_doomed = false) ?(merge_pattern_prune = false)
    ?(merge_pattern_max = 256) ?(merge_pattern_gate = 0)
    ?(merge_pattern_identity_only = false)
    (ps, ns, phi) =
  if (not atom_free) && Set.is_empty ps && Set.is_empty ns then (ps, ns, phi)
  else
  let lits_a = Array.of_list (Formula.disjuncts_list_of phi) in
  let n = Array.length lits_a in
  (* The variables are numbered in the order of their names and the
     disjuncts by position.  The search keeps its bindings, decisions and
     caches over these numbers, and builds a formula only for an image it has
     not seen; which variable or disjunct it visits first is the same as when
     it kept them over names (see [lvars_t] below). *)
  let senv =
    Array.fold lits_a ~init:Map.Poly.empty ~f:(fun acc l ->
        Set.fold (Formula.term_sort_env_of l) ~init:acc ~f:(fun acc (x, s) ->
            Map.Poly.set acc ~key:x ~data:s))
  in
  let vars = Array.of_list (Map.Poly.to_alist senv) in
  let nv = Array.length vars in
  let index =
    Map.Poly.of_alist_exn (Array.to_list (Array.mapi vars ~f:(fun k (x, _) -> (x, k))))
  in
  let same_sort a b = try Stdlib.(a = b) with Invalid_argument _ -> false in
  (* [sort_class.(k)]: the first variable with [k]'s sort, so two variables
     have one sort exactly when their classes are equal *)
  let sort_class =
    Array.init nv ~f:(fun k ->
        let s = snd vars.(k) in
        let rec first j = if same_sort (snd vars.(j)) s then j else first (j + 1) in
        first 0)
  in
  (* the atoms kept so far: all of them, until a joint condensation drops
     some (only with [joint]) *)
  let kept_ps = ref ps and kept_ns = ref ns in
  let priv_of ps ns =
    let anchored =
      Set.union
        (Set.concat_map ps ~f:Atom.tvs_of)
        (Set.concat_map ns ~f:Atom.tvs_of)
    in
    Array.map vars ~f:(fun (x, _) ->
        (not (Set.mem anchored x)) && not (Set.mem unknowns x))
  in
  let is_priv = priv_of ps ns in
  (* Base's [Set.find], [find_map] and [for_all] visit a set's elements in
     an order that depends on the shape of its tree, and which variable or
     disjunct the search tries first decides, where the budgets cut it short,
     what it finds.  So the sets whose visiting order matters are built by
     the same operations from the same sets as the search was first written
     with (the variable sets of [Formula.tvs_of], unions of them, and sets of
     disjunct numbers built by [of_list] and [union]), and each is visited
     with the function the first version used; the numbers stand in only
     where the order cannot show. *)
  let lvars_t = Array.map lits_a ~f:Formula.tvs_of in
  let idx x = Map.Poly.find_exn index x in
  let lvars =
    Array.map lvars_t ~f:(fun vs ->
        Set.fold vs ~init:Int.Set.empty ~f:(fun acc x -> Set.add acc (idx x)))
  in
  (* the variables of each disjunct in the order [Set.find] visits them *)
  let lvars_order =
    Array.map lvars_t ~f:(fun vs ->
        let acc = ref [] in
        ignore
          (Set.find vs ~f:(fun x ->
               acc := idx x :: !acc;
               false));
        Array.of_list (List.rev !acc))
  in
  let checks = ref 0 in
  (* With [joint], a quantified normal form has its binders renamed by a
     counter of its own ([Formula.aconv_tvar_norm]), so that two disjuncts
     that differ only by bound names have one normal form: a copy of a
     closed premise inlined from another clause carries binders of its own.
     Comparing up to bound names is exact.  Not done when a name of the
     counter's spelling occurs in the clause. *)
  let alpha_canon =
    joint
    && not
         (String.is_substring (Formula.str_of phi) ~substring:"#jcb")
  in
  let prof_phase = ref 0 in
  let prof_t0 = Common.Clock.now_s () in
  let nf l =
    let t0 = Common.Clock.now_s () in
    let c = Normalizer.normalize @@ Evaluator.simplify l in
    condense_profile.nf_n.(!prof_phase) <- condense_profile.nf_n.(!prof_phase) + 1;
    condense_profile.nf_s.(!prof_phase) <-
      condense_profile.nf_s.(!prof_phase) +. (Common.Clock.now_s () -. t0);
    if alpha_canon && not (Set.is_empty (Formula.quantified_sort_env_of c))
    then
      let k = ref 0 in
      Formula.aconv_tvar_norm
        (fun () ->
          incr k;
          Ident.Tvar (sprintf "#jcb%d" !k))
        c
    else c
  in
  (* [canon_ids] maps the normal form of each input disjunct to the
     disjuncts that have it *)
  let canon_ids = Common.Ext.Hashtbl.PolyDeep.create () in
  (* the normal form two disjuncts are compared in, remembered per formula
     (an image asked for again by a later seed is not normalised again, and
     is not counted against the budgets); what is kept is the disjuncts with
     that normal form, which is all the search reads of it *)
  let memo = Common.Ext.Hashtbl.PolyDeep.create () in
  let matches_of l =
    match Hashtbl.find memo l with
    | Some is -> is
    | None ->
        incr checks;
        let c = nf l in
        (* with [joint], an image that normalises to [false] stands for the
           pseudo-disjunct [-1], which is always kept (see [live]) *)
        let is =
          if joint && Formula.is_false c then [ -1 ]
          else Option.value ~default:[] (Hashtbl.find canon_ids c)
        in
        Hashtbl.set memo ~key:l ~data:is;
        is
  in
  (* the input's own disjuncts first, in order: each one's normal form is
     registered before any image is compared with it; a formula met twice
     among them is normalised (and counted) once *)
  let canon_of =
    Array.map lits_a ~f:(fun l ->
        match Hashtbl.find memo l with
        | Some _ -> l
        | None ->
            incr checks;
            Hashtbl.set memo ~key:l ~data:[];
            nf l)
  in
  let canon_of =
    let first = Common.Ext.Hashtbl.PolyDeep.create () in
    Array.mapi lits_a ~f:(fun i l ->
        match Hashtbl.find first l with
        | Some c -> c
        | None ->
            Hashtbl.set first ~key:l ~data:canon_of.(i);
            canon_of.(i))
  in
  Array.iteri canon_of ~f:(fun i c ->
      Hashtbl.update canon_ids c ~f:(function
        | None -> [ i ]
        | Some is -> is @ [ i ]));
  Array.iteri lits_a ~f:(fun i l ->
      Hashtbl.set memo ~key:l ~data:(Hashtbl.find_exn canon_ids canon_of.(i)));
  (* the symbols of a disjunct's normal form with its variables erased, as a
     sorted list: a renaming that merges no two variables of a disjunct only
     reorders the summands of its normal form, so a disjunct and its image
     have the same one; used only to choose which seeds to try *)
  let bag_ids =
    let tbl = Hashtbl.Poly.create () in
    Array.map canon_of ~f:(fun c ->
        let erase =
          Map.Poly.of_alist_exn
          @@ List.map (Set.to_list (Formula.term_sort_env_of c)) ~f:(fun (x, s) ->
                 (x, Term.mk_var (Ident.Tvar "_") s))
        in
        let b =
          String.split ~on:' ' (Formula.str_of (Formula.subst erase c))
          |> List.sort ~compare:String.compare
        in
        match Hashtbl.find tbl b with
        | Some id -> id
        | None ->
            let id = Hashtbl.length tbl in
            Hashtbl.set tbl ~key:b ~data:id;
            id)
  in
  (* [merge_pattern_prune]: the live disjuncts by the bag of their normal
     form, and per disjunct, computed when first asked, what its image can
     be (see the head comment) *)
  let cbag_tbl = Hashtbl.Poly.create () in
  let by_cbag = Hashtbl.create (module Int) in
  (* the bags computed in this call, keyed up to an injective renaming of the
     free variables a bag erases ([condense_cbag_memo]) *)
  let cbag_memo = Common.Ext.Hashtbl.PolyDeep.create () in
  let condense_cbag ?keep c = condense_cbag_through cbag_memo ?keep c in
  (* [condense_occ_filter]: the input disjuncts' occurrence profiles, or
     [None] when the filter cannot be used in this call (switched off, the
     clause's print has [#occ] text or a string literal, or some disjunct is
     outside the profile's fragment) *)
  let occ_live =
    lazy
    (if not (Atomic.get condense_occ_filter) then None
     else
       let raw = Formula.str_of phi in
       if String.is_substring raw ~substring:"#occ" || String.contains raw '"' then (
         condense_occ_why := "text";
         None)
       else
         let tbl = Hash_set.create (module String) in
         if
           Array.for_all canon_of ~f:(fun c ->
               match condense_occ_profile c with
               | Some k ->
                   Hash_set.add tbl k;
                   true
               | None -> false)
         then Some tbl
         else None)
  in
  (* built when the prune is first asked, so that a call that ends before
     its gate opens pays nothing for it *)
  let bags_built =
    lazy
    (Array.iteri canon_of ~f:(fun j c ->
        condense_premise_probe lits_a.(j);
        let b = condense_cbag c in
        let id =
          match Hashtbl.find cbag_tbl b with
          | Some id -> id
          | None ->
              let id = Hashtbl.length cbag_tbl in
              Hashtbl.set cbag_tbl ~key:b ~data:id;
              id
        in
        Hashtbl.add_multi by_cbag ~key:id ~data:j))
  in
  (* With [shape_candidates]: each disjunct's normal form printed with its
     variables replaced by numbered placeholders, as the string with the
     placeholders erased ([shape_ids], a number per distinct string) and the
     variables in the order they are printed ([occs]); [None] when the normal
     form has a variable the input's disjuncts do not (then the disjunct
     constrains no candidate). *)
  let shape_ids_occs =
    if not (shape_candidates || inclusion_candidates) then ([||], [||], [||])
    else
      let tbl = Hashtbl.Poly.create () in
      let re = Str.regexp "__cpv\\([0-9]+\\)__" in
      let res =
        Array.map canon_of ~f:(fun c ->
            let env = Set.to_list (Formula.term_sort_env_of c) in
            if List.exists env ~f:(fun (x, _) -> not (Map.Poly.mem index x)) then
              (-1, None, None)
            else
              let ren =
                Map.Poly.of_alist_exn
                @@ List.map env ~f:(fun (x, s) ->
                       ( x,
                         Term.mk_var
                           (Ident.Tvar (sprintf "__cpv%d__" (idx x)))
                           s ))
              in
              let str = Formula.str_of (Formula.subst ren c) in
              let occ = ref [] in
              let pos = ref 0 in
              (try
                 while true do
                   let p = Str.search_forward re str !pos in
                   occ := Int.of_string (Str.matched_group 1 str) :: !occ;
                   pos := p + 1
                 done
               with Stdlib.Not_found -> ());
              let shape = Str.global_replace re "_" str in
              let id =
                match Hashtbl.find tbl shape with
                | Some id -> id
                | None ->
                    let id = Hashtbl.length tbl in
                    Hashtbl.set tbl ~key:shape ~data:id;
                    id
              in
              (id, Some (Array.of_list (List.rev !occ)), Some str))
      in
      ( Array.map res ~f:(fun (id, _, _) -> id),
        Array.map res ~f:(fun (_, o, _) -> o),
        Array.map res ~f:(fun (_, _, str) -> str) )
  in
  let shape_ids, occs, shape_strs = shape_ids_occs in
  (* With [shape_commutative] (and [shape_candidates]): the role of each
     variable [k] in each disjunct, as a number: the disjunct's printed normal
     form with [k] printed as one placeholder and every other variable as
     another, cut into its [" + "]-separated pieces (a comparison operator
     being a piece of its own) and sorted.  The normal form orders the summands of a sum by variable name,
     so a renaming that carries a variable past another one of the same
     coefficient permutes them: the image has the same shape and the printed
     alignment pairs the variable with the wrong partner (a disjunct
     [9 - a - b + c >= 0] whose copy is [9 - b - a' + c >= 0] aligns [a]
     with [b]).  The role forgets the order of the pieces, so the variable a
     renamed one becomes has the role it had.  Only a candidate filter: a
     role is never asked to be exact, every renaming found is still checked
     by normalisation. *)
  let roles =
    if not ((shape_candidates && shape_commutative) || inclusion_candidates)
    then [||]
    else
      let tbl = Hashtbl.Poly.create () in
      let re = Str.regexp "__cpv\\([0-9]+\\)__" in
      let plus = Str.regexp_string " + " in
      (* a comparison is cut off its sides too, so that the summand printed
         last (next to [>= 0]) is a piece like any other *)
      let rel = Str.regexp " \\(>=\\|<=\\|!=\\|=\\|>\\|<\\) " in
      Array.mapi shape_strs ~f:(fun i -> function
        | None -> []
        | Some str ->
            let ks =
              match occs.(i) with
              | None -> []
              | Some oi -> List.dedup_and_sort ~compare:Int.compare (Array.to_list oi)
            in
            List.map ks ~f:(fun k ->
                let marked =
                  Str.global_substitute re
                    (fun m ->
                      if Int.of_string (Str.matched_group 1 m) = k then "U"
                      else "_")
                    str
                in
                let key =
                  Str.global_replace rel " + \\1 + " marked
                  |> Str.split plus
                  |> List.sort ~compare:String.compare
                in
                let id =
                  match Hashtbl.find tbl key with
                  | Some id -> id
                  | None ->
                      let id = Hashtbl.length tbl in
                      Hashtbl.set tbl ~key ~data:id;
                      id
                in
                (k, id)))
  in
  let alive = Array.create ~len:n true in
  (* the disjuncts each variable occurs in, latest first *)
  let occ = Array.create ~len:nv [] in
  Array.iteri lvars ~f:(fun i vs ->
      Set.iter vs ~f:(fun k -> occ.(k) <- i :: occ.(k)));
  let lits_of k = List.filter occ.(k) ~f:(fun i -> alive.(i)) in
  (* With [inclusion_candidates]: [incl.(u)] is the set of variables a
     private variable [u] may be bound to, or [None] for no restriction (no
     live disjunct holding [u] has a role for it).  It is the greatest
     relation [C] such that [y] in [C(u)] implies [y <> u], [y] has [u]'s
     sort, and every live disjunct [i] that gives [u] a role [r] (see
     [roles]) either holds [y] (a merge of [u] with a variable of [i]) or has
     a live partner [j] in which [y] has the role [r] and every other
     variable [w] with a role [r'] in [i] has a variable [w2 <> y] of role
     [r'] in [j] with [w2 = w] or, when [w] is private, [w2] in [C(w)].

     Why it is complete for what the search looks for.  Let [sigma] be a
     renaming of private variables that merges no two variables of a
     disjunct onto a third the disjunct does not mention, and under which
     every live disjunct holding a variable of its domain becomes a live
     disjunct.  Take [u] bound to [y] and a live disjunct [i] holding [u].
     If [sigma] merges [u] with a variable of [i], [y] is in [i].  Otherwise
     [sigma] maps the variables of [i] injectively, the image of [i]'s normal
     form is its normal form with the summands reordered, and it is a live
     disjunct [j] in which [y] plays [u]'s role and every other [w] has its
     image [sigma(w)] (itself when [w] is not bound) in the same role.  So
     the bindings of [sigma] satisfy the condition, and the greatest
     relation contains them.  The relation is computed by arc consistency:
     start from the variables that pass the condition with partners
     unconstrained and remove pairs until nothing changes.  It only filters
     candidates; every renaming found is still checked by normalisation, so
     the result stays exact.

     Why it is wanted.  A renamed copy and its original are not isomorphic
     (the original has more occurrences), so colours compared by equality
     separate exactly the pairs the search needs; compared by inclusion
     they keep them.  And the relation reads no names, unlike the printed
     alignment of [shape_candidates], which the normal form's ordering of
     summands by name makes depend on the order of the names.

     Computed over the live disjuncts at the start of each pass of
     [passes] (see there), not per search call: it does not depend on the
     search's bindings. *)
  let incl : Int.Set.t option array = Array.create ~len:nv None in
  let rec compute_incl () =
    let t0 = Common.Clock.now_s () in
    compute_incl_body ();
    condense_profile.incl_n.(!prof_phase) <- condense_profile.incl_n.(!prof_phase) + 1;
    condense_profile.incl_s.(!prof_phase) <-
      condense_profile.incl_s.(!prof_phase) +. (Common.Clock.now_s () -. t0)
  and compute_incl_body () =
    let role_of i k = List.Assoc.find roles.(i) k ~equal:Int.equal in
    (* the live disjuncts in which variable [w] has role [r] *)
    let by_rv = Hashtbl.Poly.create () in
    (* the variables that have role [r] in some live disjunct *)
    let by_r = Hashtbl.Poly.create () in
    Array.iteri roles ~f:(fun j rs ->
        if alive.(j) then
          List.iter rs ~f:(fun (w, r) ->
              Hashtbl.add_multi by_rv ~key:(r, w) ~data:j;
              Hashtbl.update by_r r ~f:(function
                | None -> Int.Set.singleton w
                | Some ws -> Set.add ws w)));
    let partners r y = Option.value ~default:[] (Hashtbl.find by_rv (r, y)) in
    (* the live disjuncts of [u] that give it a role, with that role *)
    let cons =
      Array.init nv ~f:(fun u ->
          if not is_priv.(u) then []
          else
            List.filter_map occ.(u) ~f:(fun i ->
                if alive.(i) then Option.map (role_of i u) ~f:(fun r -> (i, r))
                else None))
    in
    Array.iteri cons ~f:(fun u cs ->
        incl.(u) <-
          (match cs with
          | [] -> None
          | _ ->
              (* the condition with partners unconstrained, starting from the
                 smallest set one disjunct allows *)
              let allows (i, r) =
                Set.union lvars.(i)
                  (Option.value ~default:Int.Set.empty (Hashtbl.find by_r r))
              in
              let bound (i, r) =
                Set.length lvars.(i)
                + Option.value_map ~default:0 (Hashtbl.find by_r r) ~f:Set.length
              in
              let first =
                List.min_elt cs ~compare:(fun a b -> Int.compare (bound a) (bound b))
                |> Option.value_exn
              in
              Some
                (Set.filter (allows first) ~f:(fun y ->
                     y <> u
                     && sort_class.(y) = sort_class.(u)
                     && List.for_all cs ~f:(fun (i, r) ->
                            Set.mem lvars.(i) y
                            || not (List.is_empty (partners r y)))))));
    let img_mem w w2 =
      w2 = w
      || is_priv.(w)
         && match incl.(w) with None -> true | Some c -> Set.mem c w2
    in
    (* does [y] stay a candidate of [u] given the current relation *)
    let supported u y =
      List.for_all cons.(u) ~f:(fun (i, r) ->
          Set.mem lvars.(i) y
          || List.exists (partners r y) ~f:(fun j ->
                 List.for_all roles.(i) ~f:(fun (w, rw) ->
                     w = u
                     || List.exists roles.(j) ~f:(fun (w2, rw2) ->
                            w2 <> y && rw2 = rw && img_mem w w2))))
    in
    let changed = ref true in
    while !changed do
      changed := false;
      for u = 0 to nv - 1 do
        match incl.(u) with
        | None -> ()
        | Some c ->
            let c' = Set.filter c ~f:(supported u) in
            if Set.length c' < Set.length c then (
              incl.(u) <- Some c';
              changed := true)
      done
    done
  in
  let incl_stale = ref true in
  (* With [memo_failures], every read of a variable's state in the search is
     logged with how much of the state it looked at: level 1 whether the
     variable is decided, level 2 whether it is bound, fixed or neither, level
     3 what it is bound to.  A failed call then knows which variables its
     whole execution depended on, and how (see [search]).  [read_log] holds
     [level * nv + k]; the reads of the innermost open call are the entries
     from [frame_start], and [read_stamp.(l - 1).(k)] is the last position
     [k] was logged at with level [l], so a read is logged once per call and
     level. *)
  let read_log = ref (Array.create ~len:(max 16 (4 * nv)) 0) in
  let read_len = ref 0 in
  let read_stamp = Array.init 3 ~f:(fun _ -> Array.create ~len:nv (-1)) in
  let frame_start = ref 0 in
  let read_level = Array.create ~len:nv 0 in
  let rd_at l k =
    if memo_failures && read_stamp.(l - 1).(k) < !frame_start then (
      if !read_len >= Array.length !read_log then (
        let a = Array.create ~len:(2 * Array.length !read_log) 0 in
        Array.blit ~src:!read_log ~src_pos:0 ~dst:a ~dst_pos:0 ~len:!read_len;
        read_log := a);
      !read_log.(!read_len) <- (l * nv) + k;
      read_stamp.(l - 1).(k) <- !read_len;
      incr read_len)
  in
  let rd = rd_at 3 in
  let decided sigma fixed k =
    rd_at 1 k;
    Map.mem sigma k || Set.mem fixed k || not is_priv.(k)
  in
  let in_dom sigma k =
    rd_at 2 k;
    Map.mem sigma k
  in
  (* [merge_pattern_prune]: what the image of disjunct [i] can be under a
     completion of [sigma] and [fixed], remembered per disjunct and per
     state of its variables (bound to what, decided otherwise, undecided).
     The image so far substitutes the bound variables; each undecided
     variable may end up as one of the image's variables of its sort or as a
     variable it does not hold, and only the first changes the image beyond
     an injective renaming.  So each merge pattern -- each undecided variable
     sent to a decided image variable of its sort, to an earlier undecided
     one, or left alone -- is normalised once, and the result is the bags of
     those normal forms and whether one is [false]; [`Any] when there are
     more than [merge_pattern_max] patterns.  The states are read through
     [decided] and [rd], so a failure remembered by [memo_failures] knows it
     depends on them. *)
  let possible_tbl = Hashtbl.create (module CondenseKeys.Image) in
  (* the budgets of the search: the normalisations the current seed may
     still charge end at [seed_limit], those of the whole call at
     [max_checks], and the search calls at [max_search_nodes] *)
  let seed_limit = ref 0 in
  let nodes = ref 0 in
  let out_of_nodes () =
    match max_search_nodes with Some m -> !nodes > m | None -> false
  in
  let budget_spent () =
    !checks >= max_checks || !checks >= !seed_limit || out_of_nodes ()
  in

  let possible_at sigma fixed i =
    let st =
      Set.fold lvars.(i) ~init:[] ~f:(fun acc k ->
          if decided sigma fixed k then (
            rd k;
            match Map.find sigma k with Some y -> (k, y) :: acc | None -> (k, -2) :: acc)
          else (k, -1) :: acc)
    in
    let key = (i, st) in
    match Hashtbl.find possible_tbl key with
    | Some r ->
        condense_profile.possible_hit <- condense_profile.possible_hit + 1;
        r
    | None ->
        let tp0 = Common.Clock.now_s () in
        let bound = List.filter st ~f:(fun (_, y) -> y >= 0) in
        let image_vars =
          List.map st ~f:(fun (k, y) -> if y >= 0 then y else k)
          |> List.filter ~f:(fun k ->
                 not (List.exists st ~f:(fun (k', y) -> k' = k && y = -1)))
          |> List.dedup_and_sort ~compare:Int.compare
        in
        (* the image's decided variables are its final ones: a completion
           renames only what the undecided variables become *)
        let keep_ids = Int.Set.of_list image_vars in
        let keep = Set.Poly.of_list (List.map image_vars ~f:(fun k -> fst vars.(k))) in
        let undecided =
          List.filter_map st ~f:(fun (k, y) -> if y = -1 then Some k else None)
          |> List.sort ~compare:Int.compare
        in
        (* the patterns, each a list of (undecided variable, its target) *)
        let count = ref 0 in
        let exception Too_many in
        let rec patterns reps = function
          | [] ->
              incr count;
              if !count > merge_pattern_max then raise Too_many;
              [ [] ]
          | u :: rest ->
              let targets =
                if merge_pattern_identity_only then []
                else List.filter reps ~f:(fun w -> sort_class.(w) = sort_class.(u))
              in
              List.concat_map (u :: targets) ~f:(fun w ->
                  let reps' = if w = u then u :: reps else reps in
                  List.map (patterns reps' rest) ~f:(fun p ->
                      if w = u then p else (u, w) :: p))
        in
        let r =
          match patterns image_vars undecided with
          | exception Too_many ->
              condense_profile.pattern_any <- condense_profile.pattern_any + 1;
              `Any
          | pats ->
              let has_false = ref false in
              let ids =
                List.filter_map pats ~f:(fun pat ->
                    let ren =
                      List.fold (bound @ pat) ~init:Map.Poly.empty ~f:(fun acc (k, w) ->
                          let y, s = vars.(w) in
                          Map.Poly.set acc ~key:(fst vars.(k)) ~data:(Term.mk_var y s))
                    in
                    condense_profile.pattern_nf <- condense_profile.pattern_nf + 1;
                    (* charged like every other normalisation: see the
                       head comment on why an uncharged prune left the
                       search without a bound *)
                    incr checks;
                    let img = Formula.subst ren lits_a.(i) in
                    condense_premise_probe img;
                    let c = nf img in
                    if joint && Formula.is_false c then (
                      has_false := true;
                      None)
                    else if
                      match Lazy.force occ_live with
                      | None -> false
                      | Some live -> (
                          match condense_occ_profile c with
                          | Some k -> not (Hash_set.mem live k)
                          | None -> false)
                    then (
                      condense_profile.occ_skipped <- condense_profile.occ_skipped + 1;
                      None)
                    else
                      let tb0 = Common.Clock.now_s () in
                      let b = condense_cbag c in
                      condense_profile.pattern_bag_s <-
                        condense_profile.pattern_bag_s +. (Common.Clock.now_s () -. tb0);
                      Option.map (Hashtbl.find cbag_tbl b) ~f:(fun id ->
                          (id, lazy (condense_cbag ~keep:(Set.mem keep) c))))
              in
              `Bags (ids, !has_false, keep_ids)
        in
        Hashtbl.set possible_tbl ~key ~data:r;
        condense_profile.pattern_s <-
          condense_profile.pattern_s +. (Common.Clock.now_s () -. tp0);
        r
  in
  (* [merge_pattern_prune]: some touched disjunct has no acceptable image
     under any completion of [sigma] (see the head comment); the domain is
     read through [in_dom] as well *)
  let named_bags = Hashtbl.Poly.create () in
  let named_bag j keep_ids =
    let ks = Set.to_list (Set.inter lvars.(j) keep_ids) in
    match Hashtbl.find named_bags (j, ks) with
    | Some b -> b
    | None ->
        let tn0 = Common.Clock.now_s () in
        let keep = Set.Poly.of_list (List.map ks ~f:(fun k -> fst vars.(k))) in
        let b = condense_cbag ~keep:(Set.mem keep) canon_of.(j) in
        Hashtbl.set named_bags ~key:(j, ks) ~data:b;
        condense_profile.named_s <-
          condense_profile.named_s +. (Common.Clock.now_s () -. tn0);
        b
  in
  let rec doomed_one sigma fixed i =
    merge_pattern_prune
    && !checks >= merge_pattern_gate
    (* once a budget is spent the search call this test guards ends at its
       entry, failing as a pruned call does, so the test would only spend
       normalisations past the budget *)
    && (not (budget_spent ()))
    && (Lazy.force bags_built;
        true)
    && (condense_profile.doomed_n <- condense_profile.doomed_n + 1;
        let td0 = Common.Clock.now_s () in
        let r = doomed_body sigma fixed i in
        condense_profile.doomed_s <-
          condense_profile.doomed_s +. (Common.Clock.now_s () -. td0);
        r)
  and doomed_body sigma fixed i =
    (match possible_at sigma fixed i with
       | `Any | `Bags (_, true, _) -> false
       | `Bags (ids, false, keep_ids) ->
           not
             (List.exists ids ~f:(fun (id, named) ->
                  List.exists
                    (Option.value ~default:[] (Hashtbl.find by_cbag id))
                    ~f:(fun j ->
                      alive.(j)
                      && (not (Set.exists lvars.(j) ~f:(in_dom sigma)))
                      && String.equal (named_bag j keep_ids) (Lazy.force named)))))
    && (condense_profile.pruned <- condense_profile.pruned + 1;
        true)
  in
  let merge_doomed sigma fixed touched =
    merge_pattern_prune && Set.exists touched ~f:(doomed_one sigma fixed)
  in
  let image sigma i =
    Formula.subst
      (Map.fold sigma ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
           let y, s = vars.(data) in
           Map.Poly.set acc ~key:(fst vars.(key)) ~data:(Term.mk_var y s)))
      lits_a.(i)
  in
  (* the disjuncts with the normal form of disjunct [i]'s image, remembered
     per disjunct and per binding of its own variables in front of
     [matches_of], which still sees every image formula asked for the first
     time, so what it counts against the budgets is unchanged *)
  let image_matches = Hashtbl.create (module CondenseKeys.Image) in
  let image_match sigma i =
    Set.iter lvars.(i) ~f:rd;
    let key =
      ( i,
        Set.fold lvars.(i) ~init:[] ~f:(fun acc k ->
            match Map.find sigma k with Some y -> (k, y) :: acc | None -> acc)
      )
    in
    match Hashtbl.find image_matches key with
    | Some is -> is
    | None ->
        let is = matches_of (image sigma i) in
        Hashtbl.set image_matches ~key ~data:is;
        is
  in
  (* is some disjunct with these normal forms live and free of the domain
     of [sigma] *)
  let kept_sigma sigma is =
    List.exists is ~f:(fun j ->
        j < 0 || (alive.(j) && not (Set.exists lvars.(j) ~f:(in_dom sigma))))
  in
  (* a touched disjunct whose variables are all decided must become a live
     disjunct; whether that one mentions the final domain is checked at the
     end *)
  let ok sigma fixed i =
    if not (Set.for_all lvars.(i) ~f:(decided sigma fixed)) then true
    else List.exists (image_match sigma i) ~f:(fun j -> j < 0 || alive.(j))
  in
  (* [shape_cands sigma fixed u] (with [shape_candidates]): the variables [u]
     may still be bound to, or [None] for no restriction.  Each live
     disjunct [i] holding [u] in its normal form allows: for each live
     disjunct [j] whose normal form has the same shape, the variable the
     printed occurrences of [u] in [i] line up with in [j], provided the
     occurrences line up as a function that agrees with the decided
     variables' images (what makes [i]'s image [j] when the renaming keeps
     the printed order); every variable of a live disjunct of the same
     symbols ([bag_ids]) but another shape (the renaming reordered the
     normal form); and, for a merge, the image of every other decided
     variable of [i] and every other undecided one.  A candidate outside
     all of these can still succeed only by merging [u] with a variable of
     [i] bound later to the same third variable, or by an image whose normal
     form changes shape under a renaming that merges nothing; those
     condensations are not searched for.  The filter only removes
     candidates, and a found substitution is still checked by
     normalisation, so the result stays exact. *)
  let shape_cands sigma fixed u =
    let img v =
      rd v;
      match Map.find sigma v with Some w -> w | None -> v
    in
    List.fold (List.filter occ.(u) ~f:(fun i -> alive.(i))) ~init:None
      ~f:(fun acc i ->
        match occs.(i) with
        | None -> acc
        | Some oi when not (Array.mem oi u ~equal:Int.equal) -> acc
        | Some oi ->
            let c = ref Int.Set.empty in
            Set.iter lvars.(i) ~f:(fun v ->
                if v <> u then
                  c := Set.add !c (if decided sigma fixed v then img v else v));
            let shape_i = shape_ids.(i) in
            for j = 0 to n - 1 do
              if alive.(j) then
                if shape_ids.(j) = shape_i then (
                  match occs.(j) with
                  | Some oj when Array.length oj = Array.length oi -> (
                      let m = Hashtbl.Poly.create () in
                      let consistent =
                        Array.for_alli oi ~f:(fun p a ->
                            let b = oj.(p) in
                            (not (decided sigma fixed a) || img a = b)
                            &&
                            match Hashtbl.find m a with
                            | Some b' -> b' = b
                            | None ->
                                Hashtbl.set m ~key:a ~data:b;
                                true)
                      in
                      (if consistent then
                         match Hashtbl.find m u with
                         | Some b -> c := Set.add !c b
                         | None -> ());
                      if shape_commutative then
                        match List.Assoc.find roles.(i) u ~equal:Int.equal with
                        | Some r ->
                            List.iter roles.(j) ~f:(fun (w, r') ->
                                if r' = r then c := Set.add !c w)
                        | None -> ())
                  | _ -> ())
                else if bag_ids.(j) = bag_ids.(i) then
                  c := Set.union !c lvars.(j)
            done;
            Some
              (match acc with None -> !c | Some a -> Set.inter a !c))
  in
  (* With [memo_failures]: the calls of [search] that failed with no budget
     cut below them, keyed by their touched disjuncts and the variable they
     chose, each with the state at entry of every variable its execution
     read.  [search] is a function of [touched], the live disjuncts and the
     states of the variables it reads (bindings, decisions, the remembered
     normal forms being a function of the image), so a call entered with the
     same touched disjuncts and agreeing on all those variables executes the
     same way and fails too: it is answered from here without being searched.
     Cleared when a condensation changes which disjuncts are live. *)
  let failures = Hashtbl.create (module CondenseKeys.Call) in
  let cuts = ref 0 in
  (* what a read at level [l] saw of [k]'s state *)
  let state_at sigma fixed l k =
    match l with
    | 1 -> if Map.mem sigma k || Set.mem fixed k || not is_priv.(k) then 1 else 0
    | 2 -> if Map.mem sigma k then 2 else if Set.mem fixed k then 1 else 0
    | _ -> (
        match Map.find sigma k with
        | Some w -> w
        | None -> if Set.mem fixed k then -2 else -1)
  in
  let rec search sigma fixed touched =
    incr nodes;
    condense_profile.search_n.(!prof_phase) <- condense_profile.search_n.(!prof_phase) + 1;
    if budget_spent () then (
      incr cuts;
      None)
    else if not memo_failures then search_body sigma fixed touched
    else
      let saved_start = !frame_start in
      let start = !read_len in
      frame_start := start;
      let cuts0 = !cuts and nodes0 = !nodes in
      let key = ref None in
      let result = search_body ~key sigma fixed touched in
      (* the variables read below with the most each read looked at, kept
         as this call's reads in its caller's segment of the log *)
      let reads =
        let acc = ref [] in
        for p = !read_len - 1 downto start do
          let e = !read_log.(p) in
          let k = e mod nv and l = e / nv in
          if read_level.(k) = 0 then acc := k :: !acc;
          if l > read_level.(k) then read_level.(k) <- l
        done;
        List.map !acc ~f:(fun k ->
            let l = read_level.(k) in
            read_level.(k) <- 0;
            (k, l))
      in
      (match (result, !key) with
      | None, Some key when !cuts = cuts0 && !nodes - nodes0 >= 1 ->
          let ks = Array.of_list (List.map reads ~f:fst)
          and ls = Array.of_list (List.map reads ~f:snd) in
          let vs = Array.mapi ks ~f:(fun p k -> state_at sigma fixed ls.(p) k) in
          let groups =
            match Hashtbl.find failures key with
            | Some g -> g
            | None ->
                let g = ref [] in
                Hashtbl.set failures ~key ~data:g;
                g
          in
          (match
             List.find !groups ~f:(fun (ks', ls', _) ->
                 Array.equal Int.equal ks' ks && Array.equal Int.equal ls' ls)
           with
          | Some (_, _, tbl) -> Hash_set.add tbl vs
          | None ->
              let tbl = Hash_set.create (module CondenseKeys.States) in
              Hash_set.add tbl vs;
              groups := (ks, ls, tbl) :: !groups)
      | _ -> ());
      read_len := start;
      frame_start := saved_start;
      List.iter reads ~f:(fun (k, l) ->
          for l' = 1 to 3 do
            read_stamp.(l' - 1).(k) <- -1
          done;
          rd_at l k);
      result
  and search_body ?key sigma fixed touched =
      match
        Set.find_map touched ~f:(fun i ->
            Array.find lvars_order.(i) ~f:(Fn.non (decided sigma fixed)))
      with
      | None ->
          if Set.for_all touched ~f:(fun i -> kept_sigma sigma (image_match sigma i))
          then Some (Int.Set.of_list (Map.keys sigma))
          else None
      | Some u -> (
          let hit =
            match key with
            | None -> false
            | Some r ->
                let k = (Set.to_list touched, u) in
                r := Some k;
                match Hashtbl.find failures k with
                | None -> false
                | Some groups ->
                    List.exists !groups ~f:(fun (ks, ls, tbl) ->
                        Hash_set.mem tbl
                          (Array.mapi ks ~f:(fun p x -> state_at sigma fixed ls.(p) x))
                        && (Array.iteri ks ~f:(fun p x -> rd_at ls.(p) x);
                            true))
          in
          if hit then None
          else
          let lits_u = Int.Set.of_list (lits_of u) in
          let touched' = Set.union touched lits_u in
          (* Every disjunct of [touched] passed [ok] when this call was
             entered, and binding or fixing [u] (and fixing its image [w])
             changes [ok] only for a disjunct mentioning one of them: any
             other keeps its decidedness and its image, and its normal form
             is already remembered, so it passes again without a new image.
             So only those are asked, in the order of the whole set, which
             asks for the same new images in the same order. *)
          let try_bind w sigma fixed =
            if
              Set.for_all touched' ~f:(fun i ->
                  (not (Set.mem lvars.(i) u || Set.mem lvars.(i) w))
                  || (ok sigma fixed i && not (doomed_one sigma fixed i)))
            then
              search sigma fixed touched'
            else None
          in
          let allowed =
            if inclusion_candidates then incl.(u)
            else if shape_candidates then shape_cands sigma fixed u
            else None
          in
          let try_cand w =
            if
              w <> u
              && (not (in_dom sigma w))
              && sort_class.(w) = sort_class.(u)
              && (match allowed with None -> true | Some c -> Set.mem c w)
            then try_bind w (Map.set sigma ~key:u ~data:w) (Set.add fixed w)
            else None
          in
          let rec cands w =
            if w >= nv then None
            else
              match try_cand w with
              | Some _ as r -> r
              | None -> cands (w + 1)
          in
          (* with the inclusion relation the candidates are visited in the
             same increasing order, without scanning every variable *)
          let first_cand =
            match (inclusion_candidates, allowed) with
            | true, Some c -> Set.find_map c ~f:try_cand
            | _ -> cands 0
          in
          match first_cand with
          | Some _ as r -> r
          | None ->
              let fixed = Set.add fixed u in
              if
                Set.for_all touched ~f:(fun i ->
                    (not (Set.mem lvars.(i) u))
                    || (ok sigma fixed i && not (doomed_one sigma fixed i)))
              then search sigma fixed touched
              else None)
  in
  (* the live disjuncts per shape, kept until a condensation changes which
     disjuncts are live *)
  let ys_cache = Hashtbl.Poly.create () in
  let sizes = Array.map lits_a ~f:(fun l -> lazy (Formula.ast_size l)) in
  let try_seed x =
    match lits_of x with
    | [] -> None
    | i0 :: _ as xl ->
        let b0 = bag_ids.(i0) in
        (* the images of [x]: the variables of the live disjuncts shaped like
           one of [x]'s, a large one only if it does not mention [x] (see the
           head comment) *)
        let js =
          match Hashtbl.find ys_cache b0 with
          | Some js -> js
          | None ->
              let js =
                List.filter (List.init n ~f:Fn.id) ~f:(fun j ->
                    alive.(j) && bag_ids.(j) = b0)
              in
              Hashtbl.set ys_cache ~key:b0 ~data:js;
              js
        in
        let ys =
          List.fold js ~init:Set.Poly.empty ~f:(fun acc j ->
              if Set.mem lvars.(j) x && Lazy.force sizes.(j) > merge_seed_nodes
              then acc
              else Set.union acc lvars_t.(j))
        in
        (* sets of disjunct numbers are [Int.Set]s: the same tree a
           polymorphic set of the same numbers built by the same operations
           is, so every traversal visits them in the same order *)
        let touched = Int.Set.of_list xl in
        let allowed =
          if inclusion_candidates then incl.(x)
          else if shape_candidates then
            shape_cands Int.Map.empty Int.Set.empty x
          else None
        in
        Set.find_map ys ~f:(fun y ->
            let y = idx y in
            if
              y = x
              || sort_class.(y) <> sort_class.(x)
              || match allowed with None -> false | Some c -> not (Set.mem c y)
            then None
            else (
              seed_limit := !checks + seed_checks;
              let sigma = Int.Map.singleton x y in
              let fixed = Int.Set.singleton y in
              if
                Set.for_all touched ~f:(ok sigma fixed)
                && not (merge_doomed sigma fixed touched)
              then search sigma fixed touched
              else None))
  in
  (* passes over the variables until one finds nothing: dropping disjuncts
     can enable a seed an earlier one failed *)
  let rec passes () =
    let found = ref false in
    if inclusion_candidates && !incl_stale then (
      compute_incl ();
      incl_stale := false);
    for x = 0 to nv - 1 do
      if is_priv.(x) && !checks < max_checks && not (out_of_nodes ()) then
        let c0 = !checks and n0 = !nodes in
        let r = try_seed x in
        if condense_diag_on () && (!checks - c0 > 50 || Option.is_some r) then
          eprintf "[condense-diag] x=%s sort=%s incl=%s lits=%d sizes=%s checks=%d nodes=%d %s\n%!"
            (Ident.name_of_tvar (fst vars.(x)))
            (Term.str_of_sort (snd vars.(x)))
            (match incl.(x) with None -> "none" | Some c -> string_of_int (Set.length c))
            (List.length (lits_of x))
            (String.concat ~sep:","
               (List.map (lits_of x) ~f:(fun i -> string_of_int (Lazy.force sizes.(i)))))
            (!checks - c0) (!nodes - n0)
            (match r with Some d -> sprintf "found dom=%d" (Set.length d) | None -> "none");
        match r with
        | None -> ()
        | Some dom ->
            found := true;
            clear_nonempty ys_cache;
            clear_nonempty failures;
            incl_stale := true;
            Array.iteri lvars ~f:(fun i vs ->
                if not (Set.are_disjoint vs dom) then alive.(i) <- false)
    done;
    if !found && !checks < max_checks && not (out_of_nodes ()) then passes ()
  in
  (* [joint]: drop a set of atoms together with the disjuncts that mention
     their variables, under one substitution (see the head comment).  A seed
     from [joint_atom_seeds] fixes the substitution on the atoms' variables;
     the search extends it over the variables of the touched disjuncts no
     kept atom reads, as for a seed of [passes]. *)
  (* [doomed (sigma, fixed)] for a partial closure of [joint_atom_seeds]: a
     live disjunct holding a variable of the closure's domain, whose
     variables are all bound or fixed, and whose image under the bindings is
     no live disjunct (nor [false]).  Bindings and fixed variables only grow
     along a closure, so in every complete closure that disjunct is touched,
     decided and imageless, and the hand-over refuses it at [ok] (or earlier);
     its subtree is not enumerated.  So no closure the hand-over would accept
     is lost to the prune itself; but the steps it saves under the per-pair
     closure bound let the enumeration reach closures it did not reach
     before, and the test may ask images the hand-over would not have asked,
     so the condensation found and the normalisation count can differ (each
     result is exact either way).  On one Rust-derived resolvent every one of 43,131 refused closures
     failed at [ok], and their enumeration was 143 of the call's 176 s. *)
  let doomed =
    if not joint_prune_doomed then fun _ -> false
    else fun (bs, fx) ->
      let sigma =
        Map.Poly.fold bs ~init:(Some Int.Map.empty) ~f:(fun ~key ~data acc ->
            match acc with
            | None -> None
            | Some m -> (
                match (Map.Poly.find index key, Map.Poly.find index data) with
                | Some kx, Some ky -> Some (Map.set m ~key:kx ~data:ky)
                | None, _ -> Some m
                | Some _, None -> None))
      in
      match sigma with
      | None -> false
      | Some sigma ->
          let fixed =
            Set.fold fx ~init:Int.Set.empty ~f:(fun acc x ->
                match Map.Poly.find index x with
                | Some k -> Set.add acc k
                | None -> acc)
          in
          (not (Map.is_empty sigma))
          && Map.existsi sigma ~f:(fun ~key ~data:_ ->
                 List.exists occ.(key) ~f:(fun i ->
                     alive.(i)
                     && Set.for_all lvars.(i) ~f:(fun k ->
                         Map.mem sigma k || Set.mem fixed k)
                     && not
                          (List.exists (image_match sigma i) ~f:(fun j ->
                               j < 0 || alive.(j)))))
  in
  let n_joint = ref 0 in
  (* [anchor_count.(k)]: the number of kept atoms (of either polarity, an
     atom kept in both counted twice) that read variable [k], so that the
     variables private once a seed's atoms are dropped -- [priv_of] of the
     kept atoms minus the dropped ones -- are those whose count the dropped
     atoms bring to zero and that are not unknowns: what [priv_of] gives,
     without collecting the variables of every kept atom for every seed (a
     fifth of a joint condensation's time on resolvents of 13-16 atoms whose
     enumeration hands over ten thousand closures).  Recounted at each round,
     the only point where the kept atoms change. *)
  let anchor_count = Array.create ~len:nv 0 in
  let is_unknown = Array.map vars ~f:(fun (x, _) -> Set.mem unknowns x) in
  let vars_of_atom a =
    List.filter_map (Set.to_list (Atom.tvs_of a)) ~f:(Map.Poly.find index)
  in
  (* the variables of the kept atoms, found again by physical identity: the
     dropped atoms a seed names are the kept atoms themselves *)
  let kept_vars = ref [] in
  let atom_var_ids a =
    match List.Assoc.find !kept_vars a ~equal:phys_equal with
    | Some ks -> ks
    | None -> vars_of_atom a
  in
  let count_atom delta a =
    List.iter (atom_var_ids a) ~f:(fun k -> anchor_count.(k) <- anchor_count.(k) + delta)
  in
  let rec joint_loop () =
    Array.fill anchor_count ~pos:0 ~len:nv 0;
    kept_vars :=
      List.map (Set.to_list !kept_ps @ Set.to_list !kept_ns) ~f:(fun a -> (a, vars_of_atom a));
    Set.iter !kept_ps ~f:(count_atom 1);
    Set.iter !kept_ns ~f:(count_atom 1);
    if !checks < max_checks && not (out_of_nodes ()) then
      let found =
        joint_atom_seeds ~unknowns ~max_seeds:joint_max_seeds ~doomed
          ~pure:
            (List.filter_mapi (Array.to_list lvars_t) ~f:(fun i vs ->
                 if alive.(i) then Some vs else None))
          !kept_ps !kept_ns
          ~f:(fun (dps, dns, binds, fixd) ->
            condense_profile.seeds <- condense_profile.seeds + 1;
            let tf0 = Common.Clock.now_s () in
            (fun g ->
              Exn.protect ~f:g ~finally:(fun () ->
                  condense_profile.seed_f_s <-
                    condense_profile.seed_f_s +. (Common.Clock.now_s () -. tf0)))
            @@ fun () ->
            if !checks >= max_checks || out_of_nodes () then (
              condense_profile.refused_budget <- condense_profile.refused_budget + 1;
              None)
            else
              (* the kept atoms once the seed's are dropped, needed only
                 when the seed succeeds *)
              let kps = lazy (Set.diff !kept_ps dps)
              and kns = lazy (Set.diff !kept_ns dns) in
              (* The variables private once the seed's atoms are dropped:
                 [priv_of] of the kept atoms but the seed's.  A variable no
                 dropped atom reads keeps its count, so its privacy is the
                 current [is_priv]; one a dropped atom reads becomes private
                 when the dropped atoms read it every time a kept atom does.
                 Since dropping only lowers the counts, the new private
                 variables are the current ones and [changed], and [is_priv]
                 is set by writing [changed] (and restored by clearing it)
                 rather than by copying the whole array twice per seed. *)
              let changed =
                Set.iter dps ~f:(count_atom (-1));
                Set.iter dns ~f:(count_atom (-1));
                let acc = ref [] in
                let visit a =
                  List.iter (atom_var_ids a) ~f:(fun k ->
                      if anchor_count.(k) = 0 && (not is_unknown.(k))
                         && (not is_priv.(k)) && not (List.mem !acc k ~equal:Int.equal)
                      then acc := k :: !acc)
                in
                Set.iter dps ~f:visit;
                Set.iter dns ~f:visit;
                Set.iter dps ~f:(count_atom 1);
                Set.iter dns ~f:(count_atom 1);
                !acc
              in
              let priv'_at k = is_priv.(k) || List.mem changed k ~equal:Int.equal in
              let ok_binds =
                List.for_all binds ~f:(fun (x, y) ->
                    match (Map.Poly.find index x, Map.Poly.find index y) with
                    | None, _ -> true
                    | Some _, None -> false
                    | Some kx, Some ky ->
                        priv'_at kx && sort_class.(kx) = sort_class.(ky))
              in
              if not ok_binds then (
                condense_profile.refused_binds <- condense_profile.refused_binds + 1;
                joint_trace (fun () ->
                    sprintf "seed refused: %s"
                      (String.concat ~sep:" "
                         (List.filter_map binds ~f:(fun (x, y) ->
                              match (Map.Poly.find index x, Map.Poly.find index y) with
                              | Some _, None ->
                                  Some (sprintf "%s->%s(image not in phi)"
                                          (Ident.name_of_tvar x) (Ident.name_of_tvar y))
                              | Some kx, Some ky
                                when not (priv'_at kx && sort_class.(kx) = sort_class.(ky)) ->
                                  Some (sprintf "%s->%s(not private or sort)"
                                          (Ident.name_of_tvar x) (Ident.name_of_tvar y))
                              | _ -> None))));
                None)
              else
                let sigma =
                  List.fold binds ~init:Int.Map.empty ~f:(fun acc (x, y) ->
                      match Map.Poly.find index x with
                      | Some kx -> Map.set acc ~key:kx ~data:(idx y)
                      | None -> acc)
                in
                let fixed =
                  List.fold fixd ~init:Int.Set.empty ~f:(fun acc x ->
                      match Map.Poly.find index x with
                      | Some k -> Set.add acc k
                      | None -> acc)
                in
                List.iter changed ~f:(fun k -> is_priv.(k) <- true);
                clear_nonempty failures;
                clear_nonempty ys_cache;
                (* the candidate filter of [inclusion_candidates] for the
                   variables private once the seed's atoms are dropped.  Only
                   [search] reads it ([ok] does not), so it is computed only
                   for a seed that reaches the search: of 43,195 seeds of one
                   resolvent 64 did, and computing it for every seed cost 83
                   of the call's 231 s.  [joint_incl_before_refusal] restores
                   the earlier order, for the test that the results agree. *)
                if inclusion_candidates && joint_incl_before_refusal then
                  compute_incl ();
                incl_stale := true;
                let touched =
                  Map.fold sigma ~init:Int.Set.empty ~f:(fun ~key ~data:_ acc ->
                      Set.union acc (Int.Set.of_list (lits_of key)))
                in
                seed_limit := !checks + joint_seed_checks;
                let res =
                  if Map.is_empty sigma then Some Int.Set.empty
                  else
                    match Set.find touched ~f:(fun i -> not (ok sigma fixed i)) with
                    | None when merge_doomed sigma fixed touched -> None
                    | None ->
                        let c0 = !checks in
                        condense_profile.seeds_searched <-
                          condense_profile.seeds_searched + 1;
                        if inclusion_candidates && not joint_incl_before_refusal
                        then compute_incl ();
                        let r = search sigma fixed touched in
                        if Option.is_none r then
                          joint_trace (fun () ->
                              sprintf "search failed: %d bound, %d touched, %d checks"
                                (Map.length sigma) (Set.length touched) (!checks - c0));
                        r
                    | Some i ->
                        condense_profile.refused_ok <- condense_profile.refused_ok + 1;
                        (* would a shape test have refused it: no live disjunct
                           other than [i] has [i]'s bag of symbols *)
                        if
                          not
                            (Array.existsi bag_ids ~f:(fun j b ->
                                 j <> i && alive.(j) && b = bag_ids.(i)))
                        then
                          condense_profile.refused_ok_shape <-
                            condense_profile.refused_ok_shape + 1;
                        joint_trace (fun () ->
                            let s = Formula.str_of (image sigma i) in
                            sprintf "touched disjunct without image: %s"
                              (String.prefix s 400));
                        None
                in
                match res with
                | Some dom ->
                    Array.iteri lvars ~f:(fun i vs ->
                        if not (Set.are_disjoint vs dom) then alive.(i) <- false);
                    kept_ps := Lazy.force kps;
                    kept_ns := Lazy.force kns;
                    clear_nonempty failures;
                    clear_nonempty ys_cache;
                    incl_stale := true;
                    n_joint := !n_joint + Set.length dps + Set.length dns;
                    Some ()
                | None ->
                    List.iter changed ~f:(fun k -> is_priv.(k) <- false);
                    clear_nonempty failures;
                    None)
      in
      match found with Some () -> joint_loop () | None -> ()
  in
  let lap k t0 =
    condense_profile.phase_s.(k) <-
      condense_profile.phase_s.(k) +. (Common.Clock.now_s () -. t0)
  in
  lap 0 prof_t0;
  prof_phase := 1;
  let t1 = Common.Clock.now_s () in
  if joint then joint_loop ();
  lap 1 t1;
  prof_phase := 2;
  let t2 = Common.Clock.now_s () in
  passes ();
  lap 2 t2;
  if condense_diag_on () && !checks >= max_checks then (
    eprintf "[condense-diag] capped call: %d disjuncts, private: %s\n" n
      (String.concat ~sep:" "
         (List.filter_mapi (Array.to_list vars) ~f:(fun k (x, s) ->
              if is_priv.(k) then
                Some (sprintf "%s:%s" (Ident.name_of_tvar x) (Term.str_of_sort s))
              else None)));
    Array.iteri canon_of ~f:(fun i c ->
        eprintf "[condense-diag] D%d%s %s\n" i (if alive.(i) then "" else "(dropped)")
          (Formula.str_of c));
    eprintf "%!");
  Option.iter joint_dropped ~f:(fun r -> r := !n_joint);
  Option.iter checks_used ~f:(fun r -> r := !checks);
  Option.iter nodes_used ~f:(fun r -> r := !nodes);
  if Array.for_all alive ~f:Fn.id && !n_joint = 0 then (ps, ns, phi)
  else
    ( !kept_ps,
      !kept_ns,
      Formula.or_of
        (List.filteri (Array.to_list lits_a) ~f:(fun i _ -> alive.(i))) )
