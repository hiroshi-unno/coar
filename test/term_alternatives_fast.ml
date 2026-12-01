(* Does [TermAlternatives.of_clause] with its one-pass forms give exactly what
   it gave before them?

   [of_clause] needs, of the Skolem keys a clause mentions, their order (outer
   keys first, [NestedKeys.order]) and each key's footprint (the keys of its
   class under nesting in either direction, transitively, and their results);
   and its one-point placement takes the keys one at a time, the first allowed
   key whose results occur only in predicate-free leaves.  The definitions
   compare every pair of keys and recompute each key's applications for each
   comparison, and the one-point step tested every key against every pending
   application and the whole tree; on a clause of several hundred keys that
   never finished.  [TermAlternatives.nesting] reads each key's applications
   once (reachability for the nesting, union-find for the classes, a count of
   blocking keys for the order), and the one-point step keeps a count per key
   and reads the tree once per step.

   What is checked: on random clauses (keys whose arguments mention other
   keys' results, cycles included; one third shaped for the one-point rule)
   the order and every footprint equal the definitions', and the whole
   [of_clause] equals the reference -- the previous [one_point] and
   [of_clause], copied here verbatim -- in environment, tree, product and the
   number of fresh names drawn from one counter.  Three mutants must each be
   told apart on some clause: the order taking the last eligible key, the
   class without transitivity, and the one-point step taking the last
   predicate-free key.  A stress case times the current form on 733 keys.
   With FILE arguments (the random part is then skipped), each file is solved by MuStrat with
   [config/solver/mustrat.json] in this process and every clause handed to
   [of_clause] that mentions a key (up to 150 keys, for the definitions'
   sake) is compared the same way, one line per clause as it comes, so a
   solve that does not end is run under a wall-clock cap; an [.smt2] file is
   read as an integer transition system whose termination is asked
   ([-p pltsterm]).  Run from the repository root:
     ./_build/default/test/term_alternatives_fast.exe [FILE ...] *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what);
  Out_channel.flush stdout

let pass what =
  incr ok;
  print_endline ("ok    " ^ what);
  Out_channel.flush stdout

module TA = MuStrat.Solver.TermAlternatives
module NK = MuStrat.Solver.NestedKeys

(* The footprint as [of_clause] computed it before the one-pass form, copied
   verbatim; [~transitive:false] is a mutant taking the direct neighbours
   only. *)
let ref_footprint ?(transitive = true) ~present phi key =
  let related k k' =
    let nested_in a b =
      let rets = NK.rets_of b phi in
      let nested = NK.nested_rets ~keys:present phi rets in
      List.exists (NK.rets_of a phi) ~f:(List.mem nested ~equal:Ident.tvar_equal)
    in
    nested_in k k' || nested_in k' k
  in
  let rec closure cls =
    let cls' =
      List.filter present ~f:(fun k ->
          List.mem cls k ~equal:Ident.tvar_equal || List.exists cls ~f:(related k))
    in
    if List.length cls' = List.length cls || not transitive then cls'
    else closure cls'
  in
  closure [ key ]
  |> List.concat_map ~f:(fun k -> k :: NK.rets_of k phi)
  |> Set.Poly.of_list

(* A mutant of [NestedKeys.order]: the LAST remaining key nested in no
   remaining key is taken. *)
let mutant_order ~keys t =
  let rets = List.map keys ~f:(fun k -> (k, NK.rets_of k t)) in
  let inside k k' =
    (not (Ident.tvar_equal k k'))
    && List.exists (NK.apps_of k t) ~f:(fun (args, _) ->
        let fvs = Set.Poly.union_list (List.map args ~f:Logic.ExtTerm.fvs_of) in
        List.exists (List.Assoc.find_exn ~equal:Ident.tvar_equal rets k') ~f:(Set.mem fvs))
  in
  let rec go acc = function
    | [] -> List.rev acc
    | remaining -> (
        match
          List.find (List.rev remaining) ~f:(fun k ->
              not (List.exists remaining ~f:(inside k)))
        with
        | Some k -> go (k :: acc) (List.filter remaining ~f:(Fn.non (Ident.tvar_equal k)))
        | None -> go (List.hd_exn remaining :: acc) (List.tl_exn remaining))
  in
  go [] keys


(* [TermAlternatives.one_point] and [of_clause] as they stood before the
   one-pass forms, copied verbatim (the reference of the whole-clause
   comparison below); [substitute] and [place] as they stood before
   [substitute] read only the footprint's keys for the nested results (a
   single key's form; [components] and the rest are the module's own). *)
module Reference = struct
  open MuStrat.Solver
  open TermAlternatives

  let substitute ~uni_senv ~taken k tree =
    let whole = to_term tree in
    let rets = NestedKeys.rets_of k.key whole in
    let local = rets @ NestedKeys.nested_rets ~keys:k.all_keys whole rets in
    let copies =
      List.map k.terms ~f:(fun term ->
          let term_fvs = Logic.ExtTerm.fvs_of term in
          let ren =
            NestedKeys.renaming local ~taken:(fun v ->
                Map.Poly.mem uni_senv v || Set.mem taken v
                || Set.mem term_fvs v)
          in
          let copy =
            map_leaves tree ~f:(fun leaf ->
                Logic.ExtTerm.rename ren
                @@ Logic.ExtTerm.subst
                     (Map.Poly.singleton k.key
                        (Logic.ExtTerm.mk_lambda k.params term))
                     leaf)
          in
          (Common.Ext.Map.rename_keys_map ren uni_senv, copy))
    in
    let uni_senv' =
      match copies with
      | [] -> List.fold local ~init:uni_senv ~f:Map.Poly.remove
      | _ -> Common.Ext.Map.force_merge_list (List.map copies ~f:fst)
    in
    ( uni_senv',
      Alts
        (List.concat_map copies ~f:(fun (_, c) ->
             match c with Alts cs -> cs | c -> [ c ])) )

  let rec place ~uni_senv ~taken ks tree =
    let subst_all uni_senv tree =
      List.fold ks ~init:(uni_senv, tree) ~f:(fun (uni_senv, tree) k ->
          substitute ~uni_senv ~taken k tree)
    in
    match (ks, tree) with
    | [], _ -> (uni_senv, tree)
    | _, ((And ts | Or ts) as node) ->
        let rebuild ts = match node with And _ -> And ts | _ -> Or ts in
        let arr = Array.of_list ts in
        let fvss = Array.map arr ~f:fvs_of in
        let uni_senv, parts =
          List.fold_map (components ks fvss) ~init:uni_senv
            ~f:(fun uni_senv idxs ->
              let kc =
                List.filter ks ~f:(fun k ->
                    List.exists idxs ~f:(fun i -> meets k fvss.(i)))
              in
              match idxs with
              | [ i ] -> place ~uni_senv ~taken kc arr.(i)
              | _ ->
                  let spanning, local =
                    List.partition_tf kc ~f:(fun k ->
                        List.count idxs ~f:(fun i -> meets k fvss.(i)) >= 2)
                  in
                  let uni_senv, sub =
                    List.fold_map idxs ~init:uni_senv ~f:(fun uni_senv i ->
                        place ~uni_senv ~taken
                          (List.filter local ~f:(fun k -> meets k fvss.(i)))
                          arr.(i))
                  in
                  List.fold spanning ~init:(uni_senv, rebuild sub)
                    ~f:(fun (uni_senv, tree) k ->
                      substitute ~uni_senv ~taken k tree))
        in
        (uni_senv, rebuild parts)
    | _, (Leaf _ | Alts _ | Bind _) -> subst_all uni_senv tree

  let one_point ~uni_senv ks tree =
    let exception Fallback in
    try
      let key_of v = List.find ks ~f:(fun k -> Ident.tvar_equal k.key v) in
      (* A key literal [not K(a, y)] as a disjunct of an [or] node (the
         clause's top counts as one), with [y] a universal of the clause. *)
      let key_app = function
        | Leaf l when Logic.BoolTerm.is_not l -> (
            match Logic.Term.let_apps (Logic.BoolTerm.let_not l) with
            | Logic.Var (v, _), args when Option.is_some (key_of v) -> (
                match List.rev args with
                | Logic.Var (y, _) :: rargs when Map.Poly.mem uni_senv y ->
                    Some (Option.value_exn (key_of v), List.rev rargs, y)
                | _ -> raise Fallback)
            | _ -> None)
        | _ -> None
      in
      (* The tree without its key literals, and each literal with the path
         (child indices from the root) of the [or] node it was a disjunct of;
         an [or] node left with no disjunct is [false]. *)
      let apps = ref [] in
      let rec strip path t =
        match t with
        | Or ts ->
            let kept =
              List.filter_mapi ts ~f:(fun i d ->
                  match key_app d with
                  | Some (k, args, y) ->
                      apps := (k, args, y, path) :: !apps;
                      None
                  | None -> Some (strip (path @ [ i ]) d))
            in
            (match kept with
            | [] -> Leaf (Logic.BoolTerm.mk_bool false)
            | [ d ] -> d
            | ds -> Or ds)
        | And ts -> And (List.mapi ts ~f:(fun i d -> strip (path @ [ i ]) d))
        | Leaf _ | Alts _ | Bind _ -> t
      in
      let body =
        match tree with
        | Or _ -> strip [] tree
        | t -> (
            match key_app t with
            | Some (k, args, y) ->
                apps := [ (k, args, y, []) ];
                Leaf (Logic.BoolTerm.mk_bool false)
            | None -> strip [] t)
      in
      let apps = List.rev !apps in
      (* [y] occurs in the original tree outside the node at [path] (its own
         literal and every other occurrence must lie inside that node, so that
         the one-point rule may be applied there). *)
      let occurs_outside path y =
        let rec go p t =
          if List.equal Int.equal p path then false
          else
            match t with
            | Leaf l -> Set.mem (Logic.ExtTerm.fvs_of l) y
            | Bind _ -> Set.mem (fvs_of t) y
            | And ts | Or ts | Alts ts ->
                List.existsi ts ~f:(fun i d -> go (p @ [ i ]) d)
        in
        go [] tree
      in
      if List.exists apps ~f:(fun (_, _, y, path) -> occurs_outside path y)
      then raise Fallback;
      let apps = List.map apps ~f:(fun (k, args, y, _) -> (k, args, y)) in
      let key_set = Set.Poly.of_list (List.map ks ~f:(fun k -> k.key)) in
      let rets = List.map apps ~f:(fun (_, _, y) -> y) in
      let args_fvs args =
        Set.Poly.union_list (List.map args ~f:Logic.ExtTerm.fvs_of)
      in
      let rets_of_key k apps =
        List.filter_map apps ~f:(fun (k', _, y) ->
            if Ident.tvar_equal k.key k'.key then Some y else None)
      in
      if
        (not (Set.is_empty (Set.inter (fvs_of body) key_set)))
        || List.contains_dup rets ~compare:Ident.tvar_compare
        || List.exists ks ~f:(fun k -> List.is_empty (rets_of_key k apps))
        || List.exists apps ~f:(fun (k, args, _) ->
               List.exists (rets_of_key k apps) ~f:(Set.mem (args_fvs args)))
      then raise Fallback;
      (* Each term as the right-hand side [s] of [ret = s], [ret] the key's
         last parameter. *)
      let rhs_of k term =
        match List.last k.params with
        | None -> raise Fallback
        | Some (ret, _) -> (
            let is_ret = function
              | Logic.Var (v, _) -> Ident.tvar_equal v ret
              | _ -> false
            in
            let free_of_ret t = not (Set.mem (Logic.ExtTerm.fvs_of t) ret) in
            match Logic.Term.let_apps term with
            | Logic.TyApp (Logic.Con (Logic.BoolTerm.Eq, _), _, _), [ a; b ]
              when is_ret a && free_of_ret b ->
                b
            | Logic.TyApp (Logic.Con (Logic.BoolTerm.Eq, _), _, _), [ a; b ]
              when is_ret b && free_of_ret a ->
                a
            | _ -> raise Fallback)
      in
      let rhss =
        List.map ks ~f:(fun k -> (k.key, List.map k.terms ~f:(rhs_of k)))
      in
      let pure_leaf t =
        Set.for_all (Logic.ExtTerm.fvs_of t) ~f:(Map.Poly.mem uni_senv)
      in
      let rec only_pure ys = function
        | Leaf t ->
            Set.is_empty (Set.inter (Logic.ExtTerm.fvs_of t) ys) || pure_leaf t
        | And ts | Or ts | Alts ts -> List.for_all ts ~f:(only_pure ys)
        | Bind _ as t -> only_pure ys (expand t)
      in
      (* [k], with its applications [kapps] (arguments and result), substituted
         at the smallest subformula of [tree] holding the results [ys]. *)
      let substitute_at k kapps ys tree =
        let params =
          List.map ~f:fst (List.take k.params (List.length k.params - 1))
        in
        let subs =
          List.map (List.Assoc.find_exn rhss ~equal:Ident.tvar_equal k.key)
            ~f:(fun s ->
              Map.Poly.of_alist_exn
              @@ List.map kapps ~f:(fun (args, y) ->
                  ( y,
                    Logic.ExtTerm.subst
                      (Map.Poly.of_alist_exn (List.zip_exn params args))
                      s )))
        in
        let meets t = not (Set.is_empty (Set.inter (fvs_of t) ys)) in
        let subst_here t =
          Alts
            (List.concat_map subs ~f:(fun sub ->
                 match map_leaves t ~f:(Logic.ExtTerm.subst sub) with
                 | Alts cs -> cs
                 | c -> [ c ]))
        in
        let rec go t =
          if not (meets t) then t
          else
            match t with
            | And ts | Or ts -> (
                let rebuild ts = match t with And _ -> And ts | _ -> Or ts in
                match List.partition_tf ts ~f:meets with
                | [ _ ], _ ->
                    rebuild (List.map ts ~f:(fun u -> if meets u then go u else u))
                | _, [] -> subst_here t
                | ms, others -> rebuild (others @ [ subst_here (rebuild ms) ]))
            | Leaf _ | Alts _ | Bind _ -> subst_here t
        in
        go tree
      in
      let rec loop tree pending =
        if List.is_empty pending then tree
        else
          let keys =
            List.dedup_and_sort
              ~compare:(fun a b -> Ident.tvar_compare a.key b.key)
              (List.map pending ~f:(fun (k, _, _) -> k))
          in
          let allowed =
            List.filter keys ~f:(fun k ->
                let ys = Set.Poly.of_list (rets_of_key k pending) in
                not
                  (List.exists pending ~f:(fun (k', args, _) ->
                       (not (Ident.tvar_equal k.key k'.key))
                       && not (Set.is_empty (Set.inter (args_fvs args) ys)))))
          in
          let k =
            match
              List.find allowed ~f:(fun k ->
                  only_pure (Set.Poly.of_list (rets_of_key k pending)) tree)
            with
            | Some k -> k
            | None -> ( match allowed with k :: _ -> k | [] -> raise Fallback)
          in
          let mine, others =
            List.partition_tf pending ~f:(fun (k', _, _) ->
                Ident.tvar_equal k.key k'.key)
          in
          let ys = Set.Poly.of_list (List.map mine ~f:(fun (_, _, y) -> y)) in
          loop
            (substitute_at k
               (List.map mine ~f:(fun (_, args, y) -> (args, y)))
               ys tree)
            others
      in
      let tree = loop body apps in
      Some (List.fold rets ~init:uni_senv ~f:Map.Poly.remove, tree)
    with Fallback -> None


  let of_clause ~dedup strat_fn (uni_senv, phi) =
    let fvs = Logic.ExtTerm.fvs_of phi in
    let present =
      Map.Poly.keys strat_fn |> List.filter ~f:(Set.mem fvs)
      |> fun keys -> NestedKeys.order ~keys phi
    in
    (* The nesting relation's classes: a key and the keys nested in it, or it
       in them, transitively. *)
    let related k k' =
      let nested_in a b =
        let rets = NestedKeys.rets_of b phi in
        let nested = NestedKeys.nested_rets ~keys:present phi rets in
        List.exists (NestedKeys.rets_of a phi)
          ~f:(List.mem nested ~equal:Ident.tvar_equal)
      in
      nested_in k k' || nested_in k' k
    in
    let rec closure cls =
      let cls' =
        List.filter present ~f:(fun k ->
            List.mem cls k ~equal:Ident.tvar_equal
            || List.exists cls ~f:(related k))
      in
      if List.length cls' = List.length cls then cls else closure cls'
    in
    let footprint_of key =
      closure [ key ]
      |> List.concat_map ~f:(fun k -> k :: NestedKeys.rets_of k phi)
      |> Set.Poly.of_list
    in
    let ks =
      List.map present ~f:(fun key ->
          let params, terms = Map.Poly.find_exn strat_fn key in
          {
            key;
            params;
            terms = dedup params terms;
            footprint = footprint_of key;
            all_keys = present;
            members = [];
            rows = [];
          })
    in
    let taken =
      Set.Poly.union_list
        (fvs
        :: List.concat_map ks ~f:(fun k ->
            List.map k.terms ~f:Logic.ExtTerm.fvs_of))
    in
    let whole =
      if List.is_empty ks then 1
      else
        List.fold ks ~init:1 ~f:(fun acc k ->
            let n = List.length k.terms in
            if acc > 1_000_000_000 / Int.max 1 n then 1_000_000_000 else acc * n)
    in
    (* A clause that mentions no key is kept as it is, so that it reaches the
       backend exactly as with the whole-clause substitution. *)
    if List.is_empty ks then (uni_senv, Leaf phi, whole)
    else
      let nnf_tree = of_nnf (Logic.ExtTerm.nnf_of phi) in
      let uni_senv, tree =
        match one_point ~uni_senv ks nnf_tree with
        | Some placed ->
            Atomic.incr one_point_count;
            placed
        | None -> place ~uni_senv ~taken ks nnf_tree
      in
      (uni_senv, tree, whole)

end


(* A mutant of the reference: among the allowed keys, the LAST whose results
   occur only in predicate-free leaves is taken. *)
module Mutant = struct
  open MuStrat.Solver
  open TermAlternatives

  let one_point ~uni_senv ks tree =
    let exception Fallback in
    try
      let key_of v = List.find ks ~f:(fun k -> Ident.tvar_equal k.key v) in
      (* A key literal [not K(a, y)] as a disjunct of an [or] node (the
         clause's top counts as one), with [y] a universal of the clause. *)
      let key_app = function
        | Leaf l when Logic.BoolTerm.is_not l -> (
            match Logic.Term.let_apps (Logic.BoolTerm.let_not l) with
            | Logic.Var (v, _), args when Option.is_some (key_of v) -> (
                match List.rev args with
                | Logic.Var (y, _) :: rargs when Map.Poly.mem uni_senv y ->
                    Some (Option.value_exn (key_of v), List.rev rargs, y)
                | _ -> raise Fallback)
            | _ -> None)
        | _ -> None
      in
      (* The tree without its key literals, and each literal with the path
         (child indices from the root) of the [or] node it was a disjunct of;
         an [or] node left with no disjunct is [false]. *)
      let apps = ref [] in
      let rec strip path t =
        match t with
        | Or ts ->
            let kept =
              List.filter_mapi ts ~f:(fun i d ->
                  match key_app d with
                  | Some (k, args, y) ->
                      apps := (k, args, y, path) :: !apps;
                      None
                  | None -> Some (strip (path @ [ i ]) d))
            in
            (match kept with
            | [] -> Leaf (Logic.BoolTerm.mk_bool false)
            | [ d ] -> d
            | ds -> Or ds)
        | And ts -> And (List.mapi ts ~f:(fun i d -> strip (path @ [ i ]) d))
        | Leaf _ | Alts _ | Bind _ -> t
      in
      let body =
        match tree with
        | Or _ -> strip [] tree
        | t -> (
            match key_app t with
            | Some (k, args, y) ->
                apps := [ (k, args, y, []) ];
                Leaf (Logic.BoolTerm.mk_bool false)
            | None -> strip [] t)
      in
      let apps = List.rev !apps in
      (* [y] occurs in the original tree outside the node at [path] (its own
         literal and every other occurrence must lie inside that node, so that
         the one-point rule may be applied there). *)
      let occurs_outside path y =
        let rec go p t =
          if List.equal Int.equal p path then false
          else
            match t with
            | Leaf l -> Set.mem (Logic.ExtTerm.fvs_of l) y
            | Bind _ -> Set.mem (fvs_of t) y
            | And ts | Or ts | Alts ts ->
                List.existsi ts ~f:(fun i d -> go (p @ [ i ]) d)
        in
        go [] tree
      in
      if List.exists apps ~f:(fun (_, _, y, path) -> occurs_outside path y)
      then raise Fallback;
      let apps = List.map apps ~f:(fun (k, args, y, _) -> (k, args, y)) in
      let key_set = Set.Poly.of_list (List.map ks ~f:(fun k -> k.key)) in
      let rets = List.map apps ~f:(fun (_, _, y) -> y) in
      let args_fvs args =
        Set.Poly.union_list (List.map args ~f:Logic.ExtTerm.fvs_of)
      in
      let rets_of_key k apps =
        List.filter_map apps ~f:(fun (k', _, y) ->
            if Ident.tvar_equal k.key k'.key then Some y else None)
      in
      if
        (not (Set.is_empty (Set.inter (fvs_of body) key_set)))
        || List.contains_dup rets ~compare:Ident.tvar_compare
        || List.exists ks ~f:(fun k -> List.is_empty (rets_of_key k apps))
        || List.exists apps ~f:(fun (k, args, _) ->
               List.exists (rets_of_key k apps) ~f:(Set.mem (args_fvs args)))
      then raise Fallback;
      (* Each term as the right-hand side [s] of [ret = s], [ret] the key's
         last parameter. *)
      let rhs_of k term =
        match List.last k.params with
        | None -> raise Fallback
        | Some (ret, _) -> (
            let is_ret = function
              | Logic.Var (v, _) -> Ident.tvar_equal v ret
              | _ -> false
            in
            let free_of_ret t = not (Set.mem (Logic.ExtTerm.fvs_of t) ret) in
            match Logic.Term.let_apps term with
            | Logic.TyApp (Logic.Con (Logic.BoolTerm.Eq, _), _, _), [ a; b ]
              when is_ret a && free_of_ret b ->
                b
            | Logic.TyApp (Logic.Con (Logic.BoolTerm.Eq, _), _, _), [ a; b ]
              when is_ret b && free_of_ret a ->
                a
            | _ -> raise Fallback)
      in
      let rhss =
        List.map ks ~f:(fun k -> (k.key, List.map k.terms ~f:(rhs_of k)))
      in
      let pure_leaf t =
        Set.for_all (Logic.ExtTerm.fvs_of t) ~f:(Map.Poly.mem uni_senv)
      in
      let rec only_pure ys = function
        | Leaf t ->
            Set.is_empty (Set.inter (Logic.ExtTerm.fvs_of t) ys) || pure_leaf t
        | And ts | Or ts | Alts ts -> List.for_all ts ~f:(only_pure ys)
        | Bind _ as t -> only_pure ys (expand t)
      in
      (* [k], with its applications [kapps] (arguments and result), substituted
         at the smallest subformula of [tree] holding the results [ys]. *)
      let substitute_at k kapps ys tree =
        let params =
          List.map ~f:fst (List.take k.params (List.length k.params - 1))
        in
        let subs =
          List.map (List.Assoc.find_exn rhss ~equal:Ident.tvar_equal k.key)
            ~f:(fun s ->
              Map.Poly.of_alist_exn
              @@ List.map kapps ~f:(fun (args, y) ->
                  ( y,
                    Logic.ExtTerm.subst
                      (Map.Poly.of_alist_exn (List.zip_exn params args))
                      s )))
        in
        let meets t = not (Set.is_empty (Set.inter (fvs_of t) ys)) in
        let subst_here t =
          Alts
            (List.concat_map subs ~f:(fun sub ->
                 match map_leaves t ~f:(Logic.ExtTerm.subst sub) with
                 | Alts cs -> cs
                 | c -> [ c ]))
        in
        let rec go t =
          if not (meets t) then t
          else
            match t with
            | And ts | Or ts -> (
                let rebuild ts = match t with And _ -> And ts | _ -> Or ts in
                match List.partition_tf ts ~f:meets with
                | [ _ ], _ ->
                    rebuild (List.map ts ~f:(fun u -> if meets u then go u else u))
                | _, [] -> subst_here t
                | ms, others -> rebuild (others @ [ subst_here (rebuild ms) ]))
            | Leaf _ | Alts _ | Bind _ -> subst_here t
        in
        go tree
      in
      let rec loop tree pending =
        if List.is_empty pending then tree
        else
          let keys =
            List.dedup_and_sort
              ~compare:(fun a b -> Ident.tvar_compare a.key b.key)
              (List.map pending ~f:(fun (k, _, _) -> k))
          in
          let allowed =
            List.filter keys ~f:(fun k ->
                let ys = Set.Poly.of_list (rets_of_key k pending) in
                not
                  (List.exists pending ~f:(fun (k', args, _) ->
                       (not (Ident.tvar_equal k.key k'.key))
                       && not (Set.is_empty (Set.inter (args_fvs args) ys)))))
          in
          let k =
            match
              List.find (List.rev allowed) ~f:(fun k ->
                  only_pure (Set.Poly.of_list (rets_of_key k pending)) tree)
            with
            | Some k -> k
            | None -> ( match allowed with k :: _ -> k | [] -> raise Fallback)
          in
          let mine, others =
            List.partition_tf pending ~f:(fun (k', _, _) ->
                Ident.tvar_equal k.key k'.key)
          in
          let ys = Set.Poly.of_list (List.map mine ~f:(fun (_, _, y) -> y)) in
          loop
            (substitute_at k
               (List.map mine ~f:(fun (_, args, y) -> (args, y)))
               ys tree)
            others
      in
      let tree = loop body apps in
      Some (List.fold rets ~init:uni_senv ~f:Map.Poly.remove, tree)
    with Fallback -> None


  let of_clause ~dedup strat_fn (uni_senv, phi) =
    let fvs = Logic.ExtTerm.fvs_of phi in
    let present =
      Map.Poly.keys strat_fn |> List.filter ~f:(Set.mem fvs)
      |> fun keys -> NestedKeys.order ~keys phi
    in
    (* The nesting relation's classes: a key and the keys nested in it, or it
       in them, transitively. *)
    let related k k' =
      let nested_in a b =
        let rets = NestedKeys.rets_of b phi in
        let nested = NestedKeys.nested_rets ~keys:present phi rets in
        List.exists (NestedKeys.rets_of a phi)
          ~f:(List.mem nested ~equal:Ident.tvar_equal)
      in
      nested_in k k' || nested_in k' k
    in
    let rec closure cls =
      let cls' =
        List.filter present ~f:(fun k ->
            List.mem cls k ~equal:Ident.tvar_equal
            || List.exists cls ~f:(related k))
      in
      if List.length cls' = List.length cls then cls else closure cls'
    in
    let footprint_of key =
      closure [ key ]
      |> List.concat_map ~f:(fun k -> k :: NestedKeys.rets_of k phi)
      |> Set.Poly.of_list
    in
    let ks =
      List.map present ~f:(fun key ->
          let params, terms = Map.Poly.find_exn strat_fn key in
          {
            key;
            params;
            terms = dedup params terms;
            footprint = footprint_of key;
            all_keys = present;
            members = [];
            rows = [];
          })
    in
    let taken =
      Set.Poly.union_list
        (fvs
        :: List.concat_map ks ~f:(fun k ->
            List.map k.terms ~f:Logic.ExtTerm.fvs_of))
    in
    let whole =
      if List.is_empty ks then 1
      else
        List.fold ks ~init:1 ~f:(fun acc k ->
            let n = List.length k.terms in
            if acc > 1_000_000_000 / Int.max 1 n then 1_000_000_000 else acc * n)
    in
    (* A clause that mentions no key is kept as it is, so that it reaches the
       backend exactly as with the whole-clause substitution. *)
    if List.is_empty ks then (uni_senv, Leaf phi, whole)
    else
      let nnf_tree = of_nnf (Logic.ExtTerm.nnf_of phi) in
      let uni_senv, tree =
        match one_point ~uni_senv ks nnf_tree with
        | Some placed ->
            Atomic.incr one_point_count;
            placed
        | None ->
            place ~uni_senv ~taken ~inner:(Hash_set.Poly.create ())
              ~heads:
                (MuStrat.Solver.ChoiceScope.heads ~uni_senv
                   ~is_key:(Map.Poly.mem strat_fn)
                   (Logic.ExtTerm.nnf_of phi))
              ~outside:Set.Poly.empty ks nnf_tree
      in
      (uni_senv, tree, whole)

end

let str_keys ks = String.concat ~sep:"," (List.map ks ~f:Ident.name_of_tvar)

(* [None] when the one-pass form agrees with the definitions on [keys]
   (the keys of the strategy) and [phi], else what differs. *)
let compare_on ~keys phi =
  let fvs = Logic.ExtTerm.fvs_of phi in
  let keys = List.filter keys ~f:(Set.mem fvs) in
  let present = NK.order ~keys phi in
  let order, footprint = TA.nesting ~keys phi in
  if not (List.equal Ident.tvar_equal present order) then
    Some (sprintf "order %s, expected %s" (str_keys order) (str_keys present))
  else
    List.find_map present ~f:(fun k ->
        if Set.equal (footprint k) (ref_footprint ~present phi k) then None
        else Some ("footprint of " ^ Ident.name_of_tvar k))

let rec tree_equal a b =
  match (a, b) with
  | TA.Leaf t, TA.Leaf u -> Stdlib.(t = u)
  | TA.And xs, TA.And ys | TA.Or xs, TA.Or ys | TA.Alts xs, TA.Alts ys ->
      List.equal tree_equal xs ys
  | _ -> false

(* [of_clause] run by [f], from the fresh-name counter [c]: its result or
   its exception, and the counter after it. *)
let run_from c f =
  Atomic.set Ident.tvar_count c;
  let r = try Ok (f ()) with e -> Error (Exn.to_string e) in
  (r, Atomic.get Ident.tvar_count)

(* [None] when the reference ([of_clause] before the one-pass forms) and the
   current [of_clause] return the same environment, tree and product from the
   same fresh-name counter and leave the counter at the same value, else
   what differs.  The strategy's term sets are deduplicated once beforehand,
   so that both are given the same terms; the counter is restored. *)
let compare_whole ?(reference = Reference.of_clause) ~dedup strat clause =
  let strat =
    Map.Poly.map strat ~f:(fun (params, terms) ->
        (params, Set.Poly.of_list (dedup params terms)))
  in
  let dedup _ terms = Set.to_list terms in
  let c = Atomic.get Ident.tvar_count in
  let r1, c1 = run_from c (fun () -> reference ~dedup strat clause) in
  let r2, c2 = run_from c (fun () -> TA.of_clause ~dedup strat clause) in
  Atomic.set Ident.tvar_count c;
  match (r1, r2) with
  | Error e1, Error e2 ->
      if String.equal e1 e2 then None else Some ("exceptions " ^ e1 ^ " / " ^ e2)
  | Ok (u1, t1, w1), Ok (u2, t2, w2) ->
      if not (Stdlib.( = ) (Map.Poly.to_alist u1) (Map.Poly.to_alist u2)) then
        let () =
          if Option.is_some (Sys.getenv "TAF_DEBUG") then (
            printf "CLAUSE %s\n" (Logic.ExtTerm.str_of (snd clause));
            Map.Poly.iteri strat ~f:(fun ~key ~data:(_, ts) ->
                printf "KEY %s: %s\n" (Ident.name_of_tvar key)
                  (String.concat ~sep:" | "
                     (List.map (Set.to_list ts) ~f:Logic.ExtTerm.str_of)));
            printf "TREE %s\n" (Logic.ExtTerm.str_of (TA.to_term t2)))
        in
        let names u =
          Set.Poly.of_list (List.map (Map.Poly.keys u) ~f:Ident.name_of_tvar)
        in
        Some
          (sprintf "environment (counters %d / %d) (only in the reference: %s; only here: %s)"
             (c1 - c) (c2 - c)
             (String.concat ~sep:","
                (Set.to_list (Set.diff (names u1) (names u2))))
             (String.concat ~sep:","
                (Set.to_list (Set.diff (names u2) (names u1)))))
      else if not (tree_equal t1 t2) then Some "tree"
      else if w1 <> w2 then Some "product"
      else if c1 <> c2 then Some (sprintf "fresh names drawn %d / %d" (c1 - c) (c2 - c))
      else None
  | Error e, Ok _ -> Some ("the reference raised " ^ e)
  | Ok _, Error e -> Some ("the current form raised " ^ e)

let tv s = Ident.Tvar s
let int = T_int.SInt
let lint = Logic.IntTerm.SInt
let v name = Term.mk_var (tv name) int

(* A random clause: [nkeys] keys [K<i>], each applied one to three times as a
   literal [not K<i>(a, b, r)] with a fresh result [r<i>_<j>] (now and then
   positively, or under a conjunction, which the one-point placement
   declines), each argument a sum of a base variable and, often, a result of
   a random key (so nesting chains, cycles and keys unrelated to any other
   occur); pure comparisons among the results and the base variables; all
   grouped into a random tree of [and]/[or].  Each key's terms are one to
   three of [py = p1], [py = p2], [py = c] and, rarely, [py > p1] (not of the
   one-point form).  Returns the keys, the clause, the strategy and the
   clause's universals. *)
let random_clause ?(max_terms = 3) ?(one_point_shape = false)
    ?(general_terms = false) nkeys =
  let pick l = List.nth_exn l (Random.int (List.length l)) in
  let napps = Array.init nkeys ~f:(fun _ -> 1 + Random.int 3) in
  let ret i j = sprintf "r%d_%d" i j in
  let some_ret_below n =
    let i = Random.int n in
    ret i (Random.int napps.(i))
  in
  let some_ret () = some_ret_below nkeys in
  let base = [ "x"; "y"; "z" ] in
  (* an argument of key [i]: in the one-point shape it mentions only results
     of keys with a smaller index, so that the nesting is acyclic and no key
     mentions its own results, as a Skolemisation produces *)
  let arg i =
    let b = v (pick base) in
    (* with [general_terms], mostly keys unrelated by nesting *)
    if Random.int 3 = 0 || (general_terms && Random.int 6 > 0) then b
    else if one_point_shape then
      if i = 0 then b else T_int.mk_add b (v (some_ret_below i))
    else T_int.mk_add b (v (some_ret ()))
  in
  let lits =
    List.concat
    @@ List.init nkeys ~f:(fun i ->
        List.init napps.(i) ~f:(fun j ->
            let args = [ arg i; arg i; v (ret i j) ] in
            let a =
              Formula.mk_atom
              @@ Atom.mk_pvar_app (Ident.Pvar (sprintf "K%d" i))
                   (List.map args ~f:(fun _ -> int))
                   args
            in
            if (not one_point_shape) && Random.int 40 = 0 then a
            else Formula.mk_neg a))
  in
  let pures =
    List.init (1 + Random.int (nkeys + 1)) ~f:(fun _ ->
        let a () = if Random.bool () then v (some_ret ()) else v (pick base) in
        (pick [ Formula.gt; Formula.geq; Formula.eq ]) (a ()) (a ()))
  in
  (* a head [not H(x, y, z)] fixing the base variables for the whole clause,
     as a fixpoint equation's head does: every universal of the clause is then
     a head parameter or a key's result, so no copy renames a universal apart
     (that case is the check's own, [test/term_alternatives.exe]) *)
  let head =
    Formula.mk_neg @@ Formula.mk_atom
    @@ Atom.mk_pvar_app (Ident.Pvar "H")
         (List.map base ~f:(fun _ -> int))
         (List.map base ~f:v)
  in
  let leaves = List.permute ((head :: lits) @ pures) in
  let rec group = function
    | [] -> Formula.mk_true ()
    | [ l ] -> l
    | ls ->
        let k = 1 + Random.int (List.length ls - 1) in
        let l1, l2 = List.split_n ls k in
        let parts = [ group l1; group l2 ] in
        if (not one_point_shape) && Random.int 4 = 0 then Formula.and_of parts
        else Formula.or_of parts
  in
  let ps = [ (tv "p1", lint); (tv "p2", lint); (tv "py", lint) ] in
  let pv x = Logic.ExtTerm.mk_var (tv x) in
  let term () =
    match Random.int 13 with
    | c when general_terms ->
        (* never of the one-point form [py = s] *)
        Logic.ExtTerm.gt_of (pv "py")
          (if c < 4 then pv "p1"
           else if c < 8 then pv "p2"
           else Logic.ExtTerm.mk_int (Z.of_int c))
    | 0 when not one_point_shape -> Logic.ExtTerm.gt_of (pv "py") (pv "p1")
    | 1 | 2 | 3 | 4 -> Logic.BoolTerm.eq_of lint (pv "py") (pv "p1")
    | 5 | 6 | 7 | 8 -> Logic.BoolTerm.eq_of lint (pv "py") (pv "p2")
    | c -> Logic.BoolTerm.eq_of lint (pv "py") (Logic.ExtTerm.mk_int (Z.of_int c))
  in
  let keys = List.init nkeys ~f:(fun i -> tv (sprintf "K%d" i)) in
  let strat =
    Map.Poly.of_alist_exn
    @@ List.map keys ~f:(fun k ->
        (k, (ps, Set.Poly.of_list (List.init (1 + Random.int max_terms) ~f:(fun _ -> term ())))))
  in
  let uni_senv =
    Map.Poly.of_alist_exn
    @@ List.map
         (base
         @ List.concat
             (List.init nkeys ~f:(fun i -> List.init napps.(i) ~f:(ret i))))
         ~f:(fun x -> (tv x, lint))
  in
  (keys, Logic.ExtTerm.of_old_formula (group leaves), strat, uni_senv)

let random_part () =
  Random.init 20261014;
  let agreed = ref 0 and whole_agreed = ref 0 and one_point = ref 0 in
  let order_told = ref false and fp_told = ref false and loop_told = ref false in
  let total = 1000 in
  let dedup _ terms = Set.to_list terms in
  for c = 1 to total do
    let keys, phi, strat, uni_senv =
      if c mod 4 = 0 then random_clause ~max_terms:1 ~one_point_shape:true (8 + Random.int 13)
      else random_clause (1 + Random.int 6)
    in
    (match compare_on ~keys phi with
    | None -> incr agreed
    | Some what -> fail (sprintf "random clause %d: %s" c what));
    let before = Atomic.get TA.one_point_count in
    (match compare_whole ~dedup strat (uni_senv, phi) with
    | None -> incr whole_agreed
    | Some what -> fail (sprintf "random clause %d, of_clause: %s" c what));
    if Atomic.get TA.one_point_count > before then incr one_point;
    if
      Option.is_some
        (compare_whole ~reference:Mutant.of_clause ~dedup strat (uni_senv, phi))
    then loop_told := true;
    let present = NK.order ~keys phi in
    if not (List.equal Ident.tvar_equal present (mutant_order ~keys phi)) then
      order_told := true;
    if
      List.exists present ~f:(fun k ->
          not
            (Set.equal
               (ref_footprint ~present phi k)
               (ref_footprint ~transitive:false ~present phi k)))
    then fp_told := true
  done;
  if !agreed = total then
    pass (sprintf "random clauses: order and footprints agree on %d of %d" !agreed total);
  if !whole_agreed = total then
    pass
      (sprintf
         "random clauses: of_clause equals the reference on %d of %d (%d placed \
          by the one-point rule; %d runs of keys substituted in one traversal)"
         !whole_agreed total !one_point (Atomic.get TA.batched_runs));
  if !order_told then pass "the order mutant (last eligible key) is told apart"
  else fail "the order mutant is never told apart";
  if !fp_told then pass "the footprint mutant (no transitivity) is told apart"
  else fail "the footprint mutant is never told apart";
  if !loop_told then pass "the one-point mutant (last predicate-free key) is told apart"
  else fail "the one-point mutant is never told apart";
  (* a larger clause compared against the definitions, then a stress case
     timed for the current form alone *)
  let keys, phi, strat, uni_senv = random_clause ~max_terms:1 ~one_point_shape:true 40 in
  (match (compare_on ~keys phi, compare_whole ~dedup strat (uni_senv, phi)) with
  | None, None -> pass "40 keys: agrees with the reference"
  | Some what, _ | _, Some what -> fail ("40 keys: " ^ what));
  let keys, phi, strat, uni_senv = random_clause ~max_terms:1 ~one_point_shape:true 733 in
  let t0 = Time_ns.now () in
  let order, _ = TA.nesting ~keys phi in
  let _, tree, _ = TA.of_clause ~dedup strat (uni_senv, phi) in
  let secs = Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t0) in
  if List.length order = 733 && Float.(secs < 60.) then
    pass
      (sprintf "733 keys: nesting and of_clause (%d alternatives) in %.2f s"
         (TA.num_alternatives tree) secs)
  else fail (sprintf "733 keys: %d keys ordered in %.2f s" (List.length order) secs);
  (* clauses whose keys mostly have one term each and are often unrelated by
     nesting, outside the one-point shape: the runs [substitute_seq] does in
     one traversal, against the reference's one key at a time *)
  let before = Atomic.get TA.batched_runs in
  let agreed = ref 0 and total = 400 in
  for c = 1 to total do
    let _, phi, strat, uni_senv =
      random_clause
        ~max_terms:(if c mod 2 = 0 then 1 else 2)
        ~general_terms:true (4 + Random.int 12)
    in
    match compare_whole ~dedup strat (uni_senv, phi) with
    | None -> incr agreed
    | Some what -> fail (sprintf "single-term clause %d, of_clause: %s" c what)
  done;
  let runs = Atomic.get TA.batched_runs - before in
  if !agreed = total && runs > 0 then
    pass
      (sprintf
         "single-term clauses: of_clause equals the reference on %d of %d (%d \
          runs of keys substituted in one traversal)"
         !agreed total runs)
  else if runs = 0 then fail "single-term clauses: no run substituted in one traversal"

(* The muCLP problem a file states: a [.hes] file read as it is, an [.smt2]
   file read as a probabilistic-free integer transition system whose
   termination is asked ([-p pltsterm]), converted as the solver converts
   it. *)
let muclp_of_file file =
  let print _ = () in
  if String.is_suffix file ~suffix:".smt2" then
    Or_error.map (PLTS.Parser.from_file ~print file) ~f:(fun plts ->
        let lts = PLTS.Problem.lts_of ~print plts in
        let mode = PLTS.Problem.lts_mode_of PLTS.Problem.Term in
        let lvs, cps, lts = LTS.Problem.analyze ~print lts in
        MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
          (lts, mode))
  else MuCLP.Util.from_file ~print file

(* Every clause a real solve of [file] hands to [of_clause] that mentions a
   key, compared as above, one line each as it comes (the solve may not end:
   run this under a wall-clock cap and count the lines); the reference is
   skipped on clauses of more than 150 keys, whose definitions do not finish. *)
let real_part file =
  let json = Yojson.Safe.from_file "./config/solver/mustrat.json" in
  let cfg =
    match json with
    | `List [ `String "MuStrat"; inner ] -> (
        match MuStrat.Config.of_yojson inner with
        | Ok c -> Or_error.ok_exn (MuStrat.Config.instantiate_ext_files c)
        | Error e -> failwith e)
    | _ -> failwith "unexpected mustrat.json"
  in
  let module S = MuStrat.Solver.Make (struct
    let config = cfg
  end) in
  let seen = ref 0 and inside = ref false in
  TA.clause_observer :=
    (fun ~dedup strat (uni_senv, phi) ->
      let keys = Map.Poly.keys strat in
      let fvs = Logic.ExtTerm.fvs_of phi in
      let n = List.count keys ~f:(Set.mem fvs) in
      if (not !inside) && n > 0 then (
        incr seen;
        if n > 150 then
          printf "skipped %s clause %d (%d keys)\n%!" file !seen n
        else (
          inside := true;
          let t0 = Time_ns.now () in
          let r =
            match compare_on ~keys phi with
            | Some what -> Some what
            | None -> compare_whole ~dedup strat (uni_senv, phi)
          in
          inside := false;
          let secs = Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t0) in
          match r with
          | None ->
              pass (sprintf "%s clause %d (%d keys) agrees (%.2f s)" file !seen n secs)
          | Some what -> fail (sprintf "%s clause %d (%d keys): %s" file !seen n what))));
  match muclp_of_file file with
  | Ok muclp -> ignore (S.solve muclp)
  | Error e -> fail (file ^ ": " ^ Error.to_string_hum e)

let () =
  (match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] -> random_part ()
  | files -> List.iter files ~f:real_part);
  printf "%d ok, %d violation(s)\n" !ok !bad;
  if !bad > 0 then exit 1
