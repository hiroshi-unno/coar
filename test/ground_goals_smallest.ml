(* Does the ground split's smallest-derivation search ([derive_smallest],
   used under [split_ground_goals_first]) keep its contract, and do the two
   derivation sizes the split reports count what they say?

   On random ground CHC systems shaped like a strategy check -- a state
   predicate [U(i)] whose clauses conjoin one move atom [D_k(i)] per move of a
   branching player, each move atom defined by a clause through a successor
   state [U(j)] and, at random, by a body-free clause whose constraint is true
   or false, listed in a random order -- it checks:
   - the split derives the query with the smallest search exactly when it
     derives it with the depth-first one, and both agree with a least-model
     oracle over the ground atoms;
   - every node of a derivation found either way applies a clause of its own
     head whose constraint is true, with its children the clause's body atoms;
   - the smallest search's tree has the least size of any derivation, although
     its exploration stops at an atom with a body-free instance, against an
     independent oracle (a Bellman-Ford iteration of "one plus the body's
     sizes, least over the clauses"), and every atom with a body-free clause
     whose constraint is true is a leaf in it;
   - [size] (counted once per distinct conclusion) equals the size of the tree
     counted node by node, and [shared_size] the number of distinct
     conclusions counted by walking the whole tree;
   - on a chain of [d] states with two moves each, one of which a body-free
     clause settles but is listed after the move's step, the depth-first tree
     has at least [2^d] nodes and the smallest one [3 d + 2];
   - the smallest search proves the query underivable ([Won]) exactly where
     the oracle derives nothing, on systems whose clauses are all ground; it
     never does where the query is derivable, also when its exploration is
     cut by a tiny budget or meets a clause whose variable the head leaves
     open (which keeps the win from being read on some system);
   - with [~stop_at_root] (the exploration stopped once the leaf is
     derivable): the outcome kind is the full exploration's on every system,
     at an ample and at a tiny budget; a derivation it returns is valid and
     never smaller than the least; it explores no more atoms; and on a chain
     whose leaf is derivable after four atoms while the chain goes on without end
     it explores four atoms where the full exploration explores the chain;
   - mutation: the depth-first search, which keeps the first derivation it
     meets, misses the least size on some system; a size counted over
     distinct conclusions differs from the tree's on some derivation; and a
     rule reading every leaf the cut exploration failed on as underivable
     would claim a win on some derivable system.

   Build and run from the repository root with
     dune build test/ground_goals_smallest.exe && ./_build/default/test/ground_goals_smallest.exe *)

open Core
open Ast
open Ast.LogicOld
module G = MuStrat.GroundGoals

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" label)

let int_atom name i : G.atom = (Ident.Pvar name, [ T_int.SInt ], [ T_int.from_int i ])

let clause ?(constr = Formula.mk_true ()) head body =
  { G.senv = []; head; body; constr }

(* A random system over [n] states and [m] moves.  [U(i)] has a fact clause
   (with probability 1/4) or one clause conjoining its moves' atoms, or both;
   each [D_k(i)] has a clause through [U(succ)] and, at random, a body-free
   clause with a true or a false constraint, the two in a random order.  One
   goal: [<= U(0)]. *)
let random_system rng =
  let n = 2 + Random.State.int rng 6 in
  let m = 1 + Random.State.int rng 3 in
  let cs = ref [] in
  let add c = cs := c :: !cs in
  for i = 0 to n - 1 do
    let moves = List.init m ~f:(fun k -> int_atom (sprintf "D%d" k) i) in
    let fact = Random.State.int rng 4 = 0 in
    let step = (not fact) || Random.State.bool rng in
    if fact then add (clause (Some (int_atom "U" i)) []);
    if step then add (clause (Some (int_atom "U" i)) moves);
    List.iteri moves ~f:(fun k d ->
        let through =
          clause (Some d) [ int_atom "U" (Random.State.int rng n) ]
        in
        let settled =
          match Random.State.int rng 3 with
          | 0 -> None
          | 1 -> Some (clause (Some d) [])
          | _ -> Some (clause ~constr:(Formula.mk_false ()) (Some d) [])
        in
        ignore k;
        match settled with
        | None -> add through
        | Some s ->
            if Random.State.bool rng then (
              add through;
              add s)
            else (
              add s;
              add through))
  done;
  add (clause None [ int_atom "U" 0 ]);
  (* with probability 1/8, one more clause [D0(0) <= U(x)] whose variable the
     head leaves open: no exploration that reaches it is complete; the
     oracle reads it as its instances over the states [0 .. n-1], the only
     ones [U] has clauses for *)
  let open_clause =
    if Random.State.int rng 8 = 0 then
      let x = Ident.Tvar "x" in
      Some
        ( { G.senv = [ (x, T_int.SInt) ];
            head = Some (int_atom "D0" 0);
            body = [ (Ident.Pvar "U", [ T_int.SInt ], [ Term.mk_var x T_int.SInt ]) ];
            constr = Formula.mk_true () },
          List.init n ~f:(fun j -> clause (Some (int_atom "D0" 0)) [ int_atom "U" j ]) )
    else None
  in
  let cs = List.rev !cs in
  match open_clause with
  | None -> (cs, cs)
  | Some (c, ground) -> (cs @ [ c ], cs @ ground)

let akey ((p, _, args) : G.atom) = G.key p args

(* the ground atoms derivable from [cs]: the least model *)
let least_model cs =
  let model = Hash_set.create (module String) in
  let rec fix () =
    let changed = ref false in
    List.iter cs ~f:(fun (c : G.clause) ->
        match c.head with
        | Some h
          when (not (Hash_set.mem model (akey h)))
               && Formula.is_true (Evaluator.simplify c.constr)
               && List.for_all c.body ~f:(fun a -> Hash_set.mem model (akey a))
          ->
            Hash_set.add model (akey h);
            changed := true
        | _ -> ());
    if !changed then fix ()
  in
  fix ();
  model

let derivable cs =
  let model = least_model cs in
  List.exists cs ~f:(fun (c : G.clause) ->
      Option.is_none c.head
      && List.for_all c.body ~f:(fun a -> Hash_set.mem model (akey a)))

let rec tree_size (n : G.node) =
  1 + List.sum (module Int) n.children ~f:tree_size

let distinct_by_walk (n : G.node) =
  let seen = Hash_set.create (module String) in
  let rec go (n : G.node) =
    Hash_set.add seen (G.key n.pvar n.args);
    List.iter n.children ~f:go
  in
  go n;
  Hash_set.length seen

(* every node applies a clause of its own head with a true constraint, its
   children being the clause's body atoms in order *)
let rec valid (n : G.node) =
  (match n.clause.head with
  | None -> String.equal (Ident.name_of_pvar n.pvar) "query!0"
  | Some (p, _, args) ->
      String.equal (akey (p, [], args)) (G.key n.pvar n.args))
  && Formula.is_true (Evaluator.simplify n.clause.constr)
  && List.length n.clause.body = List.length n.children
  && List.for_all2_exn n.clause.body n.children ~f:(fun a c ->
      String.equal (akey a) (G.key c.pvar c.args))
  && List.for_all n.children ~f:valid

(* every node whose atom has a body-free clause with a true constraint is a
   leaf derived by such a clause *)
let leaf_where_settled cs (n : G.node) =
  let settled = Hash_set.create (module String) in
  List.iter cs ~f:(fun (c : G.clause) ->
      match c.head with
      | Some h
        when List.is_empty c.body
             && Formula.is_true (Evaluator.simplify c.constr) ->
          Hash_set.add settled (akey h)
      | _ -> ());
  let rec go (n : G.node) =
    ((not (Hash_set.mem settled (G.key n.pvar n.args)))
    || List.is_empty n.clause.body)
    && List.for_all n.children ~f:go
  in
  go n

let root_of = function G.Derived { root; _ } -> Some root | _ -> None
let is_won = function G.Won _ -> true | _ -> false
let no_ask _ = None

(* the least tree size of a derivation of each ground atom of [cs], by
   iterating "one plus the body atoms' sizes, least over the atom's clauses"
   to its fixed point; absent: not derivable *)
let least_sizes cs =
  let sz = Hashtbl.create (module String) in
  let rec fix () =
    let changed = ref false in
    List.iter cs ~f:(fun (c : G.clause) ->
        match c.head with
        | Some h when Formula.is_true (Evaluator.simplify c.constr) -> (
            match
              Option.all
                (List.map c.body ~f:(fun a -> Hashtbl.find sz (akey a)))
            with
            | Some bs ->
                let s = 1 + List.sum (module Int) bs ~f:Fn.id in
                let k = akey h in
                if Option.value_map (Hashtbl.find sz k) ~default:true
                     ~f:(fun old -> s < old)
                then (
                  Hashtbl.set sz ~key:k ~data:s;
                  changed := true)
            | None -> ())
        | _ -> ());
    if !changed then fix ()
  in
  fix ();
  sz

let () =
  let rng = Random.State.make [| 20261017 |] in
  let n_sys = 600 in
  let derived = ref 0
  and dfs_not_least = ref 0
  and distinct_differs = ref 0
  and open_won = ref 0
  and open_not_won = ref 0
  and failed_would_win = ref 0
  and stop_fewer = ref 0
  and stop_larger = ref 0 in
  for k = 1 to n_sys do
    let cs, oracle_cs = random_system rng in
    let has_open = List.length cs <> List.length oracle_cs in
    let expected = derivable oracle_cs in
    let run smallest = G.split ~smallest ~ask:no_ask ~budget:1_000_000 cs in
    let off = run false and on = run true in
    if expected then incr derived;
    (* a derivation is never found where there is none; with no open clause
       (every clause ground, the budget ample) each search finds one where
       there is one, and the smallest one proves the rest underivable *)
    expect
      (sprintf "system %d: depth-first derives only when the oracle does" k)
      ((not (Option.is_some (root_of off))) || expected);
    expect
      (sprintf "system %d: smallest derives only when the oracle does" k)
      ((not (Option.is_some (root_of on))) || expected);
    expect (sprintf "system %d: a win only where the oracle derives nothing" k)
      ((not (is_won on)) || not expected);
    if not has_open then (
      expect
        (sprintf "system %d: depth-first derives iff the oracle" k)
        (Bool.equal expected (Option.is_some (root_of off)));
      expect
        (sprintf "system %d: smallest derives iff the oracle" k)
        (Bool.equal expected (Option.is_some (root_of on)));
      expect
        (sprintf "system %d: smallest proves the underivable query underivable" k)
        (expected || is_won on));
    if has_open && (not expected) && is_won on then incr open_won;
    if has_open && (not expected) && not (is_won on) then incr open_not_won;
    (* an exploration cut by a tiny budget: still no win where the query is
       derivable; where it is derivable and nothing was found, a rule that
       read every failed leaf as underivable would claim a win *)
    let cut = G.split ~smallest:true ~ask:no_ask ~budget:3 cs in
    (* [~stop_at_root]: the same outcome kind as the full exploration, at both
       budgets, never more atoms explored (one leaf per system: the goal's
       [U(0)]), a valid derivation no smaller than the least *)
    let kind = function
      | G.Not_shape -> 0 | G.Undecided _ -> 1 | G.Derived _ -> 2
      | G.Underivable _ -> 3 | G.Won _ -> 4
    in
    List.iter [ 1_000_000; 3 ] ~f:(fun budget ->
        let full = G.split ~smallest:true ~ask:no_ask ~budget cs in
        let full_atoms, _, _ = !G.last_smallest_stats in
        let stop =
          G.split ~smallest:true ~stop_at_root:true ~ask:no_ask ~budget cs
        in
        let stop_atoms, _, _ = !G.last_smallest_stats in
        expect
          (sprintf "system %d budget %d: stop-at-root keeps the outcome kind" k
             budget)
          (kind full = kind stop);
        expect
          (sprintf "system %d budget %d: stop-at-root explores no more" k budget)
          (stop_atoms <= full_atoms);
        if stop_atoms < full_atoms then incr stop_fewer;
        Option.iter (root_of stop) ~f:(fun root ->
            expect (sprintf "system %d budget %d: stop-at-root derivation valid" k budget)
              (valid root);
            match Hashtbl.find (least_sizes oracle_cs) (akey (int_atom "U" 0)) with
            | Some l when not has_open ->
                expect
                  (sprintf "system %d budget %d: stop-at-root tree not below the least" k budget)
                  (tree_size root >= l + 1);
                if tree_size root > l + 1 then incr stop_larger
            | _ -> ()));
    expect (sprintf "system %d: a cut exploration wins only where nothing is derivable" k)
      ((not (is_won cut)) || not expected);
    (match cut with
    | G.Undecided _ when expected -> incr failed_would_win
    | _ -> ());
    List.iter
      [ ("depth-first", root_of off); ("smallest", root_of on) ]
      ~f:(fun (label, r) ->
        Option.iter r ~f:(fun root ->
            expect (sprintf "system %d: %s derivation valid" k label)
              (valid root);
            expect
              (sprintf "system %d: %s size is the tree's" k label)
              (G.size root = tree_size root);
            expect
              (sprintf "system %d: %s distinct size" k label)
              (G.shared_size root = distinct_by_walk root);
            if G.shared_size root <> tree_size root then incr distinct_differs));
    let least = Hashtbl.find (least_sizes oracle_cs) (akey (int_atom "U" 0)) in
    (match root_of on with
    | Some root when not has_open ->
        expect (sprintf "system %d: smallest tree is least" k)
          (Option.equal Int.equal (Some (tree_size root)) (Option.map least ~f:(( + ) 1)));
        expect (sprintf "system %d: settled atoms are leaves" k)
          (leaf_where_settled cs root)
    | _ -> ());
    match root_of off with
    | Some root
      when (not has_open) && not (Option.equal Int.equal (Some (tree_size root)) (Option.map least ~f:(( + ) 1)))
      ->
        incr dfs_not_least
    | _ -> ()
  done;
  expect "both outcomes occur" (!derived > 0 && !derived < n_sys);
  expect "an open clause reached keeps a win from being read on some system"
    (!open_not_won > 0);
  expect
    "mutation: reading every failed leaf as underivable would claim a win on \
     some derivable system"
    (!failed_would_win > 0);
  expect "mutation: the depth-first search misses the least size on some system"
    (!dfs_not_least > 0);
  expect "mutation: counting distinct conclusions differs from the tree on some derivation"
    (!distinct_differs > 0);
  (* the chain: U(i) <= D0(i) /\ D1(i), D0(i) <= U(i+1), D1(i) <= U(i+1)
     listed before the body-free D1(i) <= true, U(d) a fact *)
  let d = 20 in
  let cs =
    List.concat
      (List.init d ~f:(fun i ->
           [
             clause (Some (int_atom "U" i)) [ int_atom "D0" i; int_atom "D1" i ];
             clause (Some (int_atom "D0" i)) [ int_atom "U" (i + 1) ];
             clause (Some (int_atom "D1" i)) [ int_atom "U" (i + 1) ];
             clause (Some (int_atom "D1" i)) [];
           ]))
    @ [ clause (Some (int_atom "U" d)) []; clause None [ int_atom "U" 0 ] ]
  in
  let size_of smallest =
    match root_of (G.split ~smallest ~ask:no_ask ~budget:1_000_000 cs) with
    | Some r -> G.size r
    | None -> -1
  in
  let s_off = size_of false and s_on = size_of true in
  expect (sprintf "chain: %d nodes depth-first, at least 2^%d" s_off d)
    (s_off >= 1 lsl d);
  expect (sprintf "chain: %d nodes smallest, 3d+2" s_on) (s_on = (3 * d) + 2);
  (* a chain U(x) <= U(x + 1) for x >= 0 beside U(0) <= V with V a fact:
     the leaf U(0) is derivable once V is explored, the fourth atom, while
     the breadth-first exploration without the field follows the chain until
     its budget is spent (on these random systems every leaf becomes
     derivable only when its exploration ends, so they cannot show it) *)
  let n = 1_000 in
  let v : G.atom = (Ident.Pvar "V", [ T_int.SInt ], [ T_int.from_int 0 ]) in
  let x = Ident.Tvar "x" in
  let tx = Term.mk_var x T_int.SInt in
  let step : G.clause =
    { G.senv = [ (x, T_int.SInt) ];
      head = Some (Ident.Pvar "U", [ T_int.SInt ], [ tx ]);
      body = [ (Ident.Pvar "U", [ T_int.SInt ], [ T_int.mk_add tx (T_int.from_int 1) ]) ];
      constr = Formula.leq (T_int.from_int 0) tx }
  in
  let chain =
    [ step; clause (Some (int_atom "U" 0)) [ v ]; clause (Some v) [];
        clause None [ int_atom "U" 0 ] ]
  in
  let explored stop_at_root =
    let r = G.split ~smallest:true ~stop_at_root ~ask:no_ask ~budget:200_000 chain in
    let a, _, _ = !G.last_smallest_stats in
    (Option.is_some (root_of r), a)
  in
  let d_full, a_full = explored false and d_stop, a_stop = explored true in
  (* [smallest_cuts] (read by [split_ground_budget_after_cut]) counts exactly
     the explorations whose budget ran out: the full chain's, and not the
     stopped one's nor a complete one's *)
  let cuts_of f =
    let c0 = !G.smallest_cuts in
    f ();
    !G.smallest_cuts - c0
  in
  let run_chain stop_at_root budget () =
    ignore (G.split ~smallest:true ~stop_at_root ~ask:no_ask ~budget chain : G.outcome)
  in
  expect "the cut counter counts the chain's cut exploration"
    (cuts_of (run_chain false 200_000) = 1);
  expect "the cut counter does not count a stopped exploration"
    (cuts_of (run_chain true 200_000) = 0);
  let parent_cuts = G.smallest_cuts_count () in
  let child =
    Domain.spawn (fun () ->
        let before = G.smallest_cuts_count () in
        run_chain false 10 ();
        G.smallest_cuts_count () - before)
  in
  expect "a child domain records its own cut" (Domain.join child = 1);
  expect "a child domain's cut does not change its parent's control count"
    (G.smallest_cuts_count () = parent_cuts);
  let finite =
    [ clause (Some (int_atom "U" 0)) [ int_atom "U" 1 ];
      clause (Some (int_atom "U" 1)) [ int_atom "U" 0 ]; clause None [ int_atom "U" 0 ] ]
  in
  (* [budget_after_cut]: two unbounded chains as the goal's two leaves; once
     the first leaf's exploration is cut at the large budget, the second is
     searched with the small one *)
  let wvar = Ident.Tvar "w" in
  let tw = Term.mk_var wvar T_int.SInt in
  let wstep : G.clause =
    { G.senv = [ (wvar, T_int.SInt) ];
      head = Some (Ident.Pvar "W", [ T_int.SInt ], [ tw ]);
      body = [ (Ident.Pvar "W", [ T_int.SInt ], [ T_int.mk_add tw (T_int.from_int 1) ]) ];
      constr = Formula.leq (T_int.from_int 0) tw }
  in
  let two = [ step; wstep; clause None [ int_atom "U" 0; int_atom "W" 0 ] ] in
  let second_explored budget_after_cut =
    ignore
      (G.split ~smallest:true ~stop_at_root:true ?budget_after_cut ~ask:no_ask
         ~budget:20_000 two
        : G.outcome);
    let a, _, cut = !G.last_smallest_stats in
    (a, cut)
  in
  let a_same, cut_same = second_explored None
  and a_small, cut_small = second_explored (Some 10) in
  expect
    (sprintf "budget after cut: the second leaf explores %d atoms at the small \
              budget against %d without" a_small a_same)
    (cut_same && cut_small && a_small <= 11 && a_same > 1_000);
  expect "the cut counter does not count a complete exploration"
    (cuts_of (fun () ->
         ignore (G.split ~smallest:true ~ask:no_ask ~budget:200_000 finite : G.outcome))
    = 0);
  expect (sprintf "long chain: derived both ways (%b, %b)" d_full d_stop) (d_full && d_stop);
  expect (sprintf "long chain: %d atoms explored with stop-at-root" a_stop) (a_stop <= 4);
  expect (sprintf "long chain: %d atoms explored without" a_full) (a_full >= n);
  printf "ground_goals_smallest: stop-at-root explored fewer atoms on %d system-budgets, returned a larger-than-least tree on %d; long chain %d atoms against %d\n" !stop_fewer !stop_larger a_stop a_full;
  printf
    "ground_goals_smallest: %d systems, %d derivable, the depth-first mutant \
     not least on %d, the distinct-count mutant on %d, the failed-as-proved \
     mutant wrong on %d; with an open clause and nothing derivable, won %d, \
     not won %d; chain of %d: %d nodes depth-first against %d smallest\n"
    n_sys !derived !dfs_not_least !distinct_differs !failed_would_win !open_won
    !open_not_won d s_off s_on;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
