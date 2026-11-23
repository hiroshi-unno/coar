(* Do MuStrat's chain-pair readers give, on a play that shares nodes, what
   reading the play path by path gives?

   [ChainPairs.pairs] and [ChainPairs.pair_segments] visit an occurrence of a
   node only once per list of ancestor states.  Their references here are the
   path-by-path readers they replaced, copied from the refinement (each node
   additionally carrying its index among its parent's children, which is what
   the old reader's physical comparison of a child with the next node of the
   path meant on an unshared play).  Checked on random layered plays whose
   nodes are used by several parents (a node may be used twice by one
   parent), with states from a small set (so revisits and repeated pairs are
   common) and random resets:
   - [pairs] equals the reference's pair list;
   - [pair_segments], at windows 0, 1 and 2, returns the reference's pairs
     with, for each, the same segment (the same nodes, physically, and the
     same child indices) -- the one of the last occurrence in the tree order,
     as the reference's stable sort followed by keeping the last of each run
     chose;
   - [pairs ~nearest_only:true] is a subset of the full pairs with the same
     transitive closure, the same cyclicity, and, joined to a random stored
     set, the same transitive reduction when acyclic; a mutant pairing with
     the farthest visit instead is caught;
   - a deep diamond play (2^40 paths) is read at once, and a 5,000-visit
     chain is read at once with [~nearest_only:true];
   - mutation: keeping the first occurrence instead of the last, and pruning
     on the node alone (not the ancestor states), each disagree with the
     reference on some plays, so the comparison can fail.

   Build and run from the repository root with
     dune build test/chain_pairs_shared.exe && ./_build/default/test/chain_pairs_shared.exe *)

open Core
module C = MuStrat.ChainPairs

type node = { id : int; state : int option; reset : bool; kids : node list }

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" label)

let children n = n.kids
let hash n = n.id
let state_of n = n.state
let resets n = n.reset

(* the references: the readers as they were, path by path *)
let ref_pairs root =
  let rec go ancestors node =
    let here, ancestors' =
      match state_of node with
      | Some st -> (List.map ancestors ~f:(fun a -> (a, st)), st :: ancestors)
      | None -> ([], if resets node then [] else ancestors)
    in
    here @ List.concat_map node.kids ~f:(go ancestors')
  in
  go [] root
  |> List.dedup_and_sort ~compare:Stdlib.compare
  |> List.filter ~f:(fun (a, b) -> not (Stdlib.( = ) a b))

let ref_segments ?(which = `Last) ~window root =
  let equal (a, _) st = Stdlib.( = ) a st in
  let rec go path_rev ancestors (node, idx) =
    let path_rev' = (node, idx) :: path_rev in
    let here, ancestors' =
      match state_of node with
      | Some st ->
          let paired = C.window_ancestors ~window ~equal st ancestors in
          ( List.map paired ~f:(fun (a, depth) ->
                ( (a, st),
                  List.rev (List.take path_rev' (List.length path_rev' - depth)) )),
            (st, List.length path_rev) :: ancestors )
      | None -> ([], if resets node then [] else ancestors)
    in
    here
    @ List.concat
        (List.mapi node.kids ~f:(fun i c -> go path_rev' ancestors' (c, i)))
  in
  go [] [] (root, -1)
  |> List.filter ~f:(fun ((a, b), _) -> not (Stdlib.( = ) a b))
  |> List.stable_sort ~compare:(fun (p1, _) (p2, _) -> Stdlib.compare p1 p2)
  |> List.remove_consecutive_duplicates ~which_to_keep:which
       ~equal:(fun (p1, _) (p2, _) -> Stdlib.( = ) p1 p2)

(* a mutant: pruning on the node alone *)
let node_only_pairs root =
  let seen = Hash_set.create (module Int) in
  let acc = ref [] in
  let rec go ancestors node =
    if not (Hash_set.mem seen node.id) then (
      Hash_set.add seen node.id;
      let ancestors' =
        match state_of node with
        | Some st ->
            List.iter ancestors ~f:(fun a -> acc := (a, st) :: !acc);
            st :: ancestors
        | None -> if resets node then [] else ancestors
      in
      List.iter node.kids ~f:(go ancestors'))
  in
  go [] root;
  !acc
  |> List.dedup_and_sort ~compare:Stdlib.compare
  |> List.filter ~f:(fun (a, b) -> not (Stdlib.( = ) a b))

(* the transitive closure of a pair list over its states, as a sorted list *)
let closure pairs =
  let states =
    List.concat_map pairs ~f:(fun (a, b) -> [ a; b ])
    |> List.dedup_and_sort ~compare:Stdlib.compare
  in
  let succ a = List.filter_map pairs ~f:(fun (x, y) -> if Stdlib.( = ) x a then Some y else None) in
  List.concat_map states ~f:(fun a ->
      let seen = Hash_set.Poly.create () in
      let rec go s =
        List.iter (succ s) ~f:(fun t ->
            if not (Hash_set.mem seen t) then (
              Hash_set.add seen t;
              go t))
      in
      go a;
      Hash_set.to_list seen |> List.map ~f:(fun b -> (a, b)))
  |> List.dedup_and_sort ~compare:Stdlib.compare

let cyclic pairs = List.exists (closure pairs) ~f:(fun (a, b) -> Stdlib.( = ) a b)

(* a mutant of the nearest reading: each visit paired with the FARTHEST
   earlier visit of its segment *)
let farthest_pairs root =
  let rec go ancestors node =
    let here, ancestors' =
      match state_of node with
      | Some st ->
          ( (match List.last ancestors with Some a -> [ (a, st) ] | None -> []),
            st :: ancestors )
      | None -> ([], if resets node then [] else ancestors)
    in
    here @ List.concat_map node.kids ~f:(go ancestors')
  in
  go [] root
  |> List.dedup_and_sort ~compare:Stdlib.compare
  |> List.filter ~f:(fun (a, b) -> not (Stdlib.( = ) a b))

let same_segments s1 s2 =
  List.equal
    (fun (p1, path1) (p2, path2) ->
      Stdlib.( = ) p1 p2
      && List.equal
           (fun (n1, i1) (n2, i2) -> phys_equal n1 n2 && i1 = i2)
           path1 path2)
    s1 s2

let next_id = ref 0

let mk ?state ?(reset = false) kids =
  incr next_id;
  { id = !next_id; state; reset; kids }

let random_play rng =
  let depth = 2 + Random.State.int rng 7 in
  let width = 1 + Random.State.int rng 4 in
  let states = 1 + Random.State.int rng 4 in
  let rand_node kids =
    let state =
      if Random.State.int rng 3 = 0 then None
      else Some (Random.State.int rng states)
    in
    let reset = Option.is_none state && Random.State.int rng 4 = 0 in
    mk ?state ~reset kids
  in
  let layer0 = List.init width ~f:(fun _ -> rand_node []) in
  let top =
    List.fold (List.range 0 depth) ~init:layer0 ~f:(fun below _ ->
        List.init width ~f:(fun _ ->
            let k = Random.State.int rng 4 in
            rand_node
              (List.init k ~f:(fun _ ->
                   List.random_element_exn ~random_state:rng below))))
  in
  mk top

let () =
  let rng = Random.State.make [| 1029 |] in
  let first_differs = ref 0 and node_only_differs = ref 0 in
  let shared = ref 0 in
  let acyclic_compared = ref 0 and farthest_differs = ref 0 in
  for i = 1 to 2000 do
    let root = random_play rng in
    let p = C.pairs ~children ~hash ~state_of ~resets root in
    let rp = ref_pairs root in
    expect (sprintf "play %d: pairs" i) (Stdlib.( = ) p rp);
    if not (Stdlib.( = ) (node_only_pairs root) rp) then incr node_only_differs;
    let np = C.pairs ~nearest_only:true ~children ~hash ~state_of ~resets root in
    expect (sprintf "play %d: nearest pairs a subset" i)
      (List.for_all np ~f:(List.mem rp ~equal:Stdlib.( = )));
    expect (sprintf "play %d: nearest pairs, same closure" i)
      (Stdlib.( = ) (closure np) (closure rp));
    expect (sprintf "play %d: nearest pairs, same cyclicity" i)
      (Bool.equal (cyclic np) (cyclic rp));
    let stored =
      List.init (Random.State.int rng 3) ~f:(fun _ ->
          (Random.State.int rng 4, Random.State.int rng 4))
      |> List.filter ~f:(fun (a, b) -> a > b)
    in
    if not (cyclic (stored @ rp)) then (
      incr acyclic_compared;
      expect (sprintf "play %d: nearest pairs, same reduction" i)
        (Stdlib.( = )
           (C.transitive_reduction (stored @ np))
           (C.transitive_reduction (stored @ rp))));
    if not (Stdlib.( = ) (closure (farthest_pairs root)) (closure rp)) then
      incr farthest_differs;
    List.iter [ 0; 1; 2 ] ~f:(fun window ->
        let s, _ =
          C.pair_segments ~window ~children ~hash ~state_of ~resets root
        in
        let rs = ref_segments ~window root in
        expect
          (sprintf "play %d window %d: segments" i window)
          (same_segments s rs);
        let sk, _ =
          C.pair_segments ~window_key:true ~window ~children ~hash ~state_of
            ~resets root
        in
        expect
          (sprintf "play %d window %d: segments, pruned on the window prefix"
             i window)
          (same_segments sk rs);
        if not (same_segments s (ref_segments ~which:`First ~window root)) then
          incr first_differs);
    if List.length (ref_segments ~window:0 root) > 0 then incr shared
  done;
  expect
    (sprintf "mutation: keeping the first segment differs on %d plays"
       !first_differs)
    (!first_differs > 0);
  expect
    (sprintf "mutation: pruning on the node alone differs on %d plays"
       !node_only_differs)
    (!node_only_differs > 0);
  expect (sprintf "%d plays ask some pair" !shared) (!shared > 500);
  expect
    (sprintf "%d acyclic plays had their reductions compared" !acyclic_compared)
    (!acyclic_compared > 500);
  expect
    (sprintf "mutation: the farthest visit changes the closure on %d plays"
       !farthest_differs)
    (!farthest_differs > 0);
  (* a chain of 5,000 visits of distinct states, as a loop run 5,000 times *)
  let chain =
    List.fold (List.range 0 5000) ~init:(mk ~state:5000 []) ~f:(fun below l ->
        mk ~state:(4999 - l) [ below ])
  in
  let t0 = Time_float.now () in
  let np = C.pairs ~nearest_only:true ~children ~hash ~state_of ~resets chain in
  let red = C.transitive_reduction np in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  expect "chain 5000: one nearest pair per step" (List.length np = 5000);
  expect "chain 5000: the nearest pairs are their own reduction"
    (List.length red = 5000);
  expect (sprintf "chain 5000: read in %.3f s" secs) Float.(secs < 5.0);
  (* the same length with stutters (each state twice in a row): the window's
     segments are read at once, and the census count of the pairs it drops
     is the path-by-path one, the play being a tree *)
  let stutter =
    List.fold (List.range 0 5000) ~init:(mk ~state:2500 []) ~f:(fun below l ->
        mk ~state:((4999 - l) / 2) [ below ])
  in
  let t0 = Time_float.now () in
  let s, skipped =
    C.pair_segments ~window:1 ~children ~hash ~state_of ~resets stutter
  in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  let states = List.init 5001 ~f:(fun i -> if i = 5000 then 2500 else i / 2) in
  let expected_skipped =
    List.foldi states ~init:0 ~f:(fun i n st ->
        let distinct =
          List.count (List.take states i) ~f:(fun a -> a <> st)
        in
        n + distinct - Int.min 1 distinct)
  in
  expect
    (sprintf "stutter 5000: %d segments" (List.length s))
    (List.length s = 2500);
  expect
    (sprintf "stutter 5000: skipped %d, expected %d" skipped expected_skipped)
    (skipped = expected_skipped);
  expect (sprintf "stutter 5000: read in %.3f s" secs) Float.(secs < 5.0);
  (* a diamond play: each level uses the level below twice; states alternate *)
  let base = mk ~state:0 [] in
  let top =
    List.fold (List.range 1 41) ~init:base ~f:(fun below l ->
        mk ~state:(l % 3) [ below; below ])
  in
  let t0 = Time_float.now () in
  let p = C.pairs ~children ~hash ~state_of ~resets top in
  let s, _ = C.pair_segments ~window:1 ~children ~hash ~state_of ~resets top in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  expect "diamond 40: the pairs among three states" (List.length p = 6);
  expect "diamond 40: one segment per pair" (List.length s <= 6);
  expect (sprintf "diamond 40: read in %.3f s" secs) Float.(secs < 2.0);
  (* a ladder: each level has two nodes of states of their own, each using
     both nodes of the level below, so every path carries a different list of
     ancestor states; pruned on the window prefix the walk visits each node
     about twice per window, on the whole list once per path *)
  let ladder levels =
    List.fold (List.range 0 levels)
      ~init:[ mk ~state:(-1) []; mk ~state:(-2) [] ]
      ~f:(fun below l -> [ mk ~state:(2 * l) below; mk ~state:((2 * l) + 1) below ])
    |> fun top -> mk top
  in
  let small = ladder 10 in
  List.iter [ 1; 2 ] ~f:(fun window ->
      let s, _ =
        C.pair_segments ~window ~children ~hash ~state_of ~resets small
      in
      let sk, _ =
        C.pair_segments ~window_key:true ~window ~children ~hash ~state_of
          ~resets small
      in
      expect
        (sprintf "ladder 10 window %d: the same segments either way (%d)"
           window (List.length s))
        (same_segments s sk && same_segments s (ref_segments ~window small)));
  let big = ladder 40 in
  let t0 = Time_float.now () in
  let sk, _ =
    C.pair_segments ~window_key:true ~window:1 ~children ~hash ~state_of
      ~resets big
  in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  expect
    (sprintf "ladder 40 (2^40 paths) window 1, window prefix: %d segments"
       (List.length sk))
    (List.length sk = 4 * 40);
  expect (sprintf "ladder 40: read in %.3f s" secs) Float.(secs < 2.0);
  printf "chain_pairs_shared: %d passed, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
