(* Does MuStrat's ground split write a counter-play that shares what the
   derivation shares, and is it still the same term?

   The ground split returns a derivation graph with one node per ground atom,
   a node used by several parents being one node.  [G.to_cex] writes it in
   Spacer's form.  Written path by path, a derivation with a few hundred
   distinct nodes became a term with millions of nodes; it is now written once
   per node.  Checked here, on random derivation graphs (a chain of layers,
   each node using one to three nodes of the layer below, so the number of
   paths grows geometrically with the depth) and on a diamond chain:
   - crosscheck: the term [G.to_cex] returns is structurally equal to the
     term written path by path by a reference copy of the old writer, with
     and without [own_heads];
   - sharing: the number of physically distinct [hyper-res] subterms equals
     the number of distinct nodes of the graph ([G.shared_size]), while the
     tree size ([G.size]) is far larger;
   - scale: a diamond chain of depth 70 (2^70 paths) is written at once;
   - mutation: the reference with one argument changed at one node is not
     equal, so the crosscheck can fail;
   - height: [G.height] equals the longest root-to-leaf path counted path by
     path on every random graph, is 71 on the diamond chain (2^70 paths)
     and 10,000 on a chain of 10,000 nodes.

   Build and run from the repository root with
     dune build test/ground_cex_sharing.exe && ./_build/default/test/ground_cex_sharing.exe *)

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

let int_atom name i : G.atom =
  (Ident.Pvar name, [ T_int.SInt ], [ T_int.from_int i ])

(* the writer as it was, one term per path; [bump] changes the argument of
   the node it answers [true] for *)
let rec reference ?(bump = fun _ -> false) ~own_heads (n : G.node) =
  let args =
    if bump n then List.map n.args ~f:(fun _ -> T_int.from_int 9999) else n.args
  in
  let conc = G.atom_formula (n.pvar, n.sorts, args) in
  G.fvar "hyper-res"
    (G.asserted (G.stated_clause ~own_heads n)
     :: List.map n.children ~f:(reference ~bump ~own_heads)
    @ [ T_bool.of_formula conc ])

let reference_cex ?bump ~own_heads root =
  let q = G.atom_formula (G.query_pvar, [], []) in
  Formula.eq
    (G.fvar "mp"
       [
         reference ?bump ~own_heads root;
         G.asserted (Formula.mk_imply q (Formula.mk_false ()));
         T_bool.of_formula (Formula.mk_false ());
       ])
    (T_bool.mk_true ())

(* the longest root-to-leaf path in nodes, path by path (exponential on a
   shared graph, so only for the small random ones) *)
let rec reference_height (n : G.node) =
  1 + List.fold n.children ~init:0 ~f:(fun acc c -> Int.max acc (reference_height c))

(* the physically distinct [hyper-res] subterms of a written counter-play *)
let distinct_steps cex =
  let seen = ref [] in
  let rec go t =
    if not (List.mem !seen t ~equal:phys_equal) then (
      seen := t :: !seen;
      let _, _, _, ts, _ = Term.let_fvar_app t in
      (* the children are the arguments between the asserted clause and the
         conclusion *)
      match ts with
      | _ :: rest -> List.iter (List.drop_last_exn rest) ~f:go
      | [] -> ())
  in
  let t, _, _ = Formula.let_eq cex in
  let _, _, _, ts, _ = Term.let_fvar_app t in
  go (List.hd_exn ts);
  List.length !seen

let node pvar i children =
  let head = int_atom pvar i in
  let body =
    List.map children ~f:(fun (c : G.node) -> (c.pvar, c.sorts, c.args))
  in
  let p, sorts, args = head in
  {
    G.pvar = p;
    sorts;
    args;
    clause = { G.senv = []; head = Some head; body; constr = Formula.mk_true () };
    children;
  }

(* a random layered graph: layer 0 are facts, each node of layer [l] uses one
   to three nodes of layer [l - 1]; the root is a goal over the top layer *)
let random_graph rng =
  let depth = 2 + Random.State.int rng 8 in
  let width = 1 + Random.State.int rng 4 in
  let layer0 = List.init width ~f:(fun i -> node "P0" i []) in
  let top =
    List.fold (List.range 1 (depth + 1)) ~init:layer0 ~f:(fun below l ->
        List.init width ~f:(fun i ->
            let k = 1 + Random.State.int rng 3 in
            node (sprintf "P%d" l) i
              (List.init k ~f:(fun _ -> List.random_element_exn ~random_state:rng below))))
  in
  let used = List.take top (1 + Random.State.int rng width) in
  {
    G.pvar = G.query_pvar;
    sorts = [];
    args = [];
    clause =
      {
        G.senv = [];
        head = None;
        body = List.map used ~f:(fun (c : G.node) -> (c.pvar, c.sorts, c.args));
        constr = Formula.mk_true ();
      };
    children = used;
  }

let () =
  let rng = Random.State.make [| 20261029 |] in
  let trees = ref 0 and larger = ref 0 in
  for i = 1 to 300 do
    let root = random_graph rng in
    List.iter [ false; true ] ~f:(fun own_heads ->
        let cex = G.to_cex ~own_heads root in
        expect
          (sprintf "graph %d own_heads=%b: equal to the per-path term" i own_heads)
          (Stdlib.( = ) cex (reference_cex ~own_heads root));
        expect
          (sprintf "graph %d own_heads=%b: one step per distinct node" i own_heads)
          (distinct_steps cex = G.shared_size root));
    expect
      (sprintf "graph %d: height is the longest path" i)
      (G.height root = reference_height root);
    incr trees;
    if G.size root > 2 * G.shared_size root then incr larger;
    (* mutation: one argument changed at the root's first child *)
    match root.children with
    | first :: _ ->
        expect
          (sprintf "graph %d: a mutated reference differs" i)
          (not
             (Stdlib.( = ) (G.to_cex root)
                (reference_cex ~bump:(fun n -> phys_equal n first) ~own_heads:false
                   root)))
    | [] -> ()
  done;
  (* the sample is meaningful only if sharing is common in it *)
  expect
    (sprintf "sharing: %d of %d graphs have twice as many paths as nodes" !larger
       !trees)
    (!larger * 2 > !trees);
  (* a diamond chain: each level uses the level below twice *)
  let base = node "D" 0 [] in
  let top =
    List.fold (List.range 1 71) ~init:base ~f:(fun below l ->
        node "D" l [ below; below ])
  in
  let t0 = Time_float.now () in
  let cex = G.to_cex top in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  expect "diamond 70: one step per node" (distinct_steps cex = 71);
  expect "diamond 70: tree size saturates" (G.size top = Int.max_value);
  expect (sprintf "diamond 70: written in %.3f s" secs) Float.(secs < 1.0);
  expect "diamond 70: height 71" (G.height top = 71);
  (* a chain as long as a loop run thousands of times *)
  let chain =
    List.fold (List.range 1 10_000) ~init:(node "C" 0 []) ~f:(fun below l ->
        node "C" l [ below ])
  in
  expect "chain 10,000: height 10,000" (G.height chain = 10_000);
  printf "ground_cex_sharing: %d passed, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
