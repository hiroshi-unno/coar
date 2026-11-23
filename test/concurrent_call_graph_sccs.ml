(* Do the strongly connected components of a fixpoint problem's call graph
   stay a partition of its predicates when several domains compute them at
   once?  The parallel fixpoint solver reduces its primal and its dual
   problem in two domains simultaneously, and each reduction (the parity
   progress measure) splits the predicates by these components; a predicate
   that falls out of every component loses its definition, and the constraint
   problem built from the rest then applies it without declaring it, which
   ended a run with "[to_old_atom] X0 is not bound".  The same graphs back the
   labeling phase's search for a non-well-founded cycle among examples, which
   every solver domain runs.

   The cause was ocamlgraph's abstract vertices ([Pack.Digraph]): each
   [V.create] numbers its vertex from one process-global counter, incremented
   and read back without synchronisation, and two vertices of one graph with
   the same number are one vertex.  The graphs now use the caller's integers
   as vertices ([Ast.IntDigraph]), with no shared state.

   Part 1 (the falsifier, printed, never asserted, since a race need not
   fire): the old construction, [Pack.Digraph] with one [V.create] per
   predicate, in [domains] domains at once; it counts the graphs that came
   out with fewer vertices than were created.  Part 2 (asserted): every
   domain computes [MuCLP.Reducer.call_graph_sccs] on the predicates of
   [benchmarks/muCLP/popl2023mod/sas2019_ex5.hes] [rounds] times and each
   result must equal the single-domain one, and be a partition of the
   predicates that call or are called by another.  Exit status 0 when part 2
   holds.  Run from the repository root. *)
open Core
open Ast

let domains = 4
let rounds = 20_000
let input = "benchmarks/muCLP/popl2023mod/sas2019_ex5.hes"

(* the call-graph edges of [preds], by index *)
let edges_of (preds : MuCLP.Pred.t list) =
  List.concat_mapi preds ~f:(fun i predi ->
      let pvs = LogicOld.Formula.pvs_of predi.MuCLP.Pred.body in
      List.filter_mapi preds ~f:(fun j predj ->
          if Set.mem pvs predj.MuCLP.Pred.name then Some (i, j) else None))

(* the old construction: one abstract vertex per predicate, the graph built
   from the edges; [true] when two of the created vertices were merged *)
let old_graph_merged n edges =
  let open Graph.Pack.Digraph in
  let g = create ~size:n () in
  let vs = Array.init n ~f:V.create in
  List.iter edges ~f:(fun (i, j) -> add_edge g vs.(i) vs.(j));
  Array.iter vs ~f:(add_vertex g);
  nb_vertex g < n

let canon (sccs : int list list) =
  List.sort ~compare:(List.compare Int.compare)
  @@ List.map sccs ~f:(List.sort ~compare:Int.compare)

let () =
  let preds =
    match MuCLP.Util.from_file ~print:(fun _ -> ()) input with
    | Ok muclp -> muclp.MuCLP.Problem.preds
    | Error e -> failwith (Error.to_string_hum e)
  in
  let n = List.length preds in
  let edges = edges_of preds in
  let on_edge =
    Set.Poly.of_list (List.concat_map edges ~f:(fun (i, j) -> [ i; j ]))
  in
  (* part 1 *)
  let merged =
    List.init domains ~f:(fun _ ->
        Stdlib.Domain.spawn (fun () ->
            let c = ref 0 in
            for _ = 1 to rounds do
              if old_graph_merged n edges then incr c
            done;
            !c))
    |> List.sum (module Int) ~f:Stdlib.Domain.join
  in
  printf "old abstract-vertex graphs with merged vertices: %d of %d\n" merged
    (domains * rounds);
  (* part 2 *)
  let expected = canon (MuCLP.Reducer.call_graph_sccs preds) in
  let partition_ok =
    let all = List.concat expected in
    List.length all = Set.length on_edge
    && Set.equal (Set.Poly.of_list all) on_edge
  in
  let bad =
    List.init domains ~f:(fun _ ->
        Stdlib.Domain.spawn (fun () ->
            let c = ref 0 in
            for _ = 1 to rounds do
              let got = canon (MuCLP.Reducer.call_graph_sccs preds) in
              if not (List.equal (List.equal Int.equal) got expected) then
                incr c
            done;
            !c))
    |> List.sum (module Int) ~f:Stdlib.Domain.join
  in
  printf
    "single-domain components a partition of the %d called or calling \
     predicates (of %d): %b\n"
    (Set.length on_edge) n partition_ok;
  printf "concurrent results differing from it: %d of %d\n" bad
    (domains * rounds);
  if bad > 0 || not partition_ok then exit 1
