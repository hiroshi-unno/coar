(* Does the clause graph built with the unscanned edge insertion equal the one built with the
 * library's checked insertion?
 *
 * [ClauseGraph.add_ex_from] inserts the edges into an example that is not yet a vertex with
 * [G.add_new_edge_e], which skips ocamlgraph's membership scan of the source's successor set;
 * [ClauseGraph.add_ex_from_reference] inserts every edge with the checked [G.add_edge_e].  The
 * contract is the same graph: the same vertices (the same stored spellings, compared
 * structurally), the same successor and predecessor lists in the same order, the same hidden
 * vertices and the same example sets.  A second part checks that [ClauseGraph.G], rebuilt from
 * ocamlgraph's blocks, behaves as [Graph.Imperative.Digraph.ConcreteBidirectionalLabeled] on
 * random operation sequences.
 *
 * Inputs: random sequences of example insertions over P(int) and Q(int) (unit positive, unit
 * negative and two- or three-literal examples), each with a random set of sources flagged to
 * hide a non-unit source or not, the same source twice with both flags, the inserted example
 * among its own sources, sources that are not yet vertices, and sources given in a spelling that
 * equals a stored example by [ExClause.equal] but not structurally (so a key the library would
 * not replace is visible); interleaved with re-insertions of hidden examples, removals of
 * everything derived from a vertex (which, given such a spelling, can leave the library's
 * graph inconsistent or make it raise: it must do so alike on both), and hiding; with and
 * without [dedup_normalized].  Last, a chain in which the k-th example cites all earlier ones,
 * timed for both.  COAR_TEST_SEED and COAR_TEST_INSTANCES override the seed and the number of
 * insertion sequences.
 *
 * Build and run with
 *   dune build test/clause_graph_new_edges.exe && ./_build/default/test/clause_graph_new_edges.exe *)

open Core
open Ast
open Ast.LogicOld
module CG = ClauseGraph

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let same a b = Stdlib.compare a b = 0
let int n = T_int.mk_int (Z.of_int n)
let papp name i = ExAtom.mk_papp (Ident.Pvar name) [ T_int.SInt ] [ int i ]
let atoms = List.concat_map [ "P"; "Q" ] ~f:(fun p -> List.init 4 ~f:(papp p))

let clause pos neg =
  ExClause.canon
    {
      ExClause.positive = Set.Poly.of_list pos;
      negative = Set.Poly.of_list neg;
    }

(* the same example as a value of another shape: each literal set rebuilt by
   inserting its elements in descending order into a union of singletons *)
let respell (ex : ExClause.t) : ExClause.t =
  let re s =
    Set.fold_right s ~init:Set.Poly.empty ~f:(fun a acc ->
        Set.union acc (Set.Poly.singleton a))
  in
  { ExClause.positive = re ex.positive; negative = re ex.negative }

let random_example st =
  let pick () = List.nth_exn atoms (Random.State.int st (List.length atoms)) in
  match Random.State.int st 4 with
  | 0 -> clause [ pick () ] []
  | 1 -> clause [] [ pick () ]
  | _ ->
      let n = 2 + Random.State.int st 2 in
      let lits = List.init n ~f:(fun _ -> (Random.State.bool st, pick ())) in
      let pos = List.filter_map lits ~f:(fun (b, a) -> Option.some_if b a) in
      let neg =
        List.filter_map lits ~f:(fun (b, a) -> Option.some_if (not b) a)
      in
      clause pos neg

let respelt = ref 0

let random_srcs st pool ex =
  let srcs =
    List.filter_map pool ~f:(fun e ->
        if Random.State.int st 3 = 0 then
          let e' =
            if Random.State.int st 3 = 0 then (
              let r = respell e in
              if not (same r e) then incr respelt;
              r)
            else e
          in
          Some (CG.Example e', Random.State.int st 4 > 0)
        else None)
  in
  let extra =
    (if Random.State.int st 6 = 0 then [ (CG.Example ex, true) ] else [])
    @ (if Random.State.int st 8 = 0 then [ (CG.Dummy, false) ] else [])
    @
    match srcs with
    | (v, b) :: _ when Random.State.int st 3 = 0 -> [ (v, not b) ]
    | _ -> []
  in
  Set.Poly.of_list (srcs @ extra)

let snapshot (t : CG.t) =
  let g = t.CG.graph in
  let vs = CG.G.fold_vertex (fun v acc -> v :: acc) g [] in
  let vs = List.sort vs ~compare:Stdlib.compare in
  ( List.map vs ~f:(fun v -> (v, CG.G.succ_e g v, CG.G.pred_e g v)),
    List.sort ~compare:Stdlib.compare (Hash_set.to_list t.CG.hide_vertexs),
    Set.to_list t.CG.pos,
    Set.to_list t.CG.neg,
    Set.to_list t.CG.und )

(* the exception an operation raised, if any: the library's own removal can
   raise on a graph whose sources came in two spellings, and it must do so on
   both graphs alike *)
let raised = ref 0

let outcome f =
  match f () with () -> None | exception Invalid_argument m -> Some m

let fresh_inserts = ref 0
let scanned_inserts = ref 0

let run_instance i st =
  let t_new = CG.create () and t_ref = CG.create () in
  if Random.State.bool st then (
    CG.set_dedup_normalized t_new true;
    CG.set_dedup_normalized t_ref true);
  let pool = ref [] in
  let steps = 5 + Random.State.int st 25 in
  for s = 1 to steps do
    (match Random.State.int st 10 with
    | 0 when not (List.is_empty !pool) ->
        (* everything derived from a vertex goes *)
        let v = CG.Example (List.random_element_exn ~random_state:st !pool) in
        let r_new = outcome (fun () -> CG.remove_succ Map.Poly.empty t_new v) in
        let r_ref = outcome (fun () -> CG.remove_succ Map.Poly.empty t_ref v) in
        if Option.is_some r_ref then incr raised;
        check
          (sprintf "instance %d step %d: the removal's outcome" i s)
          (Stdlib.( = ) r_new r_ref)
    | 1 when not (List.is_empty !pool) ->
        let v = CG.Example (List.random_element_exn ~random_state:st !pool) in
        CG.hide_und_example t_new v;
        CG.hide_und_example t_ref v
    | k ->
        (* a hidden example again now and then, else a new one *)
        let hidden =
          List.filter_map
            (List.sort ~compare:Stdlib.compare
               (Hash_set.to_list t_ref.CG.hide_vertexs))
            ~f:(function CG.Example e -> Some e | _ -> None)
        in
        let ex =
          if k = 2 && not (List.is_empty hidden) then
            List.random_element_exn ~random_state:st hidden
          else random_example st
        in
        let srcs = random_srcs st !pool ex in
        if CG.G.mem_vertex t_ref.CG.graph (CG.Example ex) then
          incr scanned_inserts
        else incr fresh_inserts;
        CG.add_ex_from t_new ex srcs;
        CG.add_ex_from_reference t_ref ex srcs;
        pool := ex :: !pool);
    check
      (sprintf "instance %d step %d" i s)
      (same (snapshot t_new) (snapshot t_ref))
  done

(* random operations on [ClauseGraph.G] and on the library's graph *)
module IG = Graph.Imperative.Digraph.ConcreteBidirectionalLabeled (CG.V) (CG.E)

let compare_graphs name (g : CG.G.t) (ig : IG.t) =
  let vs =
    List.sort ~compare:Stdlib.compare (CG.G.fold_vertex List.cons g [])
  in
  let ivs =
    List.sort ~compare:Stdlib.compare (IG.fold_vertex List.cons ig [])
  in
  check (name ^ " vertices") (same vs ivs);
  check (name ^ " edge count") (CG.G.nb_edges g = IG.nb_edges ig);
  List.iter vs ~f:(fun v ->
      if IG.mem_vertex ig v then
        check (name ^ " adjacency")
          (same (CG.G.succ_e g v) (IG.succ_e ig v)
          && same (CG.G.pred_e g v) (IG.pred_e ig v)))

let run_graph_ops i st =
  let g = CG.G.create () and ig = IG.create () in
  let vs =
    Array.of_list (List.init 8 ~f:(fun _ -> CG.Example (random_example st)))
  in
  let v () = vs.(Random.State.int st (Array.length vs)) in
  let lab () = if Random.State.bool st then CG.E.Hide else CG.E.Normal in
  for s = 1 to 40 do
    (match Random.State.int st 6 with
    | 0 ->
        let x = v () in
        CG.G.add_vertex g x;
        IG.add_vertex ig x
    | 1 ->
        let e = (v (), lab (), v ()) in
        CG.G.add_edge_e g e;
        IG.add_edge_e ig e
    | 2 ->
        (* the unscanned insertion, only where its precondition holds *)
        let e = (v (), lab (), v ()) in
        if not (IG.mem_edge_e ig e) then (
          CG.G.add_new_edge_e g e;
          IG.add_edge_e ig e)
    | 3 ->
        let e = (v (), lab (), v ()) in
        let r = outcome (fun () -> CG.G.remove_edge_e g e) in
        let r' = outcome (fun () -> IG.remove_edge_e ig e) in
        check
          (sprintf "graph ops %d step %d: the removal's outcome" i s)
          (Stdlib.( = ) r r')
    | 4 ->
        let x = v () in
        CG.G.remove_vertex g x;
        IG.remove_vertex ig x
    | _ ->
        let a = v () and b = v () in
        CG.G.add_edge g a b;
        IG.add_edge ig a b);
    compare_graphs (sprintf "graph ops %d step %d" i s) g ig
  done

let time f =
  let t0 = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))

let () =
  let seed =
    Option.value_map
      (Sys.getenv "COAR_TEST_SEED")
      ~default:20261104 ~f:Int.of_string
  in
  let st = Random.State.make [| seed |] in
  let n =
    Option.value_map
      (Sys.getenv "COAR_TEST_INSTANCES")
      ~default:3000 ~f:Int.of_string
  in
  for i = 1 to n do
    run_instance i st
  done;
  printf
    "=== %d random insertion sequences: %d insertions into a new vertex, %d \
     into an existing one, %d sources respelt, %d removals raising on both\n"
    n !fresh_inserts !scanned_inserts !respelt !raised;
  let m = 1000 in
  for i = 1 to m do
    run_graph_ops i st
  done;
  printf
    "=== %d random operation sequences on ClauseGraph.G and the library's graph\n"
    m;
  (* a chain: the k-th example cites every earlier one, as a seeded
     propagation's derived examples cite their transitive sources *)
  let length = 400 in
  let chain = List.init length ~f:(fun k -> clause [ papp "C" k ] []) in
  let build add =
    let t = CG.create () in
    List.iteri chain ~f:(fun k ex ->
        let srcs =
          Set.Poly.of_list
            (List.map (List.take chain k) ~f:(fun e -> (CG.Example e, true)))
        in
        add t ex srcs);
    t
  in
  let r, t_ref = time (fun () -> build CG.add_ex_from_reference) in
  let w, t_new = time (fun () -> build CG.add_ex_from) in
  check "the chain" (same (snapshot r) (snapshot w));
  check "the chain's edges"
    (CG.G.nb_edges w.CG.graph = length * (length - 1) / 2);
  printf "=== a chain of %d (%d edges): reference %.2f s, unscanned %.2f s\n"
    length (CG.G.nb_edges w.CG.graph) t_ref t_new;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
