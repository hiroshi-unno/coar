(* Do the cut points of a transition system meet every cycle of its control
   flow graph?  The termination encoding makes exactly the cut points least
   fixpoints and reads every other location as a greatest fixpoint, so a cycle
   without a cut point is a loop the encoding takes to terminate.

   Without arguments: [LTS.Problem.cut_points_of] on random directed graphs
   (up to 9 vertices, self-loops and 2-cycles included) and on the graphs
   that defeated an earlier version, where every vertex of a cycle had one
   predecessor and one successor once the vertices of degree at most one were
   removed.  With FILE.t2 arguments: each file is read in integer mode,
   simplified by [LTS.Problem.analyze] as the solvers do, and the simplified
   graph is checked; a FILE.smt2 argument is an integer transition system,
   read as [-p pltsterm] reads it (the same cut points decide its encoding).  Removing the cut points from the graph must leave it
   acyclic.  Every graph is checked under both tie-breaking rules of
   [LTS.Problem.cut_point_choice].  Without arguments also: the loop-heads
   rule picks the loop heads {l1, l5} on the simplified graph of term-comp's
   [fun2.t2_fixed], and its choice does not depend on the location names (a
   renaming of the vertices, the edges kept in the same order, renames the
   chosen set).  With [--print] before the files, each file's two sets are
   printed as [CUT <file> <graph|heads> <set>] lines.  Exit status 0 when
   every graph passes, 1 otherwise. *)
open Core
module P = LTS.Problem

let graph_of_edges edges =
  let g = P.G.create () in
  List.iter edges ~f:(fun (s, d) ->
      P.G.add_vertex g s;
      P.G.add_vertex g d;
      P.G.add_edge g s d);
  g

(* [None] when the cut points meet every cycle, else a cycle-free witness
   description *)
let rank_of_edges edges =
  let start = match edges with (s, _) :: _ -> s | [] -> "" in
  ( start,
    P.rank_of (List.map edges ~f:(fun (s, d) -> (s, LTS.Problem.Skip, d))) start
  )

let cut_points ~choice edges g =
  let start, rank = rank_of_edges edges in
  P.cut_points_of ~choice ~start ~rank (P.G.copy g) Set.Poly.empty

let check ~choice edges g =
  let cps = cut_points ~choice edges g in
  let h = P.G.copy g in
  Set.iter cps ~f:(fun v -> if P.G.mem_vertex h v then P.G.remove_vertex h v);
  if P.DFS.has_cycle h then
    Some
      (sprintf "cut points {%s} leave a cycle"
         (String.concat ~sep:", " (Set.to_list cps)))
  else None

let str_of_edges edges =
  String.concat ~sep:" " (List.map edges ~f:(fun (s, d) -> s ^ "->" ^ d))

let fixed_cases =
  [
    (* a pure cycle whose vertices all have one predecessor and one successor *)
    [ ("a", "b"); ("b", "c"); ("c", "a") ];
    (* the same once the start and the exits (degree one) are removed *)
    [
      ("s", "a"); ("a", "b"); ("b", "c"); ("c", "a"); ("b", "xb"); ("c", "xc");
    ];
    [ ("a", "b"); ("b", "c"); ("c", "d"); ("d", "a") ];
    [ ("a", "b"); ("b", "a") ];
    [ ("a", "a") ];
  ]

let random_edges rng =
  let n = 1 + Random.State.int rng 9 in
  let m = Random.State.int rng (2 * n + 2) in
  List.init m ~f:(fun _ ->
      ( sprintf "v%d" (Random.State.int rng n),
        sprintf "v%d" (Random.State.int rng n) ))

(* the simplified control-flow graph of term-comp's
   Integer_Transition_Systems/From_T2/fun2.t2_fixed.smt2 as the solvers see it
   (start [init]); its loop heads are l1 and l5 *)
let fun2 =
  [
    ("init", "l1"); ("l1", "l2"); ("l1", "l5"); ("l2", "l1"); ("l4", "l2");
    ("l4", "l5"); ("l5", "l2"); ("l5", "l4");
  ]

(* the loop-heads choice commutes with renaming: rename each vertex [v] to
   [f v] keeping the edges' order, and the chosen set is renamed by [f] *)
let check_renaming edges =
  let names =
    List.dedup_and_sort ~compare:String.compare
      (List.concat_map edges ~f:(fun (s, d) -> [ s; d ]))
  in
  (* a renaming that reverses the names' order and so their hash order *)
  let n = List.length names in
  let f =
    let tbl =
      List.mapi names ~f:(fun i v -> (v, sprintf "r%03d_%s" (n - i) v))
    in
    fun v -> List.Assoc.find_exn tbl ~equal:String.equal v
  in
  let renamed = List.map edges ~f:(fun (s, d) -> (f s, f d)) in
  let a = cut_points ~choice:P.Loop_heads edges (graph_of_edges edges) in
  let b = cut_points ~choice:P.Loop_heads renamed (graph_of_edges renamed) in
  if Set.equal (Set.Poly.map a ~f) b then None
  else
    Some
      (sprintf "renaming moved the loop-heads set: {%s} renamed to {%s}"
         (String.concat ~sep:", " (Set.to_list (Set.Poly.map a ~f)))
         (String.concat ~sep:", " (Set.to_list b)))

(* a [.smt2] file is an integer transition system, read and turned into an
   LTS as [-p pltsterm] does; anything else is read as T2 *)
let read file =
  if String.is_suffix file ~suffix:".smt2" then
    Or_error.map (PLTS.Parser.from_file ~print:(fun _ -> ()) file)
      ~f:(PLTS.Problem.lts_of ~print:(fun _ -> ()))
  else LTS.Parser.from_file ~integers:Ast.IntegerReading.Mathematical file

let print_sets = ref false

let check_file file =
  match try read file with exn_ -> Or_error.of_exn exn_ with
  | Error e ->
      printf "SKIP %s (%s)\n" file (Error.to_string_hum e);
      `Skip
  | Ok lts ->
      let one (choice, label) =
        let _, cps, (_, _, _, _, trans, _) =
          P.analyze ~print:(fun _ -> ()) ~cut_point_choice:choice lts
        in
        if !print_sets then
          printf "CUT %s %s %s\n" file label
            (String.concat ~sep:"," (Set.to_list cps));
        let g = P.graph_of trans in
        let h = P.G.copy g in
        Set.iter cps ~f:(fun v ->
            if P.G.mem_vertex h v then P.G.remove_vertex h v);
        if P.DFS.has_cycle h then (
          printf "FAIL %s (%s): cut points {%s} leave a cycle\n" file label
            (String.concat ~sep:", " (Set.to_list cps));
          false)
        else true
      in
      let ok =
        List.map [ (P.Graph_order, "graph"); (P.Loop_heads, "heads") ] ~f:one
      in
      if List.for_all ok ~f:Fn.id then `Pass else `Fail

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  let files =
    match files with
    | "--print" :: files ->
        print_sets := true;
        files
    | files -> files
  in
  if List.is_empty files then (
    let failures = ref 0 in
    let fail edges why =
      incr failures;
      printf "FAIL %s: %s\n" (str_of_edges edges) why
    in
    let run edges =
      List.iter [ P.Graph_order; P.Loop_heads ] ~f:(fun choice ->
          Option.iter (check ~choice edges (graph_of_edges edges))
            ~f:(fail edges));
      Option.iter (check_renaming edges) ~f:(fail edges)
    in
    List.iter fixed_cases ~f:run;
    run fun2;
    (let got = cut_points ~choice:P.Loop_heads fun2 (graph_of_edges fun2) in
     if not (Set.equal got (Set.Poly.of_list [ "l1"; "l5" ])) then
       fail fun2
         (sprintf "loop-heads choice {%s}, expected {l1, l5}"
            (String.concat ~sep:", " (Set.to_list got))));
    let rng = Random.State.make [| 20261102 |] in
    let trials = 20000 in
    for _ = 1 to trials do
      run (random_edges rng)
    done;
    printf
      "lts_cut_points: %d fixed + %d random graphs, both choices and the \
       renaming check, %d failures\n"
      (List.length fixed_cases + 1) trials !failures;
    if !failures > 0 then exit 1)
  else
    let results = List.map files ~f:check_file in
    let count r = List.count results ~f:(Stdlib.( = ) r) in
    printf "lts_cut_points: %d files, %d pass, %d fail, %d skipped\n"
      (List.length files) (count `Pass) (count `Fail) (count `Skip);
    if count `Fail > 0 then exit 1
