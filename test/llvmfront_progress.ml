(* [LLVMFront.Progress.regions] (lib/LLVMFront/progress.ml, copied here as
   [Llvmfront_progress_regions]) on hand-made control-flow graphs: for each
   block, the head of the outermost loop marked [llvm.loop.mustprogress] that
   contains it, and the refusal of a marked branch that is no back edge.
   Each case gives the successor lists (block 0 the entry), the marked
   blocks, and the expected regions written out by hand from the C shape the
   graph stands for.  One line per case, then the count; exits 1 when a case
   differs.  Run with ./_build/default/test/llvmfront_progress.exe *)

let show = function
  | Llvmfront_progress_regions.Irreducible b -> Printf.sprintf "irreducible at %d" b
  | Regions r ->
      String.concat " "
        (Array.to_list
           (Array.map (function None -> "-" | Some h -> string_of_int h) r))

let cases =
  [
    (* while (c) body;  0 -> 1(cond) -> 2(body) -> 1, 1 -> 3(exit) *)
    ("while", [| [ 1 ]; [ 2; 3 ]; [ 1 ]; [] |], [ 2 ], "- 1 1 -");
    (* the same loop unmarked (while (1) with a break) *)
    ("unmarked", [| [ 1 ]; [ 2; 3 ]; [ 1 ]; [] |], [], "- - - -");
    (* do body while (c): 0 -> 1(body) -> 2(latch) -> 1 | 3 *)
    ("do-while", [| [ 1 ]; [ 2 ]; [ 1; 3 ]; [] |], [ 2 ], "- 1 1 -");
    (* nested, both marked: outer head 1, inner head 3; inner exit 5 goes back
       to 1 through 6; the outermost head names every block of both *)
    ( "nested",
      [| [ 1 ]; [ 2; 7 ]; [ 3 ]; [ 4; 5 ]; [ 3 ]; [ 6 ]; [ 1 ]; [] |],
      [ 4; 6 ],
      "- 1 1 1 1 1 1 -" );
    (* nested, only the inner marked: the outer loop is a while (1) *)
    ( "inner only",
      [| [ 1 ]; [ 2; 7 ]; [ 3 ]; [ 4; 5 ]; [ 3 ]; [ 6 ]; [ 1 ]; [] |],
      [ 4 ],
      "- - - 3 3 - - -" );
    (* nested, only the outer marked: a while (1) inside it stays in the
       outer activation *)
    ( "outer only",
      [| [ 1 ]; [ 2; 7 ]; [ 3 ]; [ 4; 5 ]; [ 3 ]; [ 6 ]; [ 1 ]; [] |],
      [ 6 ],
      "- 1 1 1 1 1 1 -" );
    (* two loops in sequence, each its own region *)
    ( "sequence",
      [| [ 1 ]; [ 2; 3 ]; [ 1 ]; [ 4 ]; [ 5; 6 ]; [ 4 ]; [] |],
      [ 2; 5 ],
      "- 1 1 - 4 4 -" );
    (* a continue: two latches of one head *)
    ( "two latches",
      [| [ 1 ]; [ 2; 5 ]; [ 3; 4 ]; [ 1 ]; [ 1 ]; [] |],
      [ 3; 4 ],
      "- 1 1 1 1 -" );
    (* a break from the body: the break target is outside *)
    ( "break",
      [| [ 1 ]; [ 2; 4 ]; [ 3; 4 ]; [ 1 ]; [] |],
      [ 3 ],
      "- 1 1 1 -" );
    (* an irreducible cycle 1 <-> 2 entered at both: the marked branch at 2
       goes to 1, which does not dominate 2 *)
    ("irreducible", [| [ 1; 2 ]; [ 2; 3 ]; [ 1 ]; [] |], [ 2 ], "irreducible at 2");
    (* an unreachable marked block is ignored *)
    ("unreachable", [| [ 1 ]; []; [ 2 ] |], [ 2 ], "- - -");
    (* a self loop *)
    ("self", [| [ 1 ]; [ 1; 2 ]; [] |], [ 1 ], "- 1 -");
  ]

let () =
  let bad = ref 0 in
  List.iter
    (fun (name, succs, marked, want) ->
      let got = show (Llvmfront_progress_regions.regions succs marked) in
      let ok = got = want in
      if not ok then incr bad;
      Printf.printf "%s %s: got %s%s\n" (if ok then "ok " else "BAD") name got
        (if ok then "" else ", want " ^ want))
    cases;
  Printf.printf "%d cases, %d not as expected\n" (List.length cases) !bad;
  exit (if !bad = 0 then 0 else 1)
