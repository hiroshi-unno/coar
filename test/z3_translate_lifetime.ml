(* Is copying a term or a model from one Z3 context into another safe through
   the OCaml bindings, and is the copy this tree can use instead safe?

   The bindings wrap every object a native call returns with the context
   given as the call's FIRST argument: the wrapper raises that context's use
   count (so the context outlives the object) and its finalizer releases the
   object through that context.  For [Z3.Expr.translate e dst] and
   [Z3.Model.translate m dst] the first argument is the SOURCE context, while
   the object returned belongs to [dst].  So:
   - [dst]'s use count does not see the copy: once [dst]'s own handles are
     collected, [dst] is deleted while the copy lives, and the copy's
     finalizer then reads freed memory;
   - the copy's finalizer releases a term of [dst] through the source
     context's term manager, which, when the count reaches zero, frees the
     term into the wrong manager's allocator and hash table.
   Either corrupts the heap at a later, unrelated allocation (glibc's
   "corrupted double-linked list", a segmentation fault, a bus error).

   Each case below runs in a child process, a loop of [n] rounds that makes
   two contexts, builds a small quantified linear question in one, copies it
   or its model into the other, drops both contexts and forces a full major
   collection (so every finalizer of the round runs before the next round
   allocates):
   - [expr]: the question copied by [Z3.Expr.translate] and asked in the
     destination (the copy shares its terms with the destination's solver,
     so it is rarely their last holder; reported, not judged);
   - [expr_release]: the copy is the last holder of its terms and is
     collected while the destination is still reachable, so its release
     goes through the source context;
   - [expr_outlive]: the copy is still reachable when the destination's own
     handles are collected, and is printed afterwards;
   - [model]: the question asked in one context and its model copied into
     the other by [Z3.Model.translate];
   - [parse]: the question copied as SMT-LIB text ([Z3.Solver.to_string]
     read back by [Z3.SMT.parse_smtlib2_string] into the destination), and
     its model read in the destination: every object is made by a call whose
     first argument is the context it belongs to.  It must complete every
     round with the answers the uncopied question gets.
   The defect was repaired in the bindings by Z3 pull request #11270 (the
   wrapper of a [translate] result takes the destination context), first
   released in 5.3.3.  So what passes depends on the linked library:
   - before 5.3.3 the test asserts the defect, so that a change of library
     that repairs it is noticed: exit 0 when [parse] completes and
     [expr_release], [expr_outlive] and [model] each fail (killed by a
     signal, aborting, or raising Z3's internal error); 3 when one of those
     three completes (re-check before relying on a copy);
   - from 5.3.3 on it asserts the repair: exit 0 when all five cases complete
     every round with the reference answers; 3 when one of the three
     [translate] cases fails (the defect is back);
   and in both, 1 when [parse] fails or disagrees.  Usage:
   [z3_translate_lifetime.exe [ROUNDS]] (default 3000). *)

(* does the linked library carry the bindings' repair of [translate]? *)
let translate_repaired =
  (Z3.Version.major, Z3.Version.minor, Z3.Version.build) >= (5, 3, 3)

let rounds =
  if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 3000

(* a satisfiable or unsatisfiable question over x, y and one bound z, which
   depends on [i] so rounds differ *)
let question ctx i =
  let int n = Z3.Arithmetic.Integer.mk_numeral_i ctx n in
  let var n = Z3.Arithmetic.Integer.mk_const_s ctx n in
  let x = var "x" and y = var "y" and z = var "z" in
  let open Z3 in
  let body =
    Boolean.mk_implies ctx
      (Arithmetic.mk_le ctx (int 0) z)
      (Arithmetic.mk_le ctx z
         (Arithmetic.mk_add ctx
            [ Arithmetic.mk_mul ctx [ int ((i mod 3) + 1); x ]; z ]))
  in
  let q =
    Quantifier.expr_of_quantifier
      (Quantifier.mk_forall_const ctx [ z ] body None [] [] None None)
  in
  Boolean.mk_and ctx
    [ q;
      Arithmetic.mk_lt ctx (int (i mod 7)) (Arithmetic.mk_add ctx [ x; y ]);
      (if i mod 5 = 0 then Arithmetic.mk_lt ctx x (int (-1 - (i mod 4)))
       else Arithmetic.mk_le ctx (int (-(i mod 4))) x) ]

let status s =
  match Z3.Solver.check s [] with
  | Z3.Solver.SATISFIABLE -> "sat"
  | UNSATISFIABLE -> "unsat"
  | UNKNOWN -> "unknown"

(* the answer of the question asked where it was made *)
let reference i =
  let ctx = Z3.mk_context [] in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add s [ question ctx i ];
  status s

let round case i =
  let src = Z3.mk_context [] and dst = Z3.mk_context [] in
  let phi = question src i in
  let answer, model_text =
    match case with
    | `Expr ->
        let s = Z3.Solver.mk_solver dst None in
        Z3.Solver.add s [ Z3.Expr.translate phi dst ];
        let st = status s in
        (st, Option.map Z3.Model.to_string (Z3.Solver.get_model s))
    | `Expr_release ->
        (* the copy is the last holder of its terms and is collected while
           [dst] is still reachable: its release goes through [src] *)
        let copy = Z3.Expr.translate phi dst in
        let text = Z3.Expr.to_string copy in
        let s = Z3.Solver.mk_solver dst None in
        Z3.Solver.add s [ Z3.Expr.mk_fresh_const dst "w" (Z3.Boolean.mk_sort dst) ];
        let st = status s in
        ignore (Sys.opaque_identity text);
        Gc.full_major ();
        ignore (Sys.opaque_identity dst);
        ignore (Sys.opaque_identity s);
        (ignore (Sys.opaque_identity st); ("", None))
    | `Expr_outlive ->
        (* the copy is still reachable when [dst]'s own handles are
           collected, and is used afterwards *)
        let copy =
          let s = Z3.Solver.mk_solver dst None in
          let copy = Z3.Expr.translate phi dst in
          Z3.Solver.add s [ copy ];
          ignore (status s);
          copy
        in
        Gc.full_major ();
        let text = Z3.Expr.to_string copy in
        ignore (Sys.opaque_identity text);
        ("", None)
    | `Model ->
        let s = Z3.Solver.mk_solver src None in
        Z3.Solver.add s [ phi ];
        let st = status s in
        ( st,
          Option.map
            (fun m -> Z3.Model.to_string (Z3.Model.translate m dst))
            (Z3.Solver.get_model s) )
    | `Parse ->
        let s0 = Z3.Solver.mk_solver src None in
        Z3.Solver.add s0 [ phi ];
        let text = Z3.Solver.to_string s0 in
        let s = Z3.Solver.mk_solver dst None in
        Z3.Solver.add s
          (Z3.AST.ASTVector.to_expr_list
             (Z3.SMT.parse_smtlib2_string dst text [] [] [] []));
        let st = status s in
        (st, Option.map Z3.Model.to_string (Z3.Solver.get_model s))
  in
  ignore (Sys.opaque_identity model_text);
  Gc.full_major ();
  answer

let name = function
  | `Expr -> "expr"
  | `Expr_release -> "expr_release"
  | `Expr_outlive -> "expr_outlive"
  | `Model -> "model"
  | `Parse -> "parse"

(* runs [case] in a child; [Ok ()] when every round completed with the
   reference answers, [Error why] otherwise *)
let run case refs =
  flush_all ();
  let rd, wr = Unix.pipe () in
  match Unix.fork () with
  | 0 ->
      Unix.close rd;
      let out = Unix.out_channel_of_descr wr in
      let ok = ref true in
      for i = 0 to rounds - 1 do
        (* the parent reads the last round started, to say where a crash hit *)
        Printf.fprintf out "%d\n%!" i;
        let a = round case i in
        (* the two lifetime probes ask nothing whose answer is compared *)
        if a <> "" && a <> refs.(i mod Array.length refs) then ok := false
      done;
      Stdlib.exit (if !ok then 0 else 4)
  | pid -> (
      Unix.close wr;
      let inc = Unix.in_channel_of_descr rd in
      let last = ref (-1) in
      (try
         while true do
           last := int_of_string (input_line inc)
         done
       with End_of_file -> ());
      close_in inc;
      let at = Printf.sprintf " in round %d" (!last + 1) in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 -> Ok ()
      | WEXITED 4 -> Error "completed, an answer differed"
      | WEXITED 2 -> Error ("raised an uncaught exception" ^ at)
      | WEXITED n -> Error (Printf.sprintf "exited %d%s" n at)
      | WSIGNALED n -> Error (Printf.sprintf "killed by signal %d%s" n at)
      | WSTOPPED n -> Error (Printf.sprintf "stopped by signal %d%s" n at))

let () =
  (* the answers repeat with period 105 = lcm of the moduli above *)
  let refs = Array.init 105 reference in
  Printf.printf "Z3 %s: asserting that translate is %s\n%!" Z3.Version.to_string
    (if translate_repaired then "repaired" else "still unsafe");
  let report case =
    let r = run case refs in
    Printf.printf "%-10s %d rounds: %s\n%!" (name case) rounds
      (match r with Ok () -> "completed" | Error why -> why);
    r
  in
  let parse = report `Parse in
  ignore (report `Expr);
  let translated = List.map report [ `Expr_release; `Expr_outlive; `Model ] in
  let completed = List.filter Result.is_ok translated in
  if Result.is_error parse then (
    print_endline "FAIL: the SMT-LIB copy did not complete";
    exit 1)
  else if translate_repaired then
    if List.length completed = List.length translated then
      print_endline "PASS (translate is repaired: every case completed)"
    else (
      print_endline
        "CHANGED: a translate case failed on a Z3 that carries the repair";
      exit 3)
  else if completed <> [] then (
    print_endline
      "CHANGED: a translate case completed; the bindings may wrap a copy \
       with its own context now";
    exit 3)
  else print_endline "PASS (the translate defect is still present)"
