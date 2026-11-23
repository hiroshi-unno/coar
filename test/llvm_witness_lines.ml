(* The invariant lines of the direct LLVM route, without LLVM.

   Part 1 rewrites fixed formulas through a hand-written map and compares the
   lines with the expected ones: the weakening for the two holders of a
   signed and of an unsigned value, a conjunct dropped for a parameter that
   holds no C variable, for a 64-bit variable and for division, and the
   refusals in Bv mode and without a loop location; a termination loop head's
   transition, over the variables and their earlier values; and the state
   lines of a NO's path, the holders read back as C values; no line for a
   termination NO (a lasso or a cycle head).

   Part 3 reads a path out of a refutation built by hand, one of whose steps
   is recorded only as a fact derived from the step before.

   Part 4 cuts a hand-built MuVal violation's bindings into the steps they
   belong to, the binding after a call's return included.

   Part 5 reads the thread lines of a NO's path of a program that creates
   threads out of the product's tuples.

   Part 2 solves test/llvm_witness/loop_unsigned.hes (the shape the
   translation gives one loop) with the PCSat arm of -p llvmsafe and prints
   the lines its solution gives; it checks only that the verdict is YES and
   that the loop head gets an invariant line, since which invariant a CEGIS
   run finds varies.

   Run from the repository root:
     ./_build/default/test/llvm_witness_lines.exe config/solver/pcsat.json
   It ends with "DONE: n of n" for the checks that passed. *)

open Core
open CoAR
open Ast
open Ast.LogicOld

let passed = ref 0
let total = ref 0

let check name ok =
  incr total;
  if ok then incr passed else eprintf "FAILED: %s\n%!" name

let int32 name = { LLVMWitness.Cmap.name; ctype = { signed = true; width = 32 }; global = false }
let uint32 name = { LLVMWitness.Cmap.name; ctype = { signed = false; width = 32 }; global = false }
let long64 name = { LLVMWitness.Cmap.name; ctype = { signed = true; width = 64 }; global = false }

let point ?(loc = Some (5, 3)) ?start ?(before = []) ?(entry = false) params =
  { LLVMWitness.Cmap.pred = "S_main_1"; func = "main"; loc; start; before; entry; params }

let var x = Term.mk_var (Ident.Tvar x) T_int.SInt
let num n = T_int.mk_int (Z.of_int n)

let line ?(mode = LLVMWitness.Cmap.Int) p phi =
  LLVMWitness.Cinvariant.string_of_line (LLVMWitness.Cinvariant.of_solution mode p phi)

let expect name got want =
  check name (String.equal got want);
  if not (String.equal got want) then eprintf "  got:  %s\n  want: %s\n%!" got want

let part1 () =
  let params = [ ("x1", int32 "i"); ("x2", uint32 "n"); ("x4", long64 "l") ] in
  let p = point params in
  expect "signed"
    (line p (Formula.leq (var "x1") (num 100)))
    "(invariant (loc 5 3) (function \"main\") (vars (i signed 32)) (or (<= i 100) (and (< i 0) (<= (+ i \
     4294967296) 100))))";
  expect "unsigned"
    (line p (Formula.geq (var "x2") (num 0)))
    "(invariant (loc 5 3) (function \"main\") (vars (n unsigned 32)) (or (>= n 0) (and (>= n 2147483648) \
     (>= (- n 4294967296) 0))))";
  expect "two conjuncts, one dropped"
    (line p
       (Formula.and_of
          [ Formula.geq (var "x1") (num 0); Formula.leq (var "x3") (num 7); Formula.leq (var "x4") (num 1) ]))
    "(invariant (loc 5 3) (function \"main\") (vars (i signed 32)) (or (>= i 0) (and (< i 0) (>= (+ i \
     4294967296) 0))))";
  expect "two variables"
    (line p (Formula.leq (var "x1") (var "x2")))
    "(invariant (loc 5 3) (function \"main\") (vars (i signed 32) (n unsigned 32)) (or (<= i n) (and (< i 0) \
     (<= (+ i 4294967296) n)) (and (>= n 2147483648) (<= i (- n 4294967296))) (and (< i 0) (>= n 2147483648) \
     (<= (+ i 4294967296) (- n 4294967296)))))";
  expect "division"
    (line p (Formula.eq (T_int.mk_rem Value.Euclidean (var "x1") (num 2)) (num 0)))
    "(skipped (loc 5 3) (function \"main\") \"no conjunct can be written over C variables: a term outside \
     linear integer arithmetic\")";
  expect "64-bit"
    (line p (Formula.leq (var "x4") (num 1)))
    "(skipped (loc 5 3) (function \"main\") \"no conjunct can be written over C variables: l is a 64-bit \
     variable\")";
  (* a signed comparison as the translation writes it, reading the holder
     back as the C value: (= true (ite (>= x 2^31) (> (- x 2^32) 0) (> x 0))) *)
  let positive t = T_bool.of_formula (Formula.gt t (num 0)) in
  let signed_read x =
    Formula.eq (T_bool.mk_true ())
      (T_bool.ifte
         (Formula.geq (var x) (num 2147483648))
         (positive (T_int.mk_sub (var x) (T_int.mk_int (Z.of_string "4294967296"))))
         (positive (var x)))
  in
  expect "conditional settled by the holders' ranges"
    (line p (signed_read "x1"))
    "(invariant (loc 5 3) (function \"main\") (vars (i signed 32)) (> i 0))";
  expect "conditional not settled"
    (line p
       (Formula.eq (T_bool.mk_true ())
          (T_bool.ifte (Formula.geq (var "x1") (num 7)) (positive (var "x1")) (T_bool.mk_false ()))))
    "(skipped (loc 5 3) (function \"main\") \"no conjunct can be written over C variables: a term outside \
     linear integer arithmetic\")";
  expect "conditional beside a holder read directly"
    (line p (Formula.or_of [ signed_read "x1"; Formula.leq (var "x1") (num (-5)) ]))
    "(invariant (loc 5 3) (function \"main\") (vars (i signed 32)) (or (or (> i 0) (<= i (- 5))) (and (< i 0) \
     (or (> (- (+ i 4294967296) 4294967296) 0) (<= (+ i 4294967296) (- 5))))))";
  expect "bv" (line ~mode:Bv p (Formula.mk_true ())) "(skipped (loc 5 3) (function \"main\") \"a bit-vector solution\")";
  expect "no location"
    (line (point ~loc:None params) (Formula.mk_true ()))
    "(skipped (function \"main\") \"the IR gives no location\")";
  expect "false" (line p (Formula.mk_false ())) "(invariant (loc 5 3) (function \"main\") (vars) false)";
  let prev = LLVMWitness.Certificate.prev_name in
  expect "transition"
    (LLVMWitness.Cinvariant.string_of_line
       (LLVMWitness.Cinvariant.of_transition Int p
          (Formula.and_of [ Formula.lt (var "x1") (var (prev "x1")); Formula.geq (var (prev "x1")) (num 0) ])))
    "(transition (loc 5 3) (function \"main\") (vars (i signed 32)) (and (< i (prev i)) (>= (prev i) 0)))";
  (* a transition is not weakened for a value's two holders, which would make
     it not well founded; a 64-bit conjunct is still dropped *)
  expect "transition, two variables"
    (LLVMWitness.Cinvariant.string_of_line
       (LLVMWitness.Cinvariant.of_transition Int p
          (Formula.and_of [ Formula.lt (var "x2") (var (prev "x2")); Formula.leq (var "x4") (var (prev "x4")) ])))
    "(transition (loc 5 3) (function \"main\") (vars (n unsigned 32)) (< n (prev n)))";
  let path =
    LLVMWitness.Certificate.Fails
      {
        path =
          [
            { pred = Ident.Pvar "S_main_0"; args = []; binds = []; parent = None };
            {
              pred = Ident.Pvar "S_main_1";
              args = [ (Ident.Tvar "x1", num 5); (Ident.Tvar "x2", num (-1)) ];
              binds = [];
              parent = Some 0;
            };
            {
              pred = Ident.Pvar "S_main_1";
              args = [ (Ident.Tvar "x1", T_int.mk_int (Z.of_string "4294967291")); (Ident.Tvar "x3", num 1) ];
              binds = [];
              parent = Some 1;
            };
          ];
        violated_in = None;
      }
  in
  expect "path"
    (String.concat ~sep:"\n"
       (List.map ~f:LLVMWitness.Cinvariant.string_of_line
          (LLVMWitness.Cinvariant.lines_of_certificate { mode = Int; points = [ p ]; threads = []; globals = []; preds = [] } path)))
    "(state (loc 5 3) (function \"main\") (vars (i signed 32) (n unsigned 32)) (and (= i 5) (= n 4294967295)))\n\
     (state (loc 5 3) (function \"main\") (vars (i signed 32)) (= i (- 5)))\n\
     (end (function \"main\"))";
  (* the violation in main after a callee returned: the callee's summary
     steps come last, so the function is the violating step's, not the last
     step's *)
  expect "path, violation after a return"
    (String.concat ~sep:"\n"
       (List.map ~f:LLVMWitness.Cinvariant.string_of_line
          (LLVMWitness.Cinvariant.lines_of_certificate { mode = Int; points = [ p ]; threads = []; globals = []; preds = [] }
             (LLVMWitness.Certificate.Fails
                {
                  path =
                    [
                      { pred = Ident.Pvar "S_main_0"; args = []; binds = []; parent = None };
                      { pred = Ident.Pvar "T_check_4"; args = []; binds = []; parent = None };
                    ];
                  violated_in = Some (Ident.Pvar "S_main_0");
                }))))
    "(end (function \"main\"))";
  (* a NO of a termination problem: a lasso gives the round's visits with
     their values, unless the stem visits the same loop head (then one cycle
     with true), and a cycle head alone one cycle with true; Bv nothing *)
  let step pred args = { LLVMWitness.Certificate.pred = Ident.Pvar pred; args; binds = []; parent = None } in
  let cycles name ?(mode = LLVMWitness.Cmap.Int) cert expected =
    expect ("termination NO, " ^ name)
      (String.concat ~sep:"\n"
         (List.map ~f:LLVMWitness.Cinvariant.string_of_line
            (LLVMWitness.Cinvariant.lines_of_certificate { mode; points = [ p ]; threads = []; globals = []; preds = [] } cert)))
      expected
  in
  cycles "lasso"
    (LLVMWitness.Certificate.Cycles
       {
         stem = [ step "S_main_0" [] ];
         cycle = [ step "S_main_1" [ (Ident.Tvar "x1", num 5) ]; step "S_main_1" [ (Ident.Tvar "x1", num (-5)) ] ];
         recurrent = None;
       })
    "(cycle (loc 5 3) (function \"main\") (vars (i signed 32)) (= i 5))\n\
     (cycle (loc 5 3) (function \"main\") (vars (i signed 32)) (= i (- 5)))\n\
     (round-loop (loc 5 3) (function \"main\"))";
  cycles "lasso whose loop the stem visits"
    (LLVMWitness.Certificate.Cycles
       {
         stem = [ step "S_main_0" []; step "S_main_1" [ (Ident.Tvar "x1", num 0) ] ];
         cycle = [ step "S_main_1" [ (Ident.Tvar "x1", num 1) ] ];
         recurrent = None;
       })
    "(state (loc 5 3) (function \"main\") (vars (i signed 32)) (= i 0))\n\
     (cycle (loc 5 3) (function \"main\") (vars) true)\n\
     (round-loop (loc 5 3) (function \"main\"))";
  cycles "cycle head"
    (LLVMWitness.Certificate.Cycles { stem = [ step "S_main_1" [] ]; cycle = []; recurrent = None })
    "(cycle (loc 5 3) (function \"main\") (vars) true)";
  cycles "bv, cycle head" ~mode:Bv
    (LLVMWitness.Certificate.Cycles { stem = [ step "S_main_1" [] ]; cycle = []; recurrent = None })
    "(cycle (loc 5 3) (function \"main\") (vars) true)";
  (* Bv mode: a value is the C value of its bit pattern, two's complement for
     a signed variable; a constant of another width says nothing *)
  let bits n z = T_bv.mk_bvnum ~size:(Some n) (Z.of_string z) in
  cycles "bv, lasso" ~mode:Bv
    (LLVMWitness.Certificate.Cycles
       {
         stem = [ step "S_main_0" [] ];
         cycle =
           [
             step "S_main_1" [ (Ident.Tvar "x1", bits 32 "4294967295"); (Ident.Tvar "x2", bits 32 "4294967295") ];
             step "S_main_1" [ (Ident.Tvar "x1", bits 32 "1"); (Ident.Tvar "x2", bits 16 "1") ];
           ];
         recurrent = None;
       })
    "(cycle (loc 5 3) (function \"main\") (vars (i signed 32) (n unsigned 32)) (and (= i (- 1)) (= n 4294967295)))\n\
     (cycle (loc 5 3) (function \"main\") (vars (i signed 32)) (= i 1))\n\
     (round-loop (loc 5 3) (function \"main\"))"

(* A refutation built by hand: the query's fact, an edge to S_main_1(0), a
   fact S_main_1(1) derived from S_main_1(0) with no edge recorded, an end at
   S_main_1(1), and a derived fact S_main_1(5) that nothing enters, which must
   not start the path. *)
let part3 () =
  let u p = Ident.uninterp_pvar (Ident.Pvar p) in
  let atom p args = ExAtom.PApp ((u p, List.map args ~f:(fun _ -> T_int.SInt)), List.map args ~f:num) in
  let ex ?(neg = []) ?(pos = []) () =
    { ExClause.positive = Set.Poly.of_list pos; negative = Set.Poly.of_list neg }
  in
  let node ?(premises = []) id example =
    { PCSP.Refutation.id; example; rule = None; subst = None; via = None; premises; assumed = false }
  in
  let r =
    {
      PCSP.Refutation.senv = Map.Poly.empty;
      conclusion = PCSP.Refutation.Labeling;
      roots = [];
      nodes =
        [
          node 0 (ex ~pos:[ atom "S_main_0" [] ] ());
          node 1 (ex ~neg:[ atom "S_main_0" [] ] ~pos:[ atom "S_main_1" [ 0 ] ] ());
          node ~premises:[ 0; 1 ] 2 (ex ~pos:[ atom "S_main_1" [ 0 ] ] ());
          node ~premises:[ 2 ] 3 (ex ~pos:[ atom "S_main_1" [ 1 ] ] ());
          node 4 (ex ~neg:[ atom "S_main_1" [ 1 ] ] ());
          node 5 (ex ~pos:[ atom "S_main_1" [ 5 ] ] ());
        ];
    }
  in
  let path =
    LLVMWitness.Certificate.path_of_refutation
      ~preds:[ (Ident.Pvar "S_main_0", []); (Ident.Pvar "S_main_1", [ Ident.Tvar "x1" ]) ]
      r
  in
  expect "path of a refutation"
    (String.concat ~sep:" "
       (List.map path ~f:(fun { LLVMWitness.Certificate.pred = Ident.Pvar p; args; _ } ->
            p ^ "(" ^ String.concat ~sep:"," (List.map args ~f:(fun (_, t) -> Term.str_of t)) ^ ")")))
    "S_main_0() S_main_1(0) S_main_1(1)";
  expect "function of a predicate"
    (Option.value ~default:"" (LLVMWitness.Certificate.function_of_pred (Ident.Pvar "S_my_func_12")))
    "my_func"

(* A violation built by hand, cut into each step's bindings: step 0 binds
   [a], calls step 1 (which binds [n2]) and, after the call returns, binds
   [r] (a binding met after a child's subtree belongs to the last step that
   subtree began, here step 1) before reaching step 2 (which binds [n3]);
   the query's [q] goes first in step 0's. *)
let part4 () =
  let b x = { MuVal.Witness.var = Ident.Tvar x; sort = T_int.SInt; value = num 0 } in
  let step index pred events parent = { MuVal.Witness.index; pred = Ident.Pvar pred; args = []; events; parent } in
  let v =
    {
      MuVal.Witness.source = "test";
      initial = [ b "q" ];
      roots = [ 0 ];
      steps =
        [
          step 0 "S_main_0" [ Bind (b "a"); Child 1; Bind (b "r"); Child 2 ] None;
          step 1 "T_check_4" [ Bind (b "n2") ] (Some 0);
          step 2 "S_main_1" [ Bind (b "n3") ] (Some 0);
        ];
      error = { estep = 2; leaf = None };
      cycle_from = None;
    }
  in
  let names bs = String.concat ~sep:"," (List.map bs ~f:(fun (x : MuVal.Witness.binding) -> Ident.name_of_tvar x.var)) in
  expect "bindings cut by step"
    (String.concat ~sep:" " (Array.to_list (Array.map (MuVal.Witness.binds_by_step v) ~f:names)))
    "q,a n2,r n3";
  expect "the cut concatenates to the order"
    (names (List.concat (Array.to_list (MuVal.Witness.binds_by_step v))))
    (names (MuVal.Witness.bindings_in_order v))

let part2 config_file =
  match Solver.Config.load_config config_file with
  | Error e -> check ("config: " ^ Error.to_string_hum e) false
  | Ok cfg ->
      let module S = Solver.Make (struct
        let config = cfg
      end) in
      let muclp =
        Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) "test/llvm_witness/loop_unsigned.hes")
      in
      let map =
        { LLVMWitness.Cmap.mode = Int; points = [ point [ ("x1", int32 "i"); ("x2", uint32 "n") ] ]; threads = []; globals = []; preds = [] }
      in
      let lines = ref [] in
      let result =
        S.solve_muclp_lts
          ~after_verdict:(fun verdict sol ->
            check "verdict YES" (Stdlib.( = ) verdict Common.Verdict.Valid);
            match sol with
            | None -> check "a solution" false
            | Some cert ->
                lines :=
                  List.map ~f:LLVMWitness.Cinvariant.string_of_line
                    (LLVMWitness.Cinvariant.lines_of_certificate map cert))
          muclp
      in
      check "solved" (Or_error.is_ok result);
      List.iter !lines ~f:print_endline;
      check "an invariant at the loop head"
        (List.exists !lines ~f:(String.is_prefix ~prefix:"(invariant (loc 5 3) (function \"main\")"))

(* Part 5: the thread lines of a NO's path of a program that creates threads,
   from the product's tuples (the shape of a path MuVal gave for main
   creating a thread that reads [x] after main's write and reaches
   reach_error): main moves twice, creates thread 1 on its next move (its
   position leaves [n]), moves again; then thread 1 moves to its read and to
   the call of reach_error.  A step to a position that is not a site (a
   block head) and a step at which no thread moves give no line; the
   violating thread is the one standing at the call of reach_error, else the
   owner of the atomic region.  The thread declarations, printed whatever the
   verdict, give each thread's creator, its create call and its calls of
   reach_error. *)
let part5 () =
  let site ?(before = []) ?(error = false) site sloc =
    { LLVMWitness.Cmap.site; step = true; sloc = Some sloc; before; error; writes = []; joined = []; head = None }
  in
  let map =
    {
      LLVMWitness.Cmap.mode = Int;
      points = [];
      globals = [];
      preds = [];
      threads =
        [
          {
            LLVMWitness.Cmap.index = 0;
            tfunc = "main";
            sites = [ site "b0i8" (31, 3) ~before:[ (30, 13) ]; site "b0i9" (32, 5) ~before:[ (31, 3) ] ];
            creator = None;
            created_at = None;
          };
          {
            index = 1;
            tfunc = "check";
            sites = [ site "b0i4" (22, 7); site "b1i0" (22, 15) ~before:[ (22, 7) ] ~error:true ];
            creator = Some 0;
            created_at = Some (31, 3);
          };
        ];
    }
  in
  let step p = { LLVMWitness.Certificate.pred = Ident.Pvar p; args = []; binds = []; parent = None } in
  let lines path violated_in =
    String.concat ~sep:"\n"
      (List.map ~f:LLVMWitness.Cinvariant.string_of_line
         (LLVMWitness.Cinvariant.lines_of_certificate map
            (LLVMWitness.Certificate.Fails { path = List.map ~f:step path; violated_in = Option.map ~f:(fun p -> Ident.Pvar p) violated_in })))
  in
  expect "threads"
    (lines [ "S_b0_n_a0"; "S_b0i8_n_a0"; "S_b0i9_b0_a0"; "S_b0i9_b0_a0"; "S_b0i11_b0_a0"; "S_b0i11_b0i4_a0"; "S_b0i11_b1i0_a0" ]
       (Some "S_b0i11_b1i0_a0"))
    "(thread-step (thread 0) (loc 31 3) (before (30 13)))\n\
     (thread-create (thread 0) (child 1) (loc 31 3))\n\
     (thread-step (thread 0) (loc 32 5) (before (31 3)))\n\
     (thread-step (thread 1) (loc 22 7) (before))\n\
     (thread-step (thread 1) (loc 22 15) (before (22 7)))\n\
     (thread-at (thread 1) (loc 22 15))\n\
     (thread-error (thread 1) (loc 22 15))";
  expect "thread declarations"
    (String.concat ~sep:"\n"
       (List.map ~f:LLVMWitness.Cinvariant.string_of_line (LLVMWitness.Cinvariant.thread_declarations map)))
    "(thread (index 0) (errors))\n(thread (index 1) (errors (22 15)) (created-by 0 (loc 31 3)))";
  expect "threads, error inside the atomic region"
    (lines [ "S_b0_n_a0"; "S_b0i8_n_a0"; "S_b0i9_b0_a2" ] None)
    "(thread-step (thread 0) (loc 31 3) (before (30 13)))\n\
     (thread-create (thread 0) (child 1) (loc 31 3))\n\
     (thread-step (thread 0) (loc 32 5) (before (31 3)))\n\
     (thread-at (thread 0) (loc 32 5))\n\
     (thread-error (thread 1))"

(* Part 6: the invariant lines of a YES of a program that creates threads.
   Main writes x, creates thread 1, writes z, joins thread 1; thread 1
   writes y.  At each site a line names only the globals no other thread
   writes unordered with it: its own thread's writes, the writes of a
   thread joined before it, and an ancestor's writes made before the
   child on the way was created.  The invariant is the disjunction of the
   tuples' invariants weakened to those globals, counting for the first
   instruction of a block the tuples at the block's head; a site no tuple
   stands at, or one where a tuple has no invariant, is skipped. *)
let part6 () =
  let g name = { (int32 name) with global = true } in
  let site ?(writes = []) ?(joined = []) ?head site sloc =
    { LLVMWitness.Cmap.site; step = true; sloc = Some sloc; before = []; error = false; writes; joined; head }
  in
  let preds =
    [ "S_b0i1_n_a0"; "S_b0i2_n_a0"; "S_b0i3_b0i0_a0"; "S_b0i3_b0i1_a0"; "S_b0i3_b1_a0"; "S_b0i3_d_a0"; "S_b0i4_d_a0" ]
  in
  let map ?(preds = preds) () =
    {
      LLVMWitness.Cmap.mode = Int;
      points = [];
      globals = [ ("g_x", g "x"); ("g_y", g "y"); ("g_z", g "z") ];
      preds;
      threads =
        [
          {
            LLVMWitness.Cmap.index = 0;
            tfunc = "main";
            sites =
              [
                site "b0i1" (10, 3) ~writes:[ "g_x" ];
                site "b0i2" (11, 3);
                site "b0i3" (12, 3) ~writes:[ "g_z" ];
                site "b0i4" (13, 3) ~joined:[ 1 ];
              ];
            creator = None;
            created_at = None;
          };
          {
            index = 1;
            tfunc = "t";
            sites =
              [ site "b0i0" (20, 3) ~writes:[ "g_y" ]; site "b0i1" (21, 3); site "b1i0" (22, 3) ~head:"b1"; site "b2i1" (23, 3) ];
            creator = Some 0;
            created_at = Some (11, 3);
          };
        ];
    }
  in
  let eq x n = Formula.eq (var x) (num n) in
  let invs ?(drop = []) () =
    Map.Poly.of_alist_exn
      (List.filter
         ~f:(fun (p, _) -> not (List.mem drop p ~equal:String.equal))
         [
           ("S_b0i1_n_a0", Formula.and_of [ eq "g_x" 0; eq "g_y" 0; eq "g_z" 0 ]);
           ("S_b0i2_n_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 0 ]);
           ("S_b0i3_b0i0_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 0; eq "g_z" 0 ]);
           ("S_b0i3_b0i1_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 5 ]);
           ("S_b0i3_b1_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 6 ]);
           ("S_b0i3_d_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 5; eq "g_z" 0 ]);
           ("S_b0i4_d_a0", Formula.and_of [ eq "g_x" 1; eq "g_y" 5; eq "g_z" 7 ]);
         ]
      |> List.map ~f:(fun (p, f) -> (Ident.Pvar p, f)))
  in
  let summary ?preds ?drop () =
    String.concat ~sep:"\n"
      (List.map
         (LLVMWitness.Cinvariant.lines_of_certificate (map ?preds ())
            (LLVMWitness.Certificate.Holds { invariants = invs ?drop (); transitions = Map.Poly.empty }))
         ~f:(function
           | LLVMWitness.Cinvariant.Thread_invariant { thread; loc = l, _; inv = Ok (vs, e); _ } ->
               sprintf "%d@%d %s%s" thread l
                 (String.concat ~sep:"," (List.map vs ~f:(fun (v : LLVMWitness.Cmap.var) -> v.name)))
                 (match e with Atom "false" -> " false" | _ -> "")
           | Thread_invariant { thread; loc = l, _; inv = Error why; _ } -> sprintf "%d@%d skipped: %s" thread l why
           | l -> LLVMWitness.Cinvariant.string_of_line l))
  in
  expect "thread invariants: the globals each site may read"
    (summary ())
    "0@10 x,z\n0@11 x\n0@12 x,z\n0@13 x,y,z\n1@20 x,y\n1@21 x,y\n1@22 x,y\n1@23 skipped: no tuple of the product stands there";
  expect "thread invariants: a tuple without an invariant"
    (summary ~drop:[ "S_b0i3_d_a0" ] ())
    "0@10 x,z\n0@11 x\n0@12 skipped: a tuple there has no invariant\n0@13 x,y,z\n1@20 x,y\n1@21 x,y\n1@22 x,y\n1@23 skipped: no tuple of the product stands there";
  (* a write by main after the child exists in some tuple: x is not readable
     in the child any more *)
  expect "thread invariants: an ancestor's write after the creation"
    (summary ~preds:("S_b0i1_b0i0_a0" :: preds) ~drop:[] ()
    |> String.split_lines
    |> List.filter ~f:(String.is_prefix ~prefix:"1@2")
    |> String.concat ~sep:"\n")
    "1@20 skipped: a tuple there has no invariant\n1@21 y\n1@22 y\n1@23 skipped: no tuple of the product stands there";
  (* main's write of x has no tuple (a left mover under the reduction, or a
     step inside the atomic region): nothing says it is made before the
     creation, so x is not readable in the child *)
  expect "thread invariants: an ancestor's write without a position"
    (summary ~preds:(List.filter preds ~f:(fun p -> not (String.equal p "S_b0i1_n_a0"))) ()
    |> String.split_lines
    |> List.filter ~f:(String.is_prefix ~prefix:"1@2")
    |> String.concat ~sep:"\n")
    "1@20 y\n1@21 y\n1@22 y\n1@23 skipped: no tuple of the product stands there"

(* Points other than loop heads: a line located before the statement its
   block starts, a function's entry, and the cycle of a round through no
   loop statement. *)
let part7 () =
  let params = [ ("x1", int32 "i") ] in
  let at = point ~loc:None ~start:(7, 9) ~before:[ (6, 3) ] params in
  expect "at a statement"
    (line at (Formula.leq (var "x1") (num 100)))
    "(invariant (at 7 9 (before (6 3))) (function \"main\") (vars (i signed 32)) (or (<= i 100) (and (< i 0) \
     (<= (+ i 4294967296) 100))))";
  expect "an entry without a start"
    (line (point ~loc:None ~entry:true params) (Formula.mk_false ()))
    "(invariant (entry) (function \"main\") (vars) false)";
  let prev = LLVMWitness.Certificate.prev_name in
  expect "no transition away from a loop head"
    (LLVMWitness.Cinvariant.string_of_line
       (LLVMWitness.Cinvariant.of_transition LLVMWitness.Cmap.Int at
          (Formula.lt (var "x1") (var (prev "x1")))))
    "(skipped (at 7 9 (before (6 3))) (function \"main\") \"the IR gives no loop location\")";
  let mk pred ?loc ?start ?(entry = false) () =
    { LLVMWitness.Cmap.pred; func = "g"; loc; start; before = []; entry; params = [] }
  in
  let a = mk "W_g_1" ~start:(9, 5) () and e = mk "W_g_0" ~start:(7, 9) ~entry:true () in
  let h = mk "W_main_2" ~loc:(12, 3) () in
  let map = { LLVMWitness.Cmap.mode = Int; points = [ a; e; h ]; threads = []; globals = []; preds = [] } in
  let st pred = { LLVMWitness.Certificate.pred = Ident.Pvar pred; args = []; binds = []; parent = None } in
  let cycles stem round =
    String.concat ~sep:" | "
      (List.map ~f:LLVMWitness.Cinvariant.string_of_line
         (LLVMWitness.Cinvariant.of_cycles map (List.map ~f:st stem) (List.map ~f:st round)))
  in
  expect "a round through no loop statement"
    (cycles [ "W_main_0" ] [ "W_g_1"; "T_g_0"; "W_g_0"; "W_g_1" ])
    "(cycle (at 9 5 (before)) (function \"g\") (vars) true) | (cycle (at 7 9 (before)) (entry) (function \"g\") \
     (vars) true)";
  expect "a round through a loop statement keeps to it"
    (cycles [ "W_main_0" ] [ "W_g_1"; "W_main_2" ])
    "(cycle (loc 12 3) (function \"g\") (vars) true) | (round-loop (loc 12 3) (function \"g\"))";
  (* every stem visit of a loop head has its line, [true] without values;
     the round's loops follow the round's cycle lines *)
  let params = [ ("x1", int32 "i") ] in
  let hd = { LLVMWitness.Cmap.pred = "W_main_1"; func = "main"; loc = Some (3, 3); start = None; before = []; entry = false; params }
  and inner = { LLVMWitness.Cmap.pred = "W_main_2"; func = "main"; loc = Some (5, 5); start = None; before = []; entry = false; params = [] } in
  let map = { LLVMWitness.Cmap.mode = Int; points = [ hd; inner ]; threads = []; globals = []; preds = [] } in
  let sv pred v =
    { LLVMWitness.Certificate.pred = Ident.Pvar pred; args = (match v with Some n -> [ (Ident.Tvar "x1", num n) ] | None -> []); binds = []; parent = None }
  in
  expect "a lasso: valueless stem visits and the round's loops"
    (String.concat ~sep:" | "
       (List.map ~f:LLVMWitness.Cinvariant.string_of_line
          (LLVMWitness.Cinvariant.of_cycles map
             [ sv "W_main_1" (Some 0); sv "W_main_2" None ]
             [ sv "W_main_1" (Some 1); sv "W_main_2" None ])))
    "(state (loc 3 3) (function \"main\") (vars (i signed 32)) (= i 0)) | (state (loc 5 5) (function \"main\") \
     (vars) true) | (cycle (loc 3 3) (function \"main\") (vars) true) | (round-loop (loc 3 3) (function \"main\")) \
     | (round-loop (loc 5 5) (function \"main\"))"

(* A termination loop head whose invariant has no conjunct over C variables
   but whose transition has one: the transition line alone, since a skipped
   line beside it would be read as a second line of the transition's kind
   and cost it; with no transition, the skipped line as before. *)
let part8 () =
  let p = point [ ("x1", int32 "i") ] in
  let map = { LLVMWitness.Cmap.mode = Int; points = [ p ]; threads = []; globals = []; preds = [] } in
  let inv = Formula.eq (var "g") (num 0) in
  let tr = Formula.geq (var (LLVMWitness.Certificate.prev_name "x1")) (var "x1") in
  let lines transitions =
    String.concat ~sep:"\n"
      (List.map ~f:LLVMWitness.Cinvariant.string_of_line
         (LLVMWitness.Cinvariant.lines_of_certificate map
            (LLVMWitness.Certificate.Holds
               { invariants = Map.Poly.singleton (Ident.Pvar "S_main_1") inv; transitions })))
  in
  expect "an unwritable invariant beside a transition"
    (lines (Map.Poly.singleton (Ident.Pvar "S_main_1") tr))
    "(transition (loc 5 3) (function \"main\") (vars (i signed 32)) (>= (prev i) i))";
  expect "an unwritable invariant alone"
    (lines Map.Poly.empty)
    "(skipped (loc 5 3) (function \"main\") \"no conjunct can be written over C variables: g holds no C variable\")"

let () =
  part1 ();
  part3 ();
  part4 ();
  part5 ();
  part6 ();
  part7 ();
  part8 ();
  (match Sys.get_argv () with [| _; config |] -> part2 config | _ -> eprintf "no config: part 2 not run\n%!");
  printf "DONE: %d of %d\n" !passed !total
