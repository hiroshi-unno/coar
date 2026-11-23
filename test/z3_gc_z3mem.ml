(* Does the Z3 memory trigger of the forced collection before a new Z3 context
 * ([z3.collections = By_z3_memory]) collect exactly when Z3's own estimate of
 * its allocated memory has grown past the threshold over the lowest reading
 * since the last forced collection, and does it bound the native memory that
 * dropped contexts hold while they wait for the collector?
 *
 * 1. The reading the rule rests on: Z3's estimate grows while contexts that
 *    were given terms are kept, and falls back after they are dropped and a
 *    full major collection finalises their handles.
 * 2. With a 40 MB threshold, 60 contexts (about 16 MB each in Z3's estimate)
 *    each given 0 to about 10 MB of terms
 *    and dropped: a context is collected for exactly when the reading taken
 *    just before it exceeds the rule's low-water mark by the threshold (steps
 *    within 1 MB of it are not judged), and the reading never exceeds the
 *    reading after the last forced collection by more than the threshold plus
 *    what one step allocates.  The first context under the rule takes the
 *    first reading and is not collected for.  A stage's every-2 override
 *    defers to the rule, the [Int.max_value] override collects nothing.
 * 3. Under the count rule of every context (the library's default) on the
 *    same work, the reading stays near the baseline: what the rule trades.
 *
 *   dune build test/z3_gc_z3mem.exe && ./_build/default/test/z3_gc_z3mem.exe *)
open Core
module Z3i = Z3Smt.Z3interface

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n%!" name)

let lease () = Z3i.lease_clean_instance ~arith:None None [ ("model", "false") ]

(* give a context about [n] thousand distinct integer terms, asserted, so that
   Z3 allocates in it *)
let fill (inst : Z3i.instance) n =
  if n > 0 then
    let ctx = inst.ctx in
    let xs =
      List.init (n * 1000) ~f:(fun j ->
          Z3.Arithmetic.Integer.mk_const_s ctx (sprintf "x%d" j))
    in
    Z3.Solver.add inst.solver
      [
        Z3.Arithmetic.mk_ge ctx
          (Z3.Arithmetic.mk_add ctx xs)
          (Z3.Arithmetic.Integer.mk_numeral_i ctx 0);
      ]

let forced mk =
  let before = Atomic.get Z3i.new_context_full_majors in
  let r = mk () in
  (Atomic.get Z3i.new_context_full_majors - before, r)

(* what a context costs in Z3's estimate, part by part (informational) *)
let () =
  let kb () = Int64.to_int_exn (Z3native.get_estimated_alloc_size ()) / 1024 in
  let k0 = kb () in
  let ctx = Z3.mk_context [ ("model", "false") ] in
  let k1 = kb () in
  let solver = Z3.Solver.mk_solver ctx None in
  let k2 = kb () in
  let goal = Z3.Goal.mk_goal ctx false false false in
  let k3 = kb () in
  Z3.Solver.add solver [ Z3.Boolean.mk_true ctx ];
  ignore (Z3.Solver.check solver []);
  let k4 = kb () in
  ignore (Sys.opaque_identity goal);
  printf
    "a context costs (KB): context %d, solver %d, goal %d, first check %d\n%!"
    (k1 - k0) (k2 - k1) (k3 - k2) (k4 - k3);
  List.iter
    [
      [];
      [ ("auto_config", "false") ];
      [ ("proof", "false"); ("model", "true") ];
    ]
    ~f:(fun cfg ->
      let a = kb () in
      let c = Z3.mk_context cfg in
      printf "  mk_context %s: %d KB\n%!"
        (String.concat ~sep:"," (List.map cfg ~f:(fun (k, v) -> k ^ "=" ^ v)))
        (kb () - a);
      ignore (Sys.opaque_identity c))

(* 1. the reading *)
let () =
  (* the process's first context, made before any rule is set *)
  ignore (lease ());
  Gc.full_major ();
  let base = Z3i.z3_alloc_mb () in
  check "the estimate can be read" (base >= 0);
  let kept =
    List.init 6 ~f:(fun _ ->
        Z3i.with_new_context_full_major_every Int.max_value lease)
  in
  List.iter kept ~f:(fun i -> fill i 20);
  let grown = Z3i.z3_alloc_mb () in
  printf "reading: baseline %d MB, six filled contexts kept %d MB" base grown;
  check "the estimate grows with kept contexts" (grown >= base + 6);
  ignore (Sys.opaque_identity kept);
  Gc.full_major ();
  let after = Z3i.z3_alloc_mb () in
  printf ", dropped and collected %d MB\n" after;
  check "dropped contexts are released by a full collection" (after <= base + 2)

(* 2. the rule *)
let () =
  (* a context with its solver is itself about 16 MB of Z3's estimate (Z3
     5.1), so the threshold spans a few contexts *)
  let t = 40 in
  Z3i.set_new_context_full_major_z3_mb (Some t);
  let n0, _ = forced lease in
  check "the first context under the rule is not collected for" (n0 = 0);
  check "it takes the first reading" (Atomic.get Z3i.z3_mb_since_full_major >= 0);
  let rng = Random.State.make [| 20261101 |] in
  let sizes = [| 0; 1; 2; 3; 5 |] in
  let judged = ref 0 and fired = ref 0 and skipped = ref 0 in
  let after_last = ref (Z3i.z3_alloc_mb ()) in
  let max_over = ref 0 and max_step = ref 0 in
  for step = 1 to 60 do
    let low = Atomic.get Z3i.z3_mb_since_full_major in
    let now = Z3i.z3_alloc_mb () in
    max_over := Int.max !max_over (now - !after_last);
    let mk =
      if step % 5 = 0 then fun () ->
        Z3i.with_new_context_full_major_every 2 lease
      else lease
    in
    let n, inst = forced mk in
    if n = 1 then after_last := Z3i.z3_alloc_mb ();
    if abs (now - low - t) <= 1 then incr skipped
    else (
      incr judged;
      if n = 1 then incr fired;
      let expected = if now - low >= t then 1 else 0 in
      check
        (sprintf "step %d: reading %d, low %d, forced %d, expected %d" step now
           low n expected)
        (n = expected));
    if Option.is_some (Sys.getenv "TRACE") then
      printf "step %d now %d low %d forced %d\n%!" step now low n;
    let before = Z3i.z3_alloc_mb () in
    fill inst sizes.(Random.State.int rng (Array.length sizes));
    max_step := Int.max !max_step (Z3i.z3_alloc_mb () - before)
  done;
  printf
    "z3 memory rule at %d MB: %d steps judged, %d collected for, %d near the \
     threshold; largest excess over the reading after the last collection %d \
     MB, largest step %d MB\n"
    t !judged !fired !skipped !max_over !max_step;
  check "some steps collected and some not" (!fired > 0 && !fired < !judged);
  check "the waiting memory stays within the threshold plus one step"
    (!max_over < t + !max_step + 2);
  let n, _ =
    forced (fun () -> Z3i.with_new_context_full_major_every Int.max_value lease)
  in
  check "the Int.max_value override collects nothing" (n = 0);
  Z3i.set_new_context_full_major_z3_mb None

(* 3. the count rule on the same work, for comparison *)
let () =
  Z3i.set_new_context_full_major_every 1;
  Gc.full_major ();
  let base = Z3i.z3_alloc_mb () in
  let peak = ref base in
  for _ = 1 to 20 do
    peak := Int.max !peak (Z3i.z3_alloc_mb ());
    let n, inst = forced lease in
    check "every 1 collects before each context" (n = 1);
    fill inst 3
  done;
  printf "count rule of every context: baseline %d MB, peak reading %d MB\n"
    base !peak;
  printf "z3_gc_z3mem: %d checks, %d failed: %s\n" !checks !failures
    (if !failures = 0 then "ok" else "FAILED");
  if !failures > 0 then exit 1
