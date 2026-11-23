(* Does [LogicOld.set_bv_unsigned_linear_templates] keep its contract?

   With the switch on, a linear template over parameters some of which are
   bit-vectors reads each bit-vector by its unsigned integer value and is
   linear over the integers.  Checked here:
   (a) with the switch off, the template's numeric sort over a bit-vector-only
       parameter list is that bit-vector sort, and a mixed list's template
       wraps the unknown coefficient in [int_to_bv] (the default encoding,
       unchanged);
   (b) with it on, the numeric sort is [Int] for a mixed list, whose
       inequality and equality templates mention no [int_to_bv], and a
       bit-vector-only list keeps its bit-vector sort (the switch changes how a
       word enters an integer-sorted template, never a template's sort: over the
       integers, a ranking template of a bit-vector transition system whose
       guards compare words signedly was no longer found);
   (c) with it on, at random coefficients and random parameter values
       (64-bit words across the whole unsigned range, the top half included,
       and 8-bit ones), the inequality template evaluates to
       [c0 + sum ci * v(xi) >= 0] and the equality template to
       [c0 + sum ci * v(xi) = 0], where [v] of a word is its unsigned value;
   (d) a template instantiated at ground words simplifies to a formula over
       the coefficients alone, with no bit-vector operator left.

   Build and run with
     dune build test/bv_unsigned_linear.exe && ./_build/default/test/bv_unsigned_linear.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let w64 = T_bv.SBV (Some 64)
let w8 = T_bv.SBV (Some 8)

let params =
  [
    (Term.mk_var (Ident.Tvar "w") w64, w64);
    (Term.mk_var (Ident.Tvar "n") T_int.SInt, T_int.SInt);
    (Term.mk_var (Ident.Tvar "c") w8, w8);
  ]

let bv_only = List.filter params ~f:(fun (_, s) -> Term.is_bv_sort s)

let mentions_int_to_bv phi =
  Set.exists (Formula.funsyms_of phi) ~f:(function
    | T_irb.IntToBV _ -> true
    | _ -> false)

let mentions_bv_op phi =
  Set.exists (Formula.funsyms_of phi) ~f:(function
    | T_irb.IntToBV _ | T_irb.BVToInt _ -> true
    | T_bv.BVMul _ | T_bv.BVAdd _ | T_bv.BVNeg _ -> true
    | _ -> false)

let rand_z bits =
  (* a uniformly random unsigned value of [bits] bits, built from bytes *)
  let rec go acc k =
    if k <= 0 then acc
    else
      let b = min 8 k in
      let byte = Z.of_int (Random.int (Int.shift_left 1 b)) in
      go Z.(shift_left acc b + byte) (k - b)
  in
  go Z.zero bits

let value_of (t, s) =
  match s with
  | T_bv.SBV (Some bits) ->
      let z = rand_z bits in
      let z = if Random.int 4 = 0 then Z.(pred (shift_left one bits)) else z in
      (t, T_bv.mk_bvnum ~size:(Some bits) z, z)
  | _ ->
      let z = Z.of_int (Random.int 2001 - 1000) in
      (t, T_int.mk_int z, z)

let eval_bool phi =
  let phi = Evaluator.simplify phi in
  if Formula.is_true phi then Some true
  else if Formula.is_false phi then Some false
  else None

let instance_check ~eq ~round =
  let _, cl, phi =
    if eq then T_irb.eq_of T_int.SInt params
    else T_irb.ineq_of T_int.SInt params
  in
  let coeffs, const = List.hd_exn cl in
  let cvals = List.map coeffs ~f:(fun _ -> Z.of_int (Random.int 7 - 3)) in
  let c0 = Z.of_int (Random.int 2001 - 1000) in
  let pvals = List.map params ~f:value_of in
  let sub =
    Map.Poly.of_alist_exn
    @@ (fst (fst (Term.let_var const)), T_int.mk_int c0)
       :: List.map2_exn coeffs cvals ~f:(fun c z ->
           (fst (fst (Term.let_var c)), T_int.mk_int z))
    @ List.map pvals ~f:(fun (t, lit, _) -> (fst (fst (Term.let_var t)), lit))
  in
  let expect =
    let sum =
      List.fold2_exn cvals pvals ~init:c0 ~f:(fun acc c (_, _, z) ->
          Z.(acc + (c * z)))
    in
    if eq then Z.equal sum Z.zero else Z.geq sum Z.zero
  in
  let got = eval_bool (Formula.subst sub phi) in
  check
    (sprintf "%s template, round %d: evaluates to %b (got %s)"
       (if eq then "equality" else "inequality")
       round expect
       (match got with Some b -> Bool.to_string b | None -> "undecided"))
    (match got with Some b -> Bool.equal b expect | None -> false);
  (* (d): the words alone made ground leave a formula over the coefficients *)
  let sub_words =
    Map.Poly.of_alist_exn
    @@ List.map pvals ~f:(fun (t, lit, _) -> (fst (fst (Term.let_var t)), lit))
  in
  let ground = Evaluator.simplify (Formula.subst sub_words phi) in
  check
    (sprintf "round %d: ground words leave no bit-vector operator: %s" round
       (Formula.str_of ground))
    (not (mentions_bv_op ground))

let () =
  Random.init 20261003;
  (* (a) off, pinned explicitly: the process-wide switch starts off, and the
     solver configuration (which turns it on by default) is not read here *)
  set_bv_unsigned_linear_templates false;
  Z3Smt.Z3interface.set_bv_reading_comparisons false;
  check "fallback: unsigned-template policy is off"
    (not (bv_unsigned_linear_templates_enabled ()));
  check "fallback: reading-comparison policy is off"
    (not (Z3Smt.Z3interface.bv_reading_comparisons_enabled ()));
  check "fallback: settled-BV evaluation policy is off"
    (not (Evaluator.skip_settled_bv_eval_on ()));
  Evaluator.with_skip_settled_bv_eval true (fun () ->
      check "scope: settled-BV evaluation policy is on"
        (Evaluator.skip_settled_bv_eval_on ());
      check "child: settled-BV evaluation policy is inherited"
        (Domain.join
           (Domain.spawn (fun () -> Evaluator.skip_settled_bv_eval_on ())));
      check "child: settled-BV replacement does not change its parent"
        (let child =
           Domain.spawn (fun () ->
               Evaluator.with_skip_settled_bv_eval false (fun () ->
                   not (Evaluator.skip_settled_bv_eval_on ())))
         in
         Domain.join child && Evaluator.skip_settled_bv_eval_on ()));
  check "restored: settled-BV evaluation policy is off"
    (not (Evaluator.skip_settled_bv_eval_on ()));
  (try
     Evaluator.with_skip_settled_bv_eval true (fun () -> raise Exit)
   with Exit -> () | exn -> raise exn);
  check "exception: settled-BV evaluation policy is restored"
    (not (Evaluator.skip_settled_bv_eval_on ()));
  Atomic.set Z3Smt.Z3interface.direct_context_collect false;
  check "fallback: direct-context collection policy is off"
    (not (Z3Smt.Z3interface.direct_context_collect_on ()));
  Z3Smt.Z3interface.with_direct_context_collect true (fun () ->
      check "scope: direct-context collection policy is on"
        (Z3Smt.Z3interface.direct_context_collect_on ());
      check "child: direct-context collection policy is inherited"
        (Domain.join
           (Domain.spawn (fun () ->
                Z3Smt.Z3interface.direct_context_collect_on ())));
      check "child: direct-context replacement does not change its parent"
        (let child =
           Domain.spawn (fun () ->
               Z3Smt.Z3interface.with_direct_context_collect false (fun () ->
                   not (Z3Smt.Z3interface.direct_context_collect_on ())))
         in
         Domain.join child
         && Z3Smt.Z3interface.direct_context_collect_on ()));
  check "restored: direct-context collection policy is off"
    (not (Z3Smt.Z3interface.direct_context_collect_on ()));
  (try
     Z3Smt.Z3interface.with_direct_context_collect true (fun () -> raise Exit)
   with Exit -> () | exn -> raise exn);
  check "exception: direct-context collection policy is restored"
    (not (Z3Smt.Z3interface.direct_context_collect_on ()));
  with_bv_unsigned_linear_templates true (fun () ->
      Z3Smt.Z3interface.with_bv_reading_comparisons true (fun () ->
          check "scope: unsigned-template policy is on"
            (bv_unsigned_linear_templates_enabled ());
          check "scope: reading-comparison policy is on"
            (Z3Smt.Z3interface.bv_reading_comparisons_enabled ());
          check "child: complete BV policy is inherited"
            (Domain.join
               (Domain.spawn (fun () ->
                    bv_unsigned_linear_templates_enabled ()
                    && Z3Smt.Z3interface.bv_reading_comparisons_enabled ())));
          check "child: replacement does not change its parent"
            (let child =
               Domain.spawn (fun () ->
                   with_bv_unsigned_linear_templates false (fun () ->
                       Z3Smt.Z3interface.with_bv_reading_comparisons false
                         (fun () ->
                           (not (bv_unsigned_linear_templates_enabled ()))
                           && not
                                (Z3Smt.Z3interface
                                 .bv_reading_comparisons_enabled ()))))
             in
             Domain.join child
             && bv_unsigned_linear_templates_enabled ()
             && Z3Smt.Z3interface.bv_reading_comparisons_enabled ())));
  check "restored: unsigned-template policy is off"
    (not (bv_unsigned_linear_templates_enabled ()));
  check "restored: reading-comparison policy is off"
    (not (Z3Smt.Z3interface.bv_reading_comparisons_enabled ()));
  (try
     with_bv_unsigned_linear_templates true (fun () ->
         Z3Smt.Z3interface.with_bv_reading_comparisons true (fun () ->
             raise Exit))
   with Exit -> () | exn -> raise exn);
  check "exception: unsigned-template policy is restored"
    (not (bv_unsigned_linear_templates_enabled ()));
  check "exception: reading-comparison policy is restored"
    (not (Z3Smt.Z3interface.bv_reading_comparisons_enabled ()));
  check "off: bit-vector-only list has a bit-vector numeric sort"
    (Term.is_bv_sort (T_irb.num_sort_of bv_only));
  (let _, _, phi = T_irb.ineq_of (T_irb.num_sort_of params) params in
   check "off: the mixed template wraps a coefficient in int_to_bv"
     (mentions_int_to_bv phi));
  (* (b) *)
  set_bv_unsigned_linear_templates true;
  check "on: bit-vector-only list keeps a bit-vector numeric sort"
    (Term.is_bv_sort (T_irb.num_sort_of bv_only));
  check "on: mixed list has numeric sort Int"
    (Stdlib.( = ) (T_irb.num_sort_of params) T_int.SInt);
  List.iter [ false; true ] ~f:(fun eq ->
      let _, _, phi =
        if eq then T_irb.eq_of T_int.SInt params
        else T_irb.ineq_of T_int.SInt params
      in
      check
        (sprintf "on: %s template mentions no int_to_bv"
           (if eq then "equality" else "inequality"))
        (not (mentions_int_to_bv phi)));
  (* (c), (d) *)
  for round = 1 to 200 do
    instance_check ~eq:false ~round;
    instance_check ~eq:true ~round
  done;
  printf "bv_unsigned_linear: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
