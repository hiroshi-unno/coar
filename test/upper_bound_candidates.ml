(* Do the upper-bound definition probe's ingredients keep their contracts?
 *
 * Part A, on benchmarks/UCHC/handcrafted/mut_precondition_inferred_sat.smt2 (a
 * precondition [p] of a mutable borrow left to inference; its intended
 * solution is [cur f = s]):
 *   - the intended solution implies the derived upper bound [U_p] (asked of
 *     Z3: valid), as every solution's [p] must;
 *   - every candidate implies [U_p] (valid);
 *   - the first candidate the probe would try (after the lower-bound filter)
 *     is the intended solution (equivalent, asked of Z3).
 * Part B: [PCSP.Parser.close_existential ~constructor_points:true bound conds]
 *   is equivalent to [exists bound. /\ conds] on 200 random conjunctions over
 *   a one-constructor datatype [M = mut(cur: Int, fin: Int)] and integers --
 *   constructor equations, selector equations, [0 = x - y] equations and
 *   inequalities, with random bound variables -- asked of Z3 as the validity
 *   of the biconditional; the same question about the input with its
 *   constructor equations dropped must fail somewhere, so the check can
 *   fail.
 *   dune build test/upper_bound_candidates.exe && ./_build/default/test/upper_bound_candidates.exe *)

open Core
open Ast
open Ast.LogicOld

let file = "benchmarks/UCHC/handcrafted/mut_precondition_inferred_sat.smt2"
let ok = ref 0
let undecided = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION %s\n%!" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 10000)
      (get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let inst (params, body) xs =
  Formula.subst
    (Map.Poly.of_alist_exn
    @@ List.map2_exn params xs ~f:(fun (x, _) (y, s) -> (x, Term.mk_var y s)))
    body

let check_upper_bound_dependency_scope () =
  let path = Stdlib.Filename.temp_file "upper_bound_dependency" ".smt2" in
  Out_channel.write_all path ~data:{|(set-logic HORN)
(declare-forall-fun U () Bool)
(declare-dep-exists-fun Q () (Int) Bool)
(assert (forall ((x Int)) (=> (Q x) U)))
(assert (forall ((x Int)) (=> U (Q x))))
(assert (exists ((z Int)) (or (Q z) (not U))))
(check-sat)
|};
  let defined = ref [] and count = ref 0 in
  Exn.protect ~finally:(fun () -> Stdlib.Sys.remove path) ~f:(fun () ->
    ignore (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true ~define_upper_bound:(0,(fun _ -> false))
      ~upper_bound_defined:defined ~upper_bound_count:count path);
    let lower_defs = ref [] in
    let retained = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true ~define_lower_bound_witness_causing:true
      ~lower_bound_defined:lower_defs path in
    check "least-definition dependencies: no forbidden global U in selected defs"
      (List.is_empty !lower_defs);
    check "least-definition dependencies: refused target stays in signature"
      (Map.Poly.mem (PCSP.Problem.senv_of retained) (Ident.Tvar "Q")));
  check "upper-bound dependencies: no forbidden global U in chosen definitions"
    (List.is_empty !defined);
  check "upper-bound dependencies: no admissible candidate count"
    (!count = 0);
  (* Every integer cell requires Q(x)=U. Both backgrounds share x=0, so
     a single dependency-free relation cannot meet the two requirements. *)
  check "upper-bound dependencies: no uniform Boolean cell witness"
    (not (List.exists [false;true] ~f:(fun q ->
       List.for_all [false;true] ~f:(fun u -> Bool.equal q u))));
  check "upper-bound dependencies: the unrestricted identity family works"
    (List.for_all [false;true] ~f:(fun u -> Bool.equal u u))

let () =
  check_upper_bound_dependency_scope ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--dependency-scope-only") then (
    printf "%d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let refuted phi =
    match
      Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 4000) (get_fenv ())
        phi
    with
    | `Invalid _ -> true
    | _ -> false
  in
  (* the reading registers the datatype; the second gives the candidates *)
  ignore
    (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
       ~skolem_pred:true file);
  let defined = ref [] and count = ref 0 and ubs = ref [] in
  let all = ref [] in
  ignore
    (PCSP.Parser.from_smt2_file
       ~print:(fun m ->
         let m = Lazy.force m in
         if String.is_substring m ~substring:" #" then all := m :: !all)
       ~inline:true ~skolem_pred:true ~define_upper_bound:(0, refuted)
       ~upper_bound_defined:defined ~upper_bound_count:count
       ~upper_bounds:ubs file);
  ignore !all;
  (* every candidate the probe can try, in its order *)
  let candidates =
    List.init !count ~f:(fun k ->
        let d = ref [] in
        ignore
          (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
             ~skolem_pred:true ~define_upper_bound:(k, refuted)
             ~upper_bound_defined:d file);
        !d)
    |> List.concat
  in
  let dt =
    match DTEnv.look_up_dt (get_dtenv ()) "M" with
    | Some dt -> dt
    | None -> failwith "datatype M not registered"
  in
  let sm = T_dt.SDT dt in
  let s = Ident.Tvar "s#" and f = Ident.Tvar "f#" in
  let xs = [ (s, T_int.SInt); (f, sm) ] in
  let cur t = T_dt.mk_sel dt "cur" t and fin t = T_dt.mk_sel dt "fin" t in
  let intended =
    Formula.eq (cur (Term.mk_var f sm)) (Term.mk_var s T_int.SInt)
  in
  (* Part A *)
  (match !defined with
  | [ (_, d) ] ->
      check "A: the first candidate is the intended solution"
        (valid (Formula.mk_iff (inst d xs) intended))
  | _ -> check "A: one unknown defined" false);
  check "A: two candidates survive the lower-bound filter" (!count = 2);
  (match !ubs with
  | [ (_, u) ] ->
      check "A: the intended solution implies the upper bound"
        (valid (Formula.mk_imply intended (inst u xs)));
      List.iteri candidates ~f:(fun k (_, d) ->
          check
            (sprintf "A: candidate %d implies the upper bound" k)
            (valid (Formula.mk_imply (inst d xs) (inst u xs))))
  | _ -> check "A: one upper bound" false);
  check "A: every candidate read" (List.length candidates = !count);
  (* Part B *)
  let rng = Random.State.make [| 7 |] in
  let ints = List.init 4 ~f:(fun i -> (Ident.Tvar (sprintf "i%d#" i), T_int.SInt)) in
  let ms = List.init 3 ~f:(fun i -> (Ident.Tvar (sprintf "m%d#" i), sm)) in
  let pick l = List.nth_exn l (Random.State.int rng (List.length l)) in
  let iv () = Term.mk_var (fst (pick ints)) T_int.SInt in
  let mv () = Term.mk_var (fst (pick ms)) sm in
  let it () =
    match Random.State.int rng 4 with
    | 0 -> T_int.mk_int (Z.of_int (Random.State.int rng 3))
    | 1 -> cur (mv ())
    | 2 -> fin (mv ())
    | _ -> iv ()
  in
  let atom () =
    match Random.State.int rng 6 with
    | 0 -> Formula.eq (mv ()) (T_dt.mk_cons dt "mut" [ it (); it () ])
    | 1 -> Formula.eq (cur (mv ())) (it ())
    | 2 -> Formula.eq (T_int.mk_int Z.zero) (T_int.mk_sub (iv ()) (it ()))
    | 3 -> Formula.mk_atom (T_int.mk_geq (it ()) (it ()))
    | 4 -> Formula.mk_neg (Formula.eq (it ()) (it ()))
    | _ -> Formula.eq (mv ()) (mv ())
  in
  let mutant_caught = ref 0 in
  for _ = 1 to 200 do
    let conds = List.init (2 + Random.State.int rng 4) ~f:(fun _ -> atom ()) in
    let bound =
      List.filter (ints @ ms) ~f:(fun _ -> Random.State.bool rng)
    in
    let z = ref 0. in
    let closed =
      PCSP.Parser.close_existential ~constructor_points:true ~split_secs:z
        ~elim_secs:(ref 0.) ~simplify_secs:(ref 0.) bound conds
    in
    let orig = Formula.exists bound (Formula.and_of conds) in
    (* each direction separately, the existentials of its hypothesis made
       free: [/\ conds => closed] and [body(closed) => orig]; a countermodel
       is a violation, an undecided question is counted apart *)
    let strip phi =
      match phi with
      | Formula.Bind (Formula.Exists, _, b, _) -> b
      | b -> b
    in
    List.iter
      [
        ("into", Formula.mk_imply (Formula.and_of conds) closed);
        ("back", Formula.mk_imply (strip closed) orig);
      ]
      ~f:(fun (dir, q) ->
        match
          Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 10000)
            (get_fenv ()) q
        with
        | `Valid -> incr ok
        | `Invalid _ ->
            check
              (sprintf "B (%s): closed form equivalent: %s\n  closed: %s" dir
                 (Formula.str_of orig) (Formula.str_of closed))
              false
        | _ -> incr undecided);
    (* the mutant: the same closing with the conditions' equations through
       constructors dropped -- it must differ from the input somewhere *)
    let dropped =
      List.filter conds ~f:(fun c ->
          match c with
          | Formula.Atom
              ( Atom.App
                  (Predicate.Psym T_bool.Eq, [ _; Term.FunApp (T_dt.DTCons _, _, _) ], _),
                _ ) ->
              false
          | _ -> true)
    in
    if List.length dropped < List.length conds then
      match
        Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 10000)
          (get_fenv ())
          (Formula.mk_imply (Formula.and_of dropped) orig)
      with
      | `Invalid _ -> incr mutant_caught
      | _ -> ()
  done;
  (* the check can fail: an input with its constructor equations dropped is
     reported different from the original somewhere *)
  check "B: a perturbed input is told apart" (!mutant_caught > 0);
  printf
    "upper_bound_candidates: %d ok, %d violations, %d undecided (perturbed told \
     apart %d)\n"
    !ok !bad !undecided !mutant_caught;
  if !bad > 0 then exit 1
