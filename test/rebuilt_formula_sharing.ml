(* Does [preprocessor.sharing.formulas = Rebuilt_formulas] leave every output as
 * it was, with the same fresh-name draws, and keep the sharing?
 *
 * The switch sets five memos keyed by node address: term images in both
 * directions of the term conversions (with [share_term_conversion]), the
 * simplifier's ([Evaluator.with_shared_simplify]), the normaliser's
 * ([Normalizer.with_shared_normalize]) and [remove_unused_params]'s free
 * variables.  Each part runs the old path (switches off) and the new one
 * (switches on, scopes open) from the same fresh-name counters, and checks
 *   - the outputs are equal under [Stdlib.compare] (bound names included),
 *   - the counters end at the same values (the same draws),
 *   - the new outputs have no more physically distinct heap blocks
 *     ([Common.DagCensus.count]) than the old, and fewer on enough inputs.
 *
 * Inputs: random sets of clauses made as the elimination's clausal form
 * makes them (large pure conjuncts shared physically), random formulas with
 * negations, implications, quantifiers and lets, atoms that share a large
 * term physically (the shape the formula-only conversion memo missed), and
 * in the higher-order direction applied lambdas whose body binds, so that
 * the conversion substitutes and draws names.  With FILE ... arguments
 * (SMT-LIB CHC/pfwCSP inputs), each file is also read and put through
 * [PCSP.Problem.normalize], [remove_unused_params] and an identity
 * [map_raw_old_exn], old path against new.  Run from the repository root.
 *
 *   dune build test/rebuilt_formula_sharing.exe && \
 *     ./_build/default/test/rebuilt_formula_sharing.exe [FILE ...] *)

open Core
open Ast
open Ast.LogicOld

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z"; "w" |]
let pick a = a.(Random.int (Array.length a))

let exi_old =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Sort.mk_arrow int_s T_bool.SBool);
      (Ident.Tvar "Q", Sort.mk_arrow int_s T_bool.SBool);
    ]

let exi_new = Logic.of_old_sort_env_map exi_old

let papp p args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args)

(* a large term, built once per set and used in several atoms *)
let big_term () =
  List.fold (List.init 20 ~f:Fn.id) ~init:(v (pick vars)) ~f:(fun acc j ->
      if j % 3 = 0 then T_int.mk_mul acc (v vars.(j mod 4))
      else T_int.mk_add acc (num j))

let unknown_lit bt =
  let arg = if Random.int 3 = 0 then bt else v (pick vars) in
  let a = papp (if Random.bool () then "P" else "Q") [ arg ] in
  if Random.bool () then a else Formula.mk_neg a

let rec pure bt depth =
  match Random.int (if depth > 2 then 5 else 9) with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 4))
  | 1 -> Formula.mk_neg (Formula.eq (v (pick vars)) (num (Random.int 4)))
  | 2 -> Formula.leq bt (num (Random.int 9))
  | 3 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 4 -> Formula.eq bt (v (pick vars))
  | 5 -> Formula.mk_or (pure bt (depth + 1)) (pure bt (depth + 1))
  | 6 ->
      Formula.forall
        [ (Ident.Tvar "b", int_s) ]
        (Formula.mk_imply (Formula.leq (v "b") bt) (pure bt (depth + 1)))
  | 7 ->
      Formula.mk_neg
        (Formula.mk_and (pure bt (depth + 1)) (pure bt (depth + 1)))
  | _ -> Formula.mk_and (pure bt (depth + 1)) (pure bt (depth + 1))

let product_clauses () =
  let bt = big_term () in
  let shared = Array.init 4 ~f:(fun _ -> pure bt 0) in
  let conj () =
    Formula.and_of
      (List.init (1 + Random.int 3) ~f:(fun _ -> shared.(Random.int 4))
      @ List.init (1 + Random.int 2) ~f:(fun _ -> unknown_lit bt))
  in
  let phi = Formula.or_of (List.init (2 + Random.int 3) ~f:(fun _ -> conj ())) in
  Formula.cnf_of exi_old (Formula.nnf_of phi)
  |> Set.to_list
  |> List.map ~f:(fun (ps, ns, pure) ->
      Formula.or_of
        ((pure :: List.map (Set.to_list ps) ~f:Formula.mk_atom)
        @ List.map (Set.to_list ns) ~f:(fun a ->
            Formula.mk_neg (Formula.mk_atom a))))

let random_formulas () =
  let bt = big_term () in
  let shared = pure bt 0 in
  List.init 6 ~f:(fun _ ->
      match Random.int 5 with
      | 0 -> Formula.mk_imply shared (unknown_lit bt)
      | 1 -> Formula.mk_or (pure bt 0) (Formula.mk_and (unknown_lit bt) shared)
      | 2 ->
          Formula.mk_let_formula (Ident.Tvar "l") int_s bt
            (Formula.mk_or (Formula.leq (v "l") (v "x")) (unknown_lit bt))
      | 3 -> Formula.mk_neg (Formula.mk_and shared (unknown_lit bt))
      | _ -> Formula.mk_iff shared (Formula.leq bt (v "y")))

let senv_of phi =
  Map.Poly.of_alist_exn
    (List.filter_map (Array.to_list vars) ~f:(fun x ->
         if Set.mem (Formula.tvs_of phi) (Ident.Tvar x) then
           Some (Ident.Tvar x, int_s)
         else None))

let counters =
  Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)
let get_counters () = List.map counters ~f:Atomic.get

let switches =
  [
    Logic.ExtTerm.share_term_conversion;
    Logic.ExtTerm.share_term_conversion_terms;
    Evaluator.share_simplify;
    Normalizer.share_normalize;
    PCSP.Problem.share_unused_params_fvs;
  ]

let set_switches b = List.iter switches ~f:(fun s -> Atomic.set s b)

(* [f] on the old path and on the new one, each from counters at 0: the two
   results and the two counter vectors *)
let both ~scoped f =
  reset_counters ();
  let old = f () in
  let old_c = get_counters () in
  set_switches true;
  let nw =
    Exn.protect
      ~f:(fun () ->
        reset_counters ();
        let r = if scoped then Logic.ExtTerm.with_shared_term_conversion (fun () ->
            Normalizer.with_shared_normalize (fun () ->
                Evaluator.with_shared_simplify f)) else f () in
        (r, get_counters ()))
      ~finally:(fun () -> set_switches false)
  in
  (old, old_c, fst nw, snd nw)

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let same a b = Stdlib.compare a b = 0
let phys x = fst (Common.DagCensus.count x)

(* one comparison: equal outputs, equal draws, no more blocks; returns
   whether the new output has fewer blocks *)
let compare_part name ~scoped f =
  let old, oc, nw, nc = both ~scoped f in
  check (name ^ ": outputs equal") (same old nw);
  check (name ^ ": same draws") (List.equal Int.equal oc nc);
  let po = phys old and pn = phys nw in
  check (sprintf "%s: no more blocks (%d > %d)" name pn po) (pn <= po);
  pn < po

let random_part () =
  let total = 400 in
  let fewer = Array.create ~len:6 0 in
  let tally k b = if b then fewer.(k) <- fewer.(k) + 1 in
  for i = 1 to total do
    let phis = if i % 2 = 0 then product_clauses () else random_formulas () in
    let inputs = List.map phis ~f:(fun phi -> (senv_of phi, phi)) in
    let lbl s = sprintf "set %d %s" i s in
    (* the first-order to higher-order conversion *)
    tally 0
      (compare_part (lbl "of_old") ~scoped:true (fun () ->
           List.map inputs ~f:Logic.ExtTerm.of_old));
    (* back, each formula with an environment of its own (rebuilt, so
       physically distinct), and inside an applied lambda whose body binds *)
    (* the images as the new path makes them, sharing what the inputs share,
       so that the way back has sharing to keep *)
    let images =
      set_switches true;
      Exn.protect
        ~f:(fun () ->
          Logic.ExtTerm.with_shared_term_conversion (fun () ->
              List.map inputs ~f:Logic.ExtTerm.of_old))
        ~finally:(fun () -> set_switches false)
    in
    tally 1
      (compare_part (lbl "to_old") ~scoped:true (fun () ->
           List.map images ~f:(fun (uni, t) ->
               Logic.ExtTerm.to_old_fml exi_new (Map.Poly.map uni ~f:Fn.id) t)));
    let redex =
      match images with
      | (_, t) :: _ ->
          let body =
            Logic.Term.mk_bind Logic.Forall (Ident.Tvar "b") Logic.ExtTerm.SInt
              (Logic.BoolTerm.or_of
                 [ t; Logic.ExtTerm.leq_of (Logic.Term.mk_var (Ident.Tvar "b"))
                        (Logic.Term.mk_var (Ident.Tvar "x")) ])
          in
          Some
            (Logic.Term.mk_app
               (Logic.Term.mk_bind Logic.Lambda (Ident.Tvar "x")
                  Logic.ExtTerm.SInt body)
               (Logic.Term.mk_var (Ident.Tvar "y")))
      | [] -> None
    in
    Option.iter redex ~f:(fun r ->
        let uni =
          Map.Poly.of_alist_exn
            (List.map (Array.to_list vars) ~f:(fun x ->
                 (Ident.Tvar x, Logic.ExtTerm.SInt)))
        in
        let phi = Logic.BoolTerm.or_of [ r; r ] in
        ignore
          (compare_part (lbl "to_old redex") ~scoped:true (fun () ->
               [ Logic.ExtTerm.to_old_fml exi_new uni phi;
                 Logic.ExtTerm.to_old_fml exi_new uni r ])));
    (* the simplifier and the normaliser, over the whole set at once *)
    tally 2
      (compare_part (lbl "simplify") ~scoped:true (fun () ->
           List.map phis ~f:Evaluator.simplify));
    tally 3
      (compare_part (lbl "simplify_neg") ~scoped:true (fun () ->
           List.map phis ~f:(fun phi -> Evaluator.simplify_neg phi)));
    tally 4
      (compare_part (lbl "normalize") ~scoped:true (fun () ->
           List.map phis ~f:Normalizer.normalize));
    (* free variables, read once per node: the same sets *)
    let fv = Logic.Term.fvs_of_shared () in
    List.iter images ~f:(fun (_, t) ->
        check (lbl "fvs_of_shared")
          (Set.equal (fv t) (Logic.Term.fvs_of t)));
    (* whole problems: normalise and drop unused parameters *)
    let make () =
      PCSP.Problem.of_old_formulas ~params:(PCSP.Params.make exi_new)
        (Set.Poly.of_list inputs)
    in
    tally 5
      (compare_part (lbl "problem") ~scoped:false (fun () ->
           let p = PCSP.Problem.remove_unused_params
               (PCSP.Problem.normalize (make ())) in
           ( Set.to_list (PCSP.Problem.formulas_of p),
             Map.Poly.keys (PCSP.Problem.senv_of p) )))
  done;
  printf
    "random: %d sets; fewer blocks on the new path: of_old %d, to_old %d, \
     simplify %d, simplify_neg %d, normalize %d, problem %d\n"
    total fewer.(0) fewer.(1) fewer.(2) fewer.(3) fewer.(4) fewer.(5);
  (* the memos must act: each of the conversions, the simplifier and the
     normaliser shares on a good part of the sets *)
  Array.iteri fewer ~f:(fun k n ->
      if k <> 3 && k <> 5 then
        check (sprintf "random: part %d shared on too few sets (%d)" k n)
          (n >= total / 4))

let file_part file =
  let read () =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  match Or_error.try_with (fun () -> read ()) with
  | Error _ -> printf "%s: not read, skipped\n" file
  | Ok _ ->
      let f () =
        let p = read () in
        let p = PCSP.Problem.remove_unused_params (PCSP.Problem.normalize p) in
        let p = PCSP.Problem.map_raw_old_exn p ~f:Fn.id in
        Set.to_list (PCSP.Problem.formulas_of p)
      in
      let old, oc, nw, nc = both ~scoped:false f in
      let po = phys old and pn = phys nw in
      check (file ^ ": outputs equal") (same old nw);
      check (file ^ ": same draws") (List.equal Int.equal oc nc);
      check (sprintf "%s: no more blocks (%d > %d)" file pn po) (pn <= po);
      printf "%s: %d formulas, blocks old %d new %d\n" file (List.length old) po pn

let () =
  Random.init 20261009;
  random_part ();
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:file_part;
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
