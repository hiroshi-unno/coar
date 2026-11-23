(* Do [preprocessor.elimination.speed.triv_fn_linear] and [preprocessor.sharing.let_passes]
 * leave every output as it was, with the same fresh-name draws?
 *
 * - [PCSP.Problem.triv_fn_linear]: [elim_triv_fn_predicate] reads each
 *   functional body atom's free variables once per clause instead of the
 *   others' for each atom.  Random problems over functional unknowns: one
 *   to six body atoms per clause, whose results are fresh, reused as
 *   another atom's input, read in the pure part or in an ordinary atom, or
 *   a non-variable term (large pure parts shared physically between
 *   clauses), with the term-conversion memo off and on: the output formulas
 *   and the unknowns kept are equal under [Stdlib.compare], and so are the
 *   fresh-name counters afterwards; the pass must drop some atoms and keep
 *   others with a variable result on enough problems.
 * - [LogicOld.share_let_passes]: [Formula.alpha_rename_let],
 *   [Formula.elim_let_with_unknowns] and [Normalizer.normalize_let] inside a
 *   scope of [LogicOld.with_shared_let_passes], against the same calls
 *   without it, on random formulas with formula and term lets (whose
 *   renaming draws names), binders, unknown applications inside let
 *   definitions and a shared subformula: equal outputs, equal draws, no more
 *   physically distinct blocks (asserted where neither side ran a minor
 *   collection, under an enlarged minor heap: a promoted node moves and its
 *   address-keyed memo entry misses), and fewer on enough inputs; and whole
 *   problems through [PCSP.Problem.normalize].
 * - With FILE ... arguments (SMT-LIB CHC/pfwCSP inputs), each file is read
 *   and put through [normalize] and [elim_triv_fn_predicate] with both
 *   switches off and on.
 *
 *   dune build test/triv_fn_let_share.exe && \
 *     ./_build/default/test/triv_fn_let_share.exe [FILE ...] *)

open Core
open Ast

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let same a b = Stdlib.compare a b = 0
let phys x = fst (Common.DagCensus.count x)

let counters =
  Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)
let get_counters () = List.map counters ~f:Atomic.get

(* [f] with [switch] off and on, each from counters at 0 *)
let both switch f =
  reset_counters ();
  let old = f () in
  let oc = get_counters () in
  Atomic.set switch true;
  let nw =
    Exn.protect
      ~f:(fun () ->
        reset_counters ();
        let r = f () in
        (r, get_counters ()))
      ~finally:(fun () -> Atomic.set switch false)
  in
  (old, oc, fst nw, snd nw)

(* ---------------------------------------------------------------------- *)
(* elim_triv_fn_predicate *)

let tv s = Ident.Tvar s
let ivar x = Logic.Term.mk_var (tv x)
let int_s = Logic.IntTerm.SInt
let ints = [| "a"; "b"; "c"; "d" |]
let pick a = a.(Random.int (Array.length a))

(* functional unknowns F, G : int -> int -> bool (input, result) and an
   ordinary unknown P : int -> bool *)
let fn_senv =
  Map.Poly.of_alist_exn
    [
      (tv "F", Logic.Sort.mk_fun [ int_s; int_s; Logic.BoolTerm.SBool ]);
      (tv "G", Logic.Sort.mk_fun [ int_s; int_s; Logic.BoolTerm.SBool ]);
      (tv "P", Logic.Sort.mk_fun [ int_s; Logic.BoolTerm.SBool ]);
    ]

let fn_params () =
  let kind_map =
    Map.Poly.of_alist_exn [ (tv "F", Kind.FN); (tv "G", Kind.FN); (tv "P", Kind.Ord) ]
  in
  PCSP.Params.make ~kind_map fn_senv

let big_pure () =
  List.fold (List.init 12 ~f:Fn.id)
    ~init:(Logic.ExtTerm.leq_of (ivar "a") (ivar "b"))
    ~f:(fun acc j ->
      let lit =
        match j % 3 with
        | 0 -> Logic.ExtTerm.leq_of (ivar (pick ints)) (Logic.ExtTerm.mk_int (Z.of_int j))
        | 1 -> Logic.ExtTerm.geq_of (ivar (pick ints)) (ivar (pick ints))
        | _ -> Logic.BoolTerm.neg_of (Logic.ExtTerm.leq_of (ivar "c") (ivar "d"))
      in
      if j % 2 = 0 then Logic.BoolTerm.or_of [ acc; lit ]
      else Logic.BoolTerm.and_of [ acc; lit ])

let fn_problem () =
  let shared = big_pure () in
  let res () =
    (* a fresh result, one also read elsewhere, or a non-variable term *)
    match Random.int 4 with
    | 0 -> ivar (pick [| "y"; "w" |])
    | 1 -> ivar "z"
    | 2 -> ivar (pick ints)
    | _ -> Logic.IntTerm.mk_add () |> fun f -> Logic.Term.mk_apps f [ ivar "a"; ivar "b" ]
  in
  let input () =
    if Random.int 3 = 0 then ivar (pick [| "y"; "z"; "w" |]) else ivar (pick ints)
  in
  let atom f = Logic.Term.mk_var_app (tv f) [ input (); res () ] in
  let clause () =
    let body =
      List.init (1 + Random.int 6) ~f:(fun _ ->
          Logic.BoolTerm.neg_of (atom (if Random.bool () then "F" else "G")))
    in
    let extra =
      match Random.int 4 with
      | 0 -> [ Logic.ExtTerm.leq_of (ivar "y") (ivar "a") ]
      | 1 -> [ Logic.Term.mk_var_app (tv "P") [ ivar "z" ] ]
      | 2 -> [ Logic.BoolTerm.neg_of (Logic.Term.mk_var_app (tv "P") [ ivar "a" ]) ]
      | _ -> []
    in
    let pure = if Random.bool () then shared else big_pure () in
    let uni =
      Map.Poly.of_alist_exn
        (List.map [ "a"; "b"; "c"; "d"; "w"; "y"; "z" ] ~f:(fun x -> (tv x, int_s)))
    in
    (uni, Logic.BoolTerm.or_of ((pure :: body) @ extra))
  in
  PCSP.Problem.of_formulas ~params:(fn_params ())
    (Set.Poly.of_list (List.init (2 + Random.int 5) ~f:(fun _ -> clause ())))

let fn_output p =
  let p = PCSP.Problem.elim_triv_fn_predicate p in
  ( Set.to_list (PCSP.Problem.formulas_of p),
    Map.Poly.keys (PCSP.Problem.senv_of p) )

let fn_part () =
  let total = 400 in
  let changed = ref 0 in
  for i = 1 to total do
    let conv = i % 2 = 0 in
    let p = fn_problem () in
    let run () =
      if conv then (
        Atomic.set Logic.ExtTerm.share_term_conversion true;
        Exn.protect
          ~f:(fun () -> fn_output p)
          ~finally:(fun () ->
            Atomic.set Logic.ExtTerm.share_term_conversion false))
      else fn_output p
    in
    let old, oc, nw, nc = both PCSP.Problem.triv_fn_linear run in
    check (sprintf "fn %d: outputs equal" i) (same old nw);
    check (sprintf "fn %d: same draws" i) (List.equal Int.equal oc nc);
    (* atoms of F and G applied before and after: the pass dropped some and
       kept some *)
    let fn_apps fs =
      List.sum (module Int) fs ~f:(fun (_, phi) ->
          List.length
            (List.filter (Logic.BoolTerm.disjuncts_of phi) ~f:(fun t ->
                 let fv = Logic.ExtTerm.fvs_of t in
                 Set.mem fv (tv "F") || Set.mem fv (tv "G"))))
    in
    let before = fn_apps (Set.to_list (PCSP.Problem.formulas_of p)) in
    let after = fn_apps (fst old) in
    if after < before && after > 0 then incr changed
  done;
  printf "triv-fn: %d problems, %d with atoms both dropped and kept\n" total
    !changed;
  check "triv-fn: the pass drops and keeps atoms on enough problems"
    (!changed >= total / 4)

(* ---------------------------------------------------------------------- *)
(* the let passes *)

open Ast.LogicOld

let oint = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) oint
let num i = T_int.mk_int (Z.of_int i)
let ovars = [| "x"; "y"; "z" |]

let papp p args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> oint)) args)

let rec oterm depth =
  match Random.int (if depth > 2 then 3 else 6) with
  | 0 -> v (pick ovars)
  | 1 -> num (Random.int 5)
  | 2 -> v "l"
  | 3 -> T_int.mk_add (oterm (depth + 1)) (oterm (depth + 1))
  | 4 ->
      Term.mk_let_term (Ident.Tvar "m") oint (oterm (depth + 1))
        (T_int.mk_add (v "m") (oterm (depth + 1)))
  | _ ->
      (* a Boolean let whose definition applies an unknown *)
      Term.mk_let_term (Ident.Tvar "q") T_bool.SBool
        (T_bool.of_formula (papp "P" [ oterm (depth + 1) ]))
        (T_bool.ifte (Formula.of_bool_term (Term.mk_var (Ident.Tvar "q") T_bool.SBool))
           (oterm (depth + 1)) (num 0))

let rec ofml shared depth =
  match Random.int (if depth > 2 then 4 else 9) with
  | 0 -> Formula.leq (oterm depth) (oterm depth)
  | 1 -> papp "P" [ oterm depth ]
  | 2 -> shared
  | 3 -> Formula.mk_neg (Formula.eq (v (pick ovars)) (oterm depth))
  | 4 -> Formula.mk_or (ofml shared (depth + 1)) (ofml shared (depth + 1))
  | 5 -> Formula.mk_and (ofml shared (depth + 1)) (ofml shared (depth + 1))
  | 6 ->
      Formula.forall [ (Ident.Tvar (pick ovars), oint) ] (ofml shared (depth + 1))
  | 7 ->
      Formula.mk_let_formula (Ident.Tvar "l") oint (oterm depth)
        (ofml shared (depth + 1))
  | _ -> Formula.mk_imply (ofml shared (depth + 1)) (ofml shared (depth + 1))

let random_formulas () =
  let shared0 = Formula.mk_or (ofml (Formula.mk_true ()) 1) (ofml (Formula.mk_true ()) 1) in
  let shared = Formula.mk_and shared0 shared0 in
  List.init 5 ~f:(fun _ -> ofml shared 0)

(* the memos of [share_formulas = Rebuilt_formulas], on for both sides: the
   let passes come first in [PCSP.Problem.normalize], and only with these
   does the rest of it keep what they keep *)
let rebuilt_switches =
  [
    Logic.ExtTerm.share_term_conversion;
    Logic.ExtTerm.share_term_conversion_terms;
    Evaluator.share_simplify;
    Normalizer.share_normalize;
    PCSP.Problem.share_unused_params_fvs;
  ]

let with_rebuilt f () =
  List.iter rebuilt_switches ~f:(fun s -> Atomic.set s true);
  Exn.protect ~f ~finally:(fun () ->
      List.iter rebuilt_switches ~f:(fun s -> Atomic.set s false))

let unknowns = Set.Poly.singleton (Ident.Tvar "P")
let scoped f () = LogicOld.with_shared_let_passes f

(* The memos here are keyed by node address, and a node the minor collector
   promotes while a pass runs moves, so a later lookup of it misses and the
   pass rebuilds it (PhysMemo's stated contract: a moved node only misses).
   Which nodes move depends on when the collector runs, which the memo itself
   changes by allocating differently, so the two sides' block counts are
   comparable only when neither side ran a minor collection: with the default
   minor heap, sets 129 and 178 of [problem normalize] had 552 > 548 and
   476 > 468 blocks, and with a minor heap of 1M words or more neither did.
   So the block comparison is asserted on the sets where no collection ran
   (the minor heap is enlarged for this part, so that is nearly all of them,
   which [moved_sets] checks), and only counted on the others; the outputs and
   the draws are compared on every set. *)
let moved_sets = ref 0

let compare_part name f =
  let minors () = (Stdlib.Gc.quick_stat ()).Stdlib.Gc.minor_collections in
  let m0 = minors () in
  let old, oc, nw, nc = both LogicOld.share_let_passes (scoped f) in
  let moved = minors () > m0 in
  check (name ^ ": outputs equal") (same old nw);
  check (name ^ ": same draws") (List.equal Int.equal oc nc);
  let po = phys old and pn = phys nw in
  if moved then incr moved_sets
  else check (sprintf "%s: no more blocks (%d > %d)" name pn po) (pn <= po);
  pn < po

let let_part_body () =
  let total = 400 in
  let fewer = Array.create ~len:4 0 in
  let tally k b = if b then fewer.(k) <- fewer.(k) + 1 in
  for i = 1 to total do
    let phis = random_formulas () in
    let lbl s = sprintf "let %d %s" i s in
    tally 0
      (compare_part (lbl "alpha_rename_let") (fun () ->
           List.map phis ~f:(fun phi -> Formula.alpha_rename_let phi)));
    tally 1
      (compare_part (lbl "normalize_let") (fun () ->
           List.map phis ~f:(Normalizer.normalize_let ~rename:true)));
    tally 2
      (compare_part (lbl "elim_let_with_unknowns") (fun () ->
           List.map phis ~f:(fun phi ->
               Formula.elim_let_with_unknowns unknowns
                 (Normalizer.normalize_let ~rename:true phi))));
    let senv_of phi =
      Map.Poly.of_alist_exn
        (List.filter_map ("l" :: Array.to_list ovars) ~f:(fun x ->
             if Set.mem (Formula.tvs_of phi) (Ident.Tvar x) then
               Some (Ident.Tvar x, oint)
             else None))
    in
    let exi =
      Logic.of_old_sort_env_map
        (Map.Poly.singleton (Ident.Tvar "P") (Sort.mk_arrow oint T_bool.SBool))
    in
    tally 3
      (compare_part (lbl "problem normalize") @@ with_rebuilt (fun () ->
           let p =
             PCSP.Problem.of_old_formulas ~params:(PCSP.Params.make exi)
               (Set.Poly.of_list (List.map phis ~f:(fun phi -> (senv_of phi, phi))))
           in
           Set.to_list (PCSP.Problem.formulas_of (PCSP.Problem.normalize p))))
  done;
  printf
    "let passes: %d sets; fewer blocks with the memo: alpha_rename_let %d, \
     normalize_let %d, elim_let_with_unknowns %d, problem %d\n"
    total fewer.(0) fewer.(1) fewer.(2) fewer.(3);
  printf "let passes: %d of %d comparisons ran a minor collection\n"
    !moved_sets (4 * total);
  check
    (sprintf "let passes: too many comparisons ran a minor collection (%d)"
       !moved_sets)
    (!moved_sets <= total / 10);
  Array.iteri fewer ~f:(fun k n ->
      if k < 3 then
        check (sprintf "let passes: part %d shared on too few sets (%d)" k n)
          (n >= total / 4))

(* under an 8M-word minor heap, so that almost no comparison runs a minor
   collection (see [compare_part]) *)
let let_part () =
  let gc = Stdlib.Gc.get () in
  Stdlib.Gc.set { gc with Stdlib.Gc.minor_heap_size = 8 * 1024 * 1024 };
  Exn.protect ~f:let_part_body ~finally:(fun () -> Stdlib.Gc.set gc)

let file_part file =
  let read () =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  match Or_error.try_with read with
  | Error _ -> printf "%s: not read, skipped\n" file
  | Ok _ ->
      let f =
        with_rebuilt (fun () ->
            let p = PCSP.Problem.normalize (read ()) in
            fn_output p)
      in
      reset_counters ();
      let old = f () in
      let oc = get_counters () in
      Atomic.set PCSP.Problem.triv_fn_linear true;
      Atomic.set LogicOld.share_let_passes true;
      reset_counters ();
      let nw =
        Exn.protect ~f ~finally:(fun () ->
            Atomic.set PCSP.Problem.triv_fn_linear false;
            Atomic.set LogicOld.share_let_passes false)
      in
      let nc = get_counters () in
      check (file ^ ": outputs equal") (same old nw);
      check (file ^ ": same draws") (List.equal Int.equal oc nc);
      printf "%s: %d formulas, blocks old %d new %d\n%!" file
        (List.length (fst old)) (phys old) (phys nw)

let () =
  Random.init 20261009;
  fn_part ();
  let_part ();
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:file_part;
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
