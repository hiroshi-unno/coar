(* Does [PCSatCommon.WitnessSeed.seeds] (the PCSat probe
 * [probes.witness_seed]) define a witness only as a total, single-valued
 * function of its arguments, and only where a guard gives it a bound?
 *
 * A seed is read off a clause [not FN(n, q) \/ (0 <= q /\ q < hi /\ ...) \/
 * ...]; the definition must be [r = hi(n) - 1], which Z3 is asked to show
 * total ([forall n. exists r. def]) and single-valued.  Cases: [q < n],
 * [n > q], [q <= n] (bound [n + 1]); no guard, and a bound over a variable
 * that is not an argument, give no seed.  Mutation: the relation
 * [r >= hi - 1] in place of the definition fails the single-valuedness
 * question, so the check can fail.
 *
 * With [~filter_disjuncts:true] (the PCSat field
 * [probes.witness_seed.filter_disjuncts]) the seeds are the same: the converted
 * disjuncts kept are a sublist of the whole
 * conversion's disjuncts, in order, from which the same bound is read, on
 * formulas with several disjuncts, nested disjunctions, a [let], a binder of
 * the variable and no bound at all; and every case above
 * gives the same seed either way.
 *
 * The seeds read without the clausal form ([seeds_without_cnf], used first
 * for each formula) are the seeds of the walk over the clausal form
 * ([~via_clausal_form:true]): on 8000 random formulas (and 1200 random pairs
 * of formulas, where a witness seeded by the first is passed over in the
 * second), trees of conjunctions and disjunctions whose leaves are negated
 * and positive applications of two witnesses and an ordinary unknown, bounds
 * on the witnesses' last arguments over arguments and non-arguments, other
 * pure atoms, pure conjunctions and disjunctions, [true], [false], a Boolean
 * equality with an unknown on one side and, rarely, a [let], joined by
 * [or_of] and [and_of] or by the raw connectives (which keep a [true] or a
 * [false] operand, so an operand without clauses occurs); with the
 * disjunct filter off and on, the seeds printed at fixed argument names must
 * be the same strings (when no file is named).  At least a quarter of the formulas must be decided without
 * the clausal form, some of them with a seed, and some left to the walk.
 *
 * Build and run with
 *   dune build test/witness_seed.exe && ./_build/default/test/witness_seed.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let tv s = Ident.Tvar s
let iv x = Logic.Term.mk_var (tv x)
let fn_t = tv "FN_w"
let p_t = tv "p"

(* clause [not FN(n, q) \/ (0 <= q /\ guard /\ not p(q)) \/ false] *)
let problem guard =
  let senv =
    Map.Poly.of_alist_exn
      [ (tv "n", Logic.IntTerm.SInt); (tv "q", Logic.IntTerm.SInt); (tv "m", Logic.IntTerm.SInt) ]
  in
  let phi =
    Logic.BoolTerm.or_of
      [
        Logic.BoolTerm.neg_of (Logic.Term.mk_var_app fn_t [ iv "n"; iv "q" ]);
        Logic.BoolTerm.and_of
          [
            Logic.ExtTerm.leq_of (Logic.ExtTerm.mk_int Z.zero) (iv "q");
            guard;
            Logic.BoolTerm.neg_of (Logic.Term.mk_var_app p_t [ iv "q" ]);
          ];
      ]
  in
  let exi =
    Map.Poly.of_alist_exn
      [
        (fn_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
        (p_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
      ]
  in
  let kind_map = Map.Poly.of_alist_exn [ (fn_t, Kind.FN); (p_t, Kind.Ord) ] in
  PCSP.Problem.of_formulas
    ~params:(PCSP.Params.make ~kind_map exi)
    (Set.Poly.singleton (senv, phi))

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 2000) (get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

(* is [def] (a lambda over (n, r)) total and single-valued, and is its value
   at n = 7 equal to [expect]? *)
let functional ?expect def =
  let app n r =
    Logic.ExtTerm.to_old_fml Map.Poly.empty
      (Map.Poly.of_alist_exn
         [ (tv "n", Logic.IntTerm.SInt); (tv "r", Logic.IntTerm.SInt); (tv "s", Logic.IntTerm.SInt) ])
      (Logic.Term.beta_reduction (Logic.Term.mk_apps def [ n; r ]))
  in
  let n = Term.mk_var (tv "n") T_int.SInt and r = Term.mk_var (tv "r") T_int.SInt in
  let s = Term.mk_var (tv "s") T_int.SInt in
  ignore (n, r, s);
  let total =
    valid
      (Formula.forall [ (tv "n", T_int.SInt) ]
         (Formula.exists [ (tv "r", T_int.SInt) ] (app (iv "n") (iv "r"))))
  in
  let single =
    valid
      (Formula.forall
         [ (tv "n", T_int.SInt); (tv "r", T_int.SInt); (tv "s", T_int.SInt) ]
         (Formula.mk_imply
            (Formula.mk_and (app (iv "n") (iv "r")) (app (iv "n") (iv "s")))
            (Formula.eq r s)))
  in
  let at =
    match expect with
    | None -> true
    | Some v ->
        valid
          (app (Logic.ExtTerm.mk_int (Z.of_int 7)) (Logic.ExtTerm.mk_int (Z.of_int v)))
  in
  total && single && at

let seed_of ?filter_disjuncts guard =
  List.Assoc.find
    (PCSatCommon.WitnessSeed.seeds ?filter_disjuncts (problem guard))
    fn_t ~equal:Ident.tvar_equal

(* the same seed with and without the disjunct filter: both absent, or both
   present with the same value at n = 7 (the names of the lambda differ) *)
let same_seed guard =
  match (seed_of guard, seed_of ~filter_disjuncts:true guard) with
  | None, None -> true
  | Some d1, Some d2 ->
      List.for_all [ 5; 6; 7; 8 ] ~f:(fun v ->
          Bool.equal (functional ~expect:v d1) (functional ~expect:v d2))
  | _ -> false

(* [disjuncts_mentioning y pure] against the whole conversion: a sublist of
   its disjuncts, in order, from which [upper_bound y] reads the same bound *)
let filtered_agrees pure =
  let uni =
    Map.Poly.of_alist_exn
      [ (tv "n", Logic.IntTerm.SInt); (tv "q", Logic.IntTerm.SInt); (tv "m", Logic.IntTerm.SInt) ]
  in
  let exi =
    Map.Poly.of_alist_exn
      [ (p_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]) ]
  in
  let y = tv "q" in
  let whole =
    Formula.disjuncts_list_of (Logic.ExtTerm.to_old_fml exi uni pure)
  in
  let part = PCSatCommon.WitnessSeed.disjuncts_mentioning exi uni y pure in
  let str = Formula.str_of in
  let rec sublist xs ys =
    match (xs, ys) with
    | [], _ -> true
    | _, [] -> false
    | x :: xs', y :: ys' ->
        if String.equal (str x) (str y) then sublist xs' ys' else sublist xs ys'
  in
  let bound l =
    Option.map ~f:Term.str_of
      (List.find_map l ~f:(PCSatCommon.WitnessSeed.upper_bound y))
  in
  sublist part whole && Option.equal String.equal (bound part) (bound whole)


(* the seeds printed at fixed argument names, in the order [seeds] gives *)
let show defs =
  List.map defs ~f:(fun (w, d) ->
      let xs =
        match d with
        | Logic.Bin (Logic.Lambda, _, _, _, _) ->
            let rec arity = function
              | Logic.Bin (Logic.Lambda, _, _, b, _) -> 1 + arity b
              | _ -> 0
            in
            List.init (arity d) ~f:(fun i -> iv (sprintf "x%d" i))
        | _ -> []
      in
      Ident.name_of_tvar w ^ " := "
      ^ Logic.ExtTerm.str_of (Logic.Term.beta_reduction (Logic.Term.mk_apps d xs)))

(* ------------------------------------------- random formulas, both ways *)

let fn_v = tv "FN_v"
let int_s = Logic.IntTerm.SInt
let ivars = [| "n"; "m"; "q"; "r" |]
let pickr a = a.(Random.int (Array.length a))
let num i = Logic.ExtTerm.mk_int (Z.of_int i)

let rand_exi =
  Map.Poly.of_alist_exn
    [
      (fn_t, Logic.Sort.mk_fun [ int_s; int_s; Logic.BoolTerm.SBool ]);
      (fn_v, Logic.Sort.mk_fun [ int_s; int_s; int_s; Logic.BoolTerm.SBool ]);
      (p_t, Logic.Sort.mk_fun [ int_s; Logic.BoolTerm.SBool ]);
    ]

let rand_uni =
  Map.Poly.of_alist_exn (List.map (Array.to_list ivars) ~f:(fun x -> (tv x, int_s)))

let rand_arg () = if Random.int 5 = 0 then num (Random.int 3) else iv (pickr ivars)

let witness_app () =
  if Random.bool () then
    Logic.Term.mk_var_app fn_t [ rand_arg (); iv (pickr [| "q"; "r"; "n" |]) ]
  else
    Logic.Term.mk_var_app fn_v
      [ rand_arg (); rand_arg (); iv (pickr [| "q"; "r"; "n" |]) ]

let bound_atom () =
  let y = iv (pickr [| "q"; "r"; "n" |]) in
  let hi =
    match Random.int 5 with
    | 0 -> iv "n"
    | 1 -> iv "m"
    | 2 -> Logic.Term.mk_apps (Logic.IntTerm.mk_add ()) [ iv "n"; num 1 ]
    | 3 -> num 3
    | _ -> iv (pickr ivars)
  in
  match Random.int 4 with
  | 0 -> Logic.ExtTerm.lt_of y hi
  | 1 -> Logic.ExtTerm.gt_of hi y
  | 2 -> Logic.ExtTerm.leq_of y hi
  | _ -> Logic.ExtTerm.geq_of hi y

let other_atom () =
  match Random.int 3 with
  | 0 -> Logic.ExtTerm.leq_of (num 0) (iv (pickr ivars))
  | 1 -> Logic.ExtTerm.eq_of int_s (iv (pickr ivars)) (iv (pickr ivars))
  | _ -> Logic.ExtTerm.gt_of (num 0) (iv (pickr ivars))

let rec pure_leaf depth =
  match Random.int (if depth > 1 then 4 else 7) with
  | 0 | 1 -> bound_atom ()
  | 2 | 3 -> other_atom ()
  | 4 -> Logic.BoolTerm.and_of [ pure_leaf (depth + 1); pure_leaf (depth + 1); pure_leaf (depth + 1) ]
  | 5 -> Logic.BoolTerm.or_of [ pure_leaf (depth + 1); pure_leaf (depth + 1) ]
  | _ -> Logic.BoolTerm.and_of [ bound_atom (); Logic.BoolTerm.or_of [ pure_leaf (depth + 1); pure_leaf (depth + 1) ] ]

let rec rand_formula depth =
  let leaf () =
    match Random.int 24 with
    | 0 | 1 | 2 | 3 | 4 | 5 -> Logic.BoolTerm.neg_of (witness_app ())
    | 6 -> witness_app ()
    | 7 -> Logic.Term.mk_var_app p_t [ rand_arg () ]
    | 8 -> Logic.BoolTerm.neg_of (Logic.Term.mk_var_app p_t [ rand_arg () ])
    | 9 -> Logic.BoolTerm.mk_bool (Random.bool ())
    | 10 ->
        Logic.ExtTerm.eq_of Logic.BoolTerm.SBool
          (Logic.Term.mk_var_app p_t [ rand_arg () ])
          (bound_atom ())
    | 11 when Random.int 4 = 0 ->
        Logic.Term.mk_let (tv "k") int_s (iv "n")
          (Logic.BoolTerm.or_of
             [ Logic.BoolTerm.neg_of (witness_app ()); Logic.ExtTerm.lt_of (iv "q") (iv "k") ])
    | _ -> pure_leaf 0
  in
  if depth >= 4 || Random.int 5 = 0 then leaf ()
  else
    let k = 2 + Random.int 2 in
    let parts = List.init k ~f:(fun _ -> rand_formula (depth + 1)) in
    (* [or_of] and [and_of] drop or absorb a [true] or a [false] operand;
       the raw connective keeps it, as [nnf_of] does where it negates one *)
    let raw con =
      List.reduce_exn parts ~f:(fun a b -> Logic.Term.mk_apps (con ()) [ a; b ])
    in
    match Random.int 6 with
    | 0 -> raw Logic.BoolTerm.mk_or
    | 1 -> raw Logic.BoolTerm.mk_and
    | 2 | 3 -> Logic.BoolTerm.or_of parts
    | _ -> Logic.BoolTerm.and_of parts

let rand_problem phis =
  let kind_map =
    Map.Poly.of_alist_exn [ (fn_t, Kind.FN); (fn_v, Kind.FN); (p_t, Kind.Ord) ]
  in
  PCSP.Problem.of_formulas
    ~params:(PCSP.Params.make ~kind_map rand_exi)
    (Set.Poly.of_list (List.map phis ~f:(fun phi -> (rand_uni, phi))))

let random_contexts () =
  Random.init 2027;
  let decided = ref 0 and with_seed = ref 0 and walked = ref 0 in
  let same = ref 0 and differ = ref 0 in
  let compare_both pcsp =
    List.iter [ false; true ] ~f:(fun filter_disjuncts ->
        let a =
          show (PCSatCommon.WitnessSeed.seeds ~filter_disjuncts pcsp)
        in
        let b =
          show
            (PCSatCommon.WitnessSeed.seeds ~filter_disjuncts
               ~via_clausal_form:true pcsp)
        in
        if List.equal String.equal a b then incr same
        else (
          incr differ;
          if !differ <= 5 then
            printf "  differ: [%s] vs [%s]\n" (String.concat ~sep:"; " a)
              (String.concat ~sep:"; " b)))
  in
  for _ = 1 to 8000 do
    let phi = rand_formula 0 in
    (match
       PCSatCommon.WitnessSeed.seeds_without_cnf rand_exi rand_uni
         (Set.Poly.of_list [ fn_t; fn_v ])
         (Hashtbl.Poly.create ())
         (Logic.ExtTerm.nnf_of phi)
     with
    | Some [] -> incr decided
    | Some _ ->
        incr decided;
        incr with_seed
    | None -> incr walked);
    compare_both (rand_problem [ phi ])
  done;
  for _ = 1 to 1200 do
    compare_both (rand_problem [ rand_formula 0; rand_formula 0 ])
  done;
  printf "random: %d decided without the clausal form (%d with a seed), %d walked\n"
    !decided !with_seed !walked;
  check
    (sprintf "random: the same seeds both ways (%d same, %d differ)" !same !differ)
    (!differ = 0);
  check "random: at least a quarter decided without the clausal form"
    (!decided >= 2000);
  check "random: some decided with a seed, some walked"
    (!with_seed > 0 && !walked > 0)

let () =
  let lt = Logic.ExtTerm.lt_of and le = Logic.ExtTerm.leq_of in
  (match seed_of (lt (iv "q") (iv "n")) with
  | Some d -> check "q < n: total, single-valued, n - 1 at 7" (functional ~expect:6 d)
  | None -> check "q < n: seeded" false);
  (match seed_of (Logic.ExtTerm.gt_of (iv "n") (iv "q")) with
  | Some d -> check "n > q: n - 1 at 7" (functional ~expect:6 d)
  | None -> check "n > q: seeded" false);
  (match seed_of (le (iv "q") (iv "n")) with
  | Some d -> check "q <= n: bound n + 1, so n at 7" (functional ~expect:7 d)
  | None -> check "q <= n: seeded" false);
  check "no upper bound: no seed"
    (Option.is_none (seed_of (le (iv "q") (iv "q"))));
  check "a bound over a non-argument: no seed"
    (Option.is_none (seed_of (lt (iv "q") (iv "m"))));
  (* the mutant: a relation in place of the definition *)
  let mutant =
    Logic.Term.mk_lambda
      [ (tv "a", Logic.IntTerm.SInt); (tv "b", Logic.IntTerm.SInt) ]
      (Logic.ExtTerm.geq_of (iv "b")
         (Logic.Term.mk_apps (Logic.IntTerm.mk_sub ()) [ iv "a"; Logic.ExtTerm.mk_int Z.one ]))
  in
  check "mutation: r >= n - 1 is not single-valued" (not (functional mutant));
  (* the disjunct filter *)
  let guards =
    [
      lt (iv "q") (iv "n");
      Logic.ExtTerm.gt_of (iv "n") (iv "q");
      le (iv "q") (iv "n");
      le (iv "q") (iv "q");
      lt (iv "q") (iv "m");
    ]
  in
  List.iteri guards ~f:(fun i g ->
      check (sprintf "filter: case %d gives the same seed" i) (same_seed g));
  let notp x = Logic.BoolTerm.neg_of (Logic.Term.mk_var_app p_t [ x ]) in
  let or_ = Logic.BoolTerm.or_of and and_ = Logic.BoolTerm.and_of in
  let pures =
    [
      or_ [ lt (iv "m") (iv "n"); and_ [ lt (iv "q") (iv "n"); notp (iv "q") ]; notp (iv "n") ];
      or_ [ or_ [ notp (iv "m"); lt (iv "q") (iv "m") ]; or_ [ le (iv "n") (iv "m"); le (iv "q") (iv "n") ] ];
      Logic.Term.mk_let (tv "k") Logic.IntTerm.SInt (iv "n") (or_ [ lt (iv "q") (iv "k"); notp (iv "m") ]);
      or_ [ Logic.BoolTerm.forall [ (tv "q", Logic.IntTerm.SInt) ] (notp (iv "q")); lt (iv "q") (iv "n") ];
      or_ [ notp (iv "m"); notp (iv "n") ];
    ]
  in
  List.iteri pures ~f:(fun i pure ->
      check (sprintf "filter: pure %d converts to the filtered disjuncts" i)
        (filtered_agrees pure));
  (* the random part runs when no file is named, so that a file census
     takes seconds per file *)
  if Array.length (Sys.get_argv ()) <= 1 then random_contexts ();
  (* inputs named on the command line: the seeds with and without the filter,
     as witness names and definitions printed at fixed argument names *)
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(fun file ->
      match
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file
      with
      | pcsp ->
          let t0 = Core_unix.gettimeofday () in
          let fast = show (PCSatCommon.WitnessSeed.seeds ~filter_disjuncts:true pcsp) in
          let t1 = Core_unix.gettimeofday () in
          let slow = show (PCSatCommon.WitnessSeed.seeds pcsp) in
          let t2 = Core_unix.gettimeofday () in
          printf "%s: %d seeds, filtered %.1f s, whole %.1f s\n" file
            (List.length slow) (t1 -. t0) (t2 -. t1);
          List.iter slow ~f:(printf "  %s\n");
          check
            (sprintf "%s: the same seeds with the filter" file)
            (List.equal String.equal fast slow);
          let t3 = Core_unix.gettimeofday () in
          let walked =
            show
              (PCSatCommon.WitnessSeed.seeds ~filter_disjuncts:true
                 ~via_clausal_form:true pcsp)
          in
          let t4 = Core_unix.gettimeofday () in
          printf "%s: through the clausal form %.1f s\n" file (t4 -. t3);
          check
            (sprintf "%s: the same seeds through the clausal form" file)
            (List.equal String.equal fast walked));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
