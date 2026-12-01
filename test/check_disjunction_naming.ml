(* Does naming the multiplying disjunctions of a strategy check keep the check
   what it was, and does it keep the clausal form small?

   The clausal form of a check distributes every disjunction over its
   operands' conjunctions, so a chain of guarded cases, each offering a choice
   of moves, has a number of clauses exponential in the chain's length; a
   five-floor elevator game's check did not finish its conversion within
   3 GB.  [CheckCnf.name_disjunctions] replaces such operands by fresh
   predicates defined by one Horn clause each.  Two directions decide whether
   that is exact, and both are checked here by enumeration:
   - every assignment of the predicates and universals that satisfies the
     formula satisfies the named formula and the definitions when each name
     is read as the negation of the operand it replaced;
   - every assignment that satisfies the named formula and the definitions,
     whatever values the names take, satisfies the formula.
   The second direction is what makes a won named check a won check, and it is
   checked to be able to fail: with one definition dropped it must fail on
   some formula.  The cases are random formulas in negation normal form over
   four nullary predicates (atoms negative or positive) and two Boolean
   universals, and the chains of guarded choices the elevator games give,
   whose clause count must fall from exponential to linear.

   No benchmark states this: the formulas are those a check is built from,
   not those an input contains. *)

open Core
open Common.Ext
open Ast
module C = MuStrat.Solver.CheckCnf

let fails = ref 0
let oks = ref 0

let check name ok =
  if ok then incr oks
  else (
    incr fails;
    printf "FAIL %s\n" name)

let preds = List.init 4 ~f:(fun i -> Ident.Tvar (sprintf "P%d" i))
let univs = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "b%d" i))

let exi_senv =
  Map.Poly.of_alist_exn (List.map preds ~f:(fun p -> (p, Logic.BoolTerm.SBool)))

let uni_senv =
  Map.Poly.of_alist_exn (List.map univs ~f:(fun b -> (b, Logic.BoolTerm.SBool)))

(* A random NNF formula: predicate atoms negative with probability 3/4 (a
   check's body), universals of either sign, [and]/[or] above them. *)
let rec random_nnf rng depth =
  if depth = 0 || Random.State.int rng 4 = 0 then
    if Random.State.bool rng then
      let p =
        Logic.ExtTerm.mk_var (List.random_element_exn ~random_state:rng preds)
      in
      if Random.State.int rng 4 = 0 then p else Logic.BoolTerm.neg_of p
    else
      let b =
        Logic.ExtTerm.mk_var (List.random_element_exn ~random_state:rng univs)
      in
      if Random.State.bool rng then b else Logic.BoolTerm.neg_of b
  else
    let k = 2 + Random.State.int rng 2 in
    let args = List.init k ~f:(fun _ -> random_nnf rng (depth - 1)) in
    if Random.State.bool rng then Logic.BoolTerm.and_of args
    else Logic.BoolTerm.or_of args

(* Evaluation of a Boolean term over the atoms: [env] gives predicates and
   universals; [names] gives a drawn name's value at the values of its
   arguments. *)
let rec eval env names t =
  match Logic.Term.let_apps t with
  | Logic.Con (Logic.BoolTerm.True, _), [] -> true
  | Logic.Con (Logic.BoolTerm.False, _), [] -> false
  | Logic.Con (Logic.BoolTerm.Not, _), [ a ] -> not (eval env names a)
  | Logic.Con (Logic.BoolTerm.And, _), args ->
      List.for_all args ~f:(eval env names)
  | Logic.Con (Logic.BoolTerm.Or, _), args ->
      List.exists args ~f:(eval env names)
  | Logic.Var (v, _), [] when Map.Poly.mem env v -> Map.Poly.find_exn env v
  | Logic.Var (v, _), args -> (
      match Map.Poly.find names v with
      | Some f -> f (List.map args ~f:(eval env names))
      | None -> failwithf "unknown atom %s" (Ident.name_of_tvar v) ())
  | _ -> failwith "unexpected term"

let all_envs =
  let atoms = preds @ univs in
  List.init
    (1 lsl List.length atoms)
    ~f:(fun bits ->
      Map.Poly.of_alist_exn
        (List.mapi atoms ~f:(fun i a -> (a, bits land (1 lsl i) <> 0))))

(* Name [t]; the names are drawn here, so their sorts are recorded. *)
let name_it t =
  let drawn = ref Map.Poly.empty in
  let count = ref 0 in
  let fresh sort =
    incr count;
    let n = Ident.Tvar (sprintf "N%d" !count) in
    drawn := Map.Poly.set !drawn ~key:n ~data:sort;
    n
  in
  let exi_senv_of () = Map.force_merge exi_senv !drawn in
  let t', defs = C.name_disjunctions ~fresh ~exi_senv_of uni_senv t in
  (t', defs, exi_senv_of ())

(* The head atom and parameters of a definition [N(z) \/ R]. *)
let def_parts (senv, d) =
  match Logic.BoolTerm.disjuncts_of d with
  | napp :: rest -> (
      match Logic.Term.let_apps napp with
      | Logic.Var (n, _), args -> (n, args, Logic.BoolTerm.or_of rest, senv)
      | _ -> failwith "definition head")
  | [] -> failwith "empty definition"

(* Direction 1: names read as the negation of their operands. *)
let names_as_negations env defs =
  List.fold defs ~init:Map.Poly.empty ~f:(fun names def ->
      let n, params, r, _ = def_parts def in
      let params =
        List.map params ~f:(fun p ->
            match Logic.Term.let_apps p with
            | Logic.Var (v, _), [] -> v
            | _ -> failwith "parameter")
      in
      let f vals =
        let env' =
          List.fold2_exn params vals ~init:env ~f:(fun e p v ->
              Map.Poly.set e ~key:p ~data:v)
        in
        not (eval env' names r)
      in
      Map.Poly.set names ~key:n ~data:f)

let holds_all env names (t', defs) =
  eval env names t' && List.for_all defs ~f:(fun (_, d) -> eval env names d)

let exact name t =
  let t', defs, _ = name_it t in
  List.iter all_envs ~f:(fun env ->
      let names = names_as_negations env defs in
      check
        (sprintf "%s: negation reading" name)
        (Bool.(eval env names t = eval env names t')
        && List.for_all defs ~f:(fun (_, d) -> eval env names d)));
  (* Direction 2: every value of the names at this point of the universals.
     A name's value depends on its arguments only, which are fixed here, so
     one value per name. *)
  let k = List.length defs in
  if k <= 10 then
    List.iter all_envs ~f:(fun env ->
        for bits = 0 to (1 lsl k) - 1 do
          let names =
            Map.Poly.of_alist_exn
              (List.mapi defs ~f:(fun i def ->
                   let n, _, _, _ = def_parts def in
                   (n, fun _ -> bits land (1 lsl i) <> 0)))
          in
          if holds_all env names (t', defs) then
            check (sprintf "%s: named implies original" name) (eval env names t)
        done);
  (t', defs)

(* Some formula whose named form, with one definition dropped, admits an
   assignment falsifying the formula: the second direction can fail. *)
let drop_is_caught t =
  let t', defs, _ = name_it t in
  match defs with
  | [] -> false
  | _ :: rest ->
      let k = List.length defs in
      k <= 10
      && List.exists all_envs ~f:(fun env ->
          List.exists
            (List.init (1 lsl k) ~f:Fn.id)
            ~f:(fun bits ->
              let names =
                Map.Poly.of_alist_exn
                  (List.mapi defs ~f:(fun i def ->
                       let n, _, _, _ = def_parts def in
                       (n, fun _ -> bits land (1 lsl i) <> 0)))
              in
              holds_all env names (t', rest) && not (eval env names t)))

(* The elevator shape: [c_1 /\ M_1 \/ (not c_1 /\ (c_2 /\ M_2 \/ ..))], each
   [M_i] a choice among three moves, each move a conjunction of a guard and
   two negative predicate atoms. *)
let chain depth =
  let p i = Logic.ExtTerm.mk_var (List.nth_exn preds (i mod 4)) in
  let b i = Logic.ExtTerm.mk_var (List.nth_exn univs (i mod 2)) in
  let move i j =
    Logic.BoolTerm.and_of
      [
        (if j mod 2 = 0 then b (i + j) else Logic.BoolTerm.neg_of (b (i + j)));
        Logic.BoolTerm.neg_of (p (i + j));
        Logic.BoolTerm.neg_of (p (i + j + 1));
      ]
  in
  let choice i = Logic.BoolTerm.or_of (List.init 3 ~f:(move i)) in
  let rec go i =
    if i = depth then choice i
    else
      Logic.BoolTerm.or_of
        [
          Logic.BoolTerm.and_of [ b i; choice i ];
          Logic.BoolTerm.and_of [ Logic.BoolTerm.neg_of (b i); go (i + 1) ];
        ]
  in
  Logic.BoolTerm.or_of [ p 0; go 0 ]

let () =
  let rng = Random.State.make [| 20261014 |] in
  let caught = ref 0 in
  for i = 1 to 300 do
    let t = random_nnf rng 5 in
    let _ = exact (sprintf "random %d" i) t in
    if drop_is_caught t then incr caught
  done;
  check "a dropped definition is caught on some random formula" (!caught > 0);
  printf "dropped-definition mutant caught on %d of 300 random formulas\n"
    !caught;
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
      let _ = exact (sprintf "chain %d" d) (chain d) in
      ());
  List.iter [ 2; 4; 8; 12 ] ~f:(fun d ->
      let t = chain d in
      let before = C.cnf_size exi_senv uni_senv t in
      let t', defs, senv = name_it t in
      let after =
        List.fold (t' :: List.map defs ~f:snd) ~init:0 ~f:(fun acc f ->
            acc + C.cnf_size senv uni_senv f)
      in
      printf "chain %d: %d clause(s) before naming, %d after, %d name(s)\n" d
        before after (List.length defs);
      check (sprintf "chain %d: linear after naming" d) (after <= 20 * (d + 1));
      check
        (sprintf "chain %d: every definition Horn" d)
        (List.for_all defs ~f:(fun (_, f) ->
             C.negative_only senv uni_senv
               (Logic.BoolTerm.or_of
                  (List.tl_exn (Logic.BoolTerm.disjuncts_of f))))));
  (* A formula whose disjunctions do not multiply is returned as it is. *)
  let small =
    Logic.BoolTerm.or_of
      [
        Logic.ExtTerm.mk_var (List.hd_exn preds);
        Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var (List.nth_exn preds 1));
      ]
  in
  let t', defs, _ = name_it small in
  check "a non-multiplying formula is unchanged"
    (List.is_empty defs && Stdlib.(t' = small));
  (* [name_problem ~by_size]: a formula within the clause bound whose
     clausal form repeats large predicate-free parts.  A choice among five
     moves, each a conjunction of a large predicate-free part (a stand-in for
     a ranking substituted at the move's successor) and a negative predicate
     atom, has 2^5 = 32 clauses, far under the bound, while each clause of
     the guarded form carries all five parts. *)
  let big_part i =
    let b j = Logic.ExtTerm.mk_var (List.nth_exn univs ((i + j) mod 2)) in
    Logic.BoolTerm.or_of
      (List.init 40 ~f:(fun j ->
           Logic.BoolTerm.and_of
             [ b j; (if j mod 3 = 0 then Logic.BoolTerm.neg_of (b (j + 1)) else b (j + 1)) ]))
  in
  let moves =
    Logic.BoolTerm.or_of
      (List.init 5 ~f:(fun i ->
           Logic.BoolTerm.and_of
             [ big_part i;
               Logic.BoolTerm.neg_of
                 (Logic.ExtTerm.mk_var (List.nth_exn preds (i mod 4))) ]))
  in
  let problem phis =
    PCSP.Problem.of_formulas
      ~params:(PCSP.Params.make exi_senv)
      (Set.Poly.of_list (List.map phis ~f:(fun t -> (uni_senv, t))))
  in
  let nodes pcsp =
    let senv = PCSP.Problem.senv_of pcsp in
    Set.fold (PCSP.Problem.formulas_of pcsp) ~init:0 ~f:(fun acc (us, t) ->
        acc + snd (C.cnf_weight senv us (Logic.BoolTerm.nnf_of t)))
  in
  let input = problem [ moves; small ] in
  let count_before = C.cnf_size exi_senv uni_senv (Logic.BoolTerm.nnf_of moves) in
  check "the moves formula is within the clause bound" (count_before <= 1000);
  let r0, n0, p0 = C.name_problem ~bound:1000 input in
  check "without by_size nothing within the bound is named"
    (r0 = 0 && n0 = 0 && phys_equal p0 input);
  let r1, n1, p1 = C.name_problem ~by_size:true ~bound:1000 input in
  printf "moves: %d clause(s), %d node(s) in clausal form before naming, %d after (%d formula(s) named, %d name(s))\n"
    count_before (nodes input) (nodes p1) r1 n1;
  check "with by_size the moves formula is named" (r1 = 1 && n1 >= 2);
  check "with by_size the clausal form shrinks" (nodes p1 < nodes input);
  check "with by_size every drawn name is in the signature"
    (Map.Poly.length (PCSP.Problem.senv_of p1) = Map.Poly.length exi_senv + n1);
  check "with by_size the non-multiplying formula is kept"
    (Set.exists (PCSP.Problem.formulas_of p1) ~f:(fun (_, t) -> Stdlib.(t = small)));
  (* the named moves are exact by [exact], on the same operands at a size
     enumeration can afford *)
  let _ =
    exact "moves, small parts"
      (Logic.BoolTerm.or_of
         (List.init 3 ~f:(fun i ->
              Logic.BoolTerm.and_of
                [ Logic.ExtTerm.mk_var (List.nth_exn univs (i mod 2));
                  Logic.BoolTerm.neg_of
                    (Logic.ExtTerm.mk_var (List.nth_exn preds i)) ])))
  in
  (* an operand with a positive predicate atom cannot be named; nothing is
     drawn and the formula is kept *)
  let positive =
    Logic.BoolTerm.or_of
      (List.init 5 ~f:(fun i ->
           Logic.BoolTerm.and_of
             [ big_part i; Logic.ExtTerm.mk_var (List.nth_exn preds (i mod 4)) ]))
  in
  let r2, n2, _ = C.name_problem ~by_size:true ~bound:1000 (problem [ positive ]) in
  check "with by_size an unnameable formula draws no name" (r2 = 0 && n2 = 0);
  (* The size gate of [name_problem]: a step whose five moves each conjoin a
     large predicate-free condition (a substituted ranking) with a negative
     atom has 32 clauses, under the count bound, but every clause carries the
     conditions; [cnf_weight] counts what [cnf_size] counts, and [~by_size]
     names that formula where the count bound alone leaves it. *)
  let rec big_pure i =
    let b0 = Logic.ExtTerm.mk_var (List.nth_exn univs 0) in
    let b1 = Logic.ExtTerm.mk_var (List.nth_exn univs 1) in
    if i = 0 then b0
    else
      Logic.BoolTerm.or_of
        [
          Logic.BoolTerm.and_of [ b0; Logic.BoolTerm.neg_of b1 ];
          Logic.BoolTerm.and_of [ b1; big_pure (i - 1) ];
        ]
  in
  let wide =
    Logic.BoolTerm.or_of
      (Logic.ExtTerm.mk_var (List.hd_exn preds)
      :: List.init 5 ~f:(fun m ->
          Logic.BoolTerm.and_of
            [
              big_pure (20 + m);
              Logic.BoolTerm.neg_of
                (Logic.ExtTerm.mk_var (List.nth_exn preds (1 + (m mod 3))));
            ]))
  in
  let count, size = C.cnf_weight exi_senv uni_senv wide in
  check "cnf_weight counts the clauses cnf_size counts"
    (count = C.cnf_size exi_senv uni_senv wide);
  printf "wide step: %d clause(s), weight %d node(s)\n" count size;
  check "the wide step is under the count bound" (count <= 1000);
  check "the wide step is over a size bound of 10000" (size > 10000);
  let rng = Random.State.make [| 20261016 |] in
  let agree = ref true in
  for _ = 1 to 300 do
    let t = random_nnf rng 5 in
    if fst (C.cnf_weight exi_senv uni_senv t) <> C.cnf_size exi_senv uni_senv t
    then agree := false
  done;
  check "cnf_weight's count is cnf_size's on 300 random formulas" !agree;
  let wide_problem =
    PCSP.Problem.of_formulas
      ~params:(PCSP.Params.make exi_senv)
      (Set.Poly.singleton (uni_senv, wide))
  in
  let r0, _, _ = C.name_problem ~bound:1000 wide_problem in
  let r1, names, named = C.name_problem ~by_size:true ~bound:1000 wide_problem in
  check "the count bound alone names nothing" (r0 = 0);
  check "by_size names the wide step" (r1 = 1 && names > 0);
  let weight_after =
    Set.fold (PCSP.Problem.formulas_of named) ~init:0
      ~f:(fun acc (uni, f) ->
        acc
        + snd
            (C.cnf_weight (PCSP.Problem.senv_of named) uni
               (Logic.BoolTerm.nnf_of f)))
  in
  printf "wide step named: %d name(s), weight %d node(s) after\n" names
    weight_after;
  check "naming the wide step shrinks its weight" (weight_after * 4 < size);
  let _ = exact "wide step" wide in
  (* [cnf_size] read in one pass against its definition, written out as the
     solver wrote it before (2026-10-26), on random formulas with
     predicate-free subformulas (a universal, an integer comparison) and a
     quantified leaf mentioning a predicate *)
  let x = Ident.Tvar "x" in
  let mentions t =
    Set.exists (Logic.ExtTerm.fvs_of t) ~f:(fun v ->
        Map.Poly.mem exi_senv v && not (Map.Poly.mem uni_senv v))
  in
  let rec reference t =
    if not (mentions t) then 1
    else
      match Logic.Term.let_apps t with
      | Logic.Con (Logic.BoolTerm.Or, _), args ->
          List.fold args ~init:1 ~f:(fun acc a -> C.cnf_mul acc (reference a))
      | Logic.Con (Logic.BoolTerm.And, _), args ->
          let pure, impure = List.partition_tf args ~f:(Fn.non mentions) in
          List.fold impure
            ~init:(if List.is_empty pure then 0 else 1)
            ~f:(fun acc a -> C.cnf_add acc (reference a))
      | _ -> 1
  in
  let rec random_mixed rng depth =
    if depth = 0 || Random.State.int rng 5 = 0 then
      match Random.State.int rng 4 with
      | 0 ->
          Logic.BoolTerm.mk_exists
            [ (x, Logic.IntTerm.SInt) ]
            (Logic.BoolTerm.or_of
               [
                 Logic.ExtTerm.mk_apps (Logic.ExtTerm.mk_leq ())
                   [ Logic.ExtTerm.mk_var x; Logic.IntTerm.mk_int Z.zero ];
                 Logic.ExtTerm.mk_var
                   (List.random_element_exn ~random_state:rng preds);
               ])
      | 1 ->
          Logic.ExtTerm.mk_apps (Logic.ExtTerm.mk_leq ())
            [ Logic.IntTerm.mk_int Z.one; Logic.IntTerm.mk_int Z.zero ]
      | _ -> random_nnf rng 0
    else
      let k = 1 + Random.State.int rng 3 in
      let args = List.init k ~f:(fun _ -> random_mixed rng (depth - 1)) in
      if Random.State.bool rng then Logic.BoolTerm.and_of args
      else Logic.BoolTerm.or_of args
  in
  let rng = Random.State.make [| 20261026 |] in
  let differ = ref 0 and small = ref 0 and small_named = ref 0 and big_named = ref 0 in
  for i = 1 to 3000 do
    let t = if i % 2 = 0 then random_mixed rng 6 else random_nnf rng 6 in
    let c = C.cnf_size exi_senv uni_senv t in
    if c <> reference t then incr differ;
    let _, defs, _ = name_it t in
    if c < C.min_multiplying_count then (
      incr small;
      if not (List.is_empty defs) then incr small_named)
    else if not (List.is_empty defs) then incr big_named
  done;
  printf
    "one-pass cnf_size: %d differ of 3000; counts below %d: %d (named: %d); \
     named at or above it: %d\n"
    !differ C.min_multiplying_count !small !small_named !big_named;
  check "one-pass cnf_size equals its definition" (!differ = 0);
  check "no formula counted below the least multiplying count is named"
    (!small_named = 0);
  check "the bound is not vacuous: small formulas were drawn" (!small > 100);
  check "naming happens at or above the bound" (!big_named > 0);
  (* the least multiplying count is reached: [(a1 /\ a2) \/ (b1 /\ .. /\ b4)]
     over negative atoms counts 2 * 4 = 8 and is named *)
  let neg i = Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var (List.nth_exn preds i)) in
  let univ i = Logic.ExtTerm.mk_var (List.nth_exn univs (i mod 2)) in
  let eight =
    Logic.BoolTerm.or_of
      [
        Logic.BoolTerm.and_of [ neg 0; neg 1 ];
        Logic.BoolTerm.and_of
          [ neg 2; neg 3; Logic.BoolTerm.or_of [ neg 0; univ 0 ];
            Logic.BoolTerm.or_of [ neg 1; univ 1 ] ];
      ]
  in
  check "a formula counting 8 is counted 8" (C.cnf_size exi_senv uni_senv eight = 8);
  let _, defs8, _ = name_it eight in
  check "a formula counting 8 is named" (not (List.is_empty defs8));
  (* An operand guarded by the constant [false]: [cnf_size] does not read
     constants, so six such operands of count 4 make the disjunction count
     2 * 4^6 = 8192, over the bound, while the formula is equivalent to its
     two other operands (count 2).  [name_disjunctions] draws no name (its
     rebuild drops the [false] operands before it decides), and
     [name_problem] must return that rebuild rather than the formula, whose
     clausal form would be 8192 clauses. *)
  let false_guarded =
    Logic.BoolTerm.mk_apps (Logic.BoolTerm.mk_and ())
      [
        Logic.BoolTerm.mk_bool false;
        Logic.BoolTerm.and_of
          [ neg 1; neg 2; Logic.BoolTerm.or_of [ neg 3; univ 0 ] ];
      ]
  in
  let guarded_out =
    Logic.BoolTerm.or_of
      ([ Logic.ExtTerm.mk_var (List.hd_exn preds);
         Logic.BoolTerm.and_of [ neg 1; neg 2 ] ]
      @ List.init 6 ~f:(fun _ -> false_guarded))
  in
  let count_in = C.cnf_size exi_senv uni_senv guarded_out in
  check "false-guarded operands still count" (count_in = 8192);
  List.iter [ false; true ] ~f:(fun by_size ->
      let input = problem [ guarded_out ] in
      let r, n, out = C.name_problem ~by_size ~bound:1000 input in
      let fs = Set.to_list (PCSP.Problem.formulas_of out) in
      let tag = sprintf "(by_size=%b)" by_size in
      check ("false-guarded: no name drawn " ^ tag) (r = 0 && n = 0);
      check ("false-guarded: one formula, its count 2 " ^ tag)
        (match fs with
        | [ (_, t) ] -> C.cnf_size exi_senv uni_senv t = 2
        | _ -> false);
      check ("false-guarded: equivalent to the formula " ^ tag)
        (match fs with
        | [ (_, t) ] ->
            List.for_all all_envs ~f:(fun env ->
                Bool.equal
                  (eval env Map.Poly.empty t)
                  (eval env Map.Poly.empty guarded_out))
        | _ -> false));
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
