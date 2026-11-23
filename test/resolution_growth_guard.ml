(* Does the size guard on threshold resolution
 * ([preprocessor.elimination.max_growth], [PvarEliminator.resolution_max_growth])
 * keep its contract?
 *
 * The guard keeps an unknown out of resolution when resolving it away is
 * predicted to grow the clause set's node size by more than a bound, decided
 * from the sizes of the clauses the unknown occurs in before anything is
 * built.  Leaving an unknown in place must never change the answer, and the
 * definitions recorded for the unknowns still eliminated must still complete
 * a solution of what is left into a solution of the input.
 *
 * Checked, on 200 random problems over Boolean-argument unknowns (whose
 * satisfiability Z3 decides directly: an unknown [P] over the Booleans is
 * [lambda a. (a /\ P1) \/ (not a /\ P0)] for two Boolean constants), each run
 * with the guard off and at bounds 0, 20 and 80:
 * - the guard refuses a step in at least ten runs, so the rest is not vacuous;
 * - the eliminated unknowns with the guard are counted against those without
 *   it; this is reported and not asserted, since keeping one unknown can leave
 *   another with fewer occurrences and so eliminable where it was not;
 * - every formula of the guarded result is implied by the input, for every
 *   interpretation of the unknowns;
 * - the input, the unguarded result and the guarded result are all
 *   satisfiable or all unsatisfiable;
 * - when a result is satisfiable and no unknown was resolved away without a
 *   definition, a model Z3 gives for the unknowns it keeps, completed as the
 *   preprocessor completes a solution (an unknown no clause applies any more
 *   and no elimination accounted for gets [true], then the recorded
 *   definitions are closed), satisfies every formula of the input; the
 *   unguarded run is checked the same way as a control.  An unknown the guard
 *   keeps can vanish later without a definition (another unknown's one-sided
 *   assignment satisfies all its clauses), and the definitions that apply it
 *   are then completed only through that default.
 * And on generated chains of 8, 10 and 12 points where each definition
 * re-applies every earlier one at a variable of its own (point [k] defined by
 * a pure part and applications of points [0 .. k-1], the last point used by
 * an unknown with a self-loop that no elimination removes), the largest clause
 * the elimination leaves at least triples per two points with the guard off,
 * grows by less than half per two points with it on at 400, and is under a
 * tenth of the unguarded one at twelve points.
 *
 * SHOW=1 prints each problem's index and the problems whose completion fails;
 * FOCUS=n runs only problem [n]; VERBOSE=1 turns on the eliminator's trace.
 *
 *   dune build test/resolution_growth_guard.exe && ./_build/default/test/resolution_growth_guard.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

(* one elimination, with the guard at [bound] ([None]: off) *)
let eliminate bound pcsp =
  let module E =
    PE.Make
      ((val if Option.is_some (Sys.getenv "VERBOSE") then
              Common.Debug.Config.enable
            else Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 4
        let resolution_complete_max_clauses = 0
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = true
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = false
        let condense_pure_min_side_size = None
        let condense_pure_unknown_free_resolvents = false
        let condense_pure_max_checks = 20_000
        let condense_pure_shape_candidates = false
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
        let condense_pure_max_search_nodes = None
        let condense_pure_memo_failures = false
        let split_seq_reads = false
        let valid_timeout = 2000
        let valid_rlimit = None
        let seq_axiom_rlimit = None
        let valid_fresh_quantified = false
        let valid_memo = false
        let valid_memo_reasks = 4
        let valid_memo_reask_timeout = 500
        let valid_memo_reask_max_disjuncts = Int.max_value
        let valid_warm_reask_ms = None
        let valid_memo_alpha = false
        let valid_defer_pure_min_disjuncts = None
        let seq_axiom_fallback_ms = None
        let seq_axiom_fallback_once = false
        let seq_axiom_fallback_after_refusal_only = false
        let seq_axiom_fallback_charge_build = false
        let split_seq_prefix_over_concat = false
        let guarded_length_only_sequences = false
        let fork_refused_ms = None
        let cvc5_retry_ms = None
        let cvc5_retry_when_no_unknown_left = false
        let subsume_clauses = true
        let tautology_test = true
        let assign_before_cnf = true
        let merge_definitions = false
      end)
  in
  Atomic.set PE.resolution_max_growth bound;
  Atomic.set PE.growth_refusals 0;
  let r =
    Exn.protect
      ~f:(fun () -> E.elim_pvs pcsp)
      ~finally:(fun () -> Atomic.set PE.resolution_max_growth None)
  in
  (r, Atomic.get PE.growth_refusals)

(* ---------- random problems over Boolean-argument unknowns ---------- *)

let bs = T_bool.SBool
let lbool = Logic.ExtTerm.of_old_sort bs
let names = [| "P"; "Q"; "R"; "S"; "T" |]
let pv i = Ident.Pvar names.(i)
let bvar x = Term.mk_var (Ident.Tvar x) bs
let app i x = Formula.mk_atom (Atom.mk_pvar_app (pv i) [ bs ] [ bvar x ])
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

let lit x b =
  let f = Formula.of_bool_var (Ident.Tvar x) in
  if b then f else Formula.mk_neg f

let exi_senv =
  Map.Poly.of_alist_exn
    (Array.to_list
       (Array.map names ~f:(fun n ->
            (Ident.Tvar n, Logic.Sort.mk_fun [ lbool; lbool ]))))

(* pure parts, some of them large, so that the guard has sizes to refuse *)
let rec pure depth =
  if depth = 0 || Random.int 3 = 0 then lit (pick vars) (Random.bool ())
  else
    let parts = List.init (2 + Random.int 3) ~f:(fun _ -> pure (depth - 1)) in
    if Random.bool () then Formula.and_of parts else Formula.or_of parts

let formula () =
  if Random.int 6 = 0 then
    let i = Random.int 5 in
    Formula.or_of [ Formula.mk_neg (app i "x"); pure 2; app i "y" ]
  else
    Formula.nnf_of
    @@ Formula.or_of
         (List.init (Random.int 4) ~f:(fun _ ->
              Formula.mk_neg (app (Random.int 5) (pick vars)))
         @ [ Formula.mk_neg (pure 3) ]
         @ if Random.int 4 = 0 then [] else [ app (Random.int 5) (pick vars) ])

let term_vars phi =
  Set.to_list (Formula.term_sort_env_of phi)
  |> List.filter ~f:(fun (x, _) ->
      not (Array.mem names (Ident.name_of_tvar x) ~equal:String.equal))

let problem_of phis =
  let params = PCSP.Params.make exi_senv in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.of_list
       (List.map phis ~f:(fun phi ->
            (Map.Poly.of_alist_exn (term_vars phi), phi))))

(* an unknown of arity 0 or 1 over the Booleans as a formula over its two
   Boolean constants [N_0] and [N_1] (arity 0: [N_1] alone) *)
let const n b = Ident.Tvar (sprintf "%s_%d" n (if b then 1 else 0))

let encoding senv =
  Map.Poly.to_alist senv
  |> List.map ~f:(fun (x, s) ->
      let n = Ident.name_of_tvar x in
      let c b = Formula.of_bool_var (const n b) in
      match Logic.Sort.args_of s with
      | [] -> (Ident.Pvar n, ([], c true))
      | [ _ ] ->
          let a = Ident.Tvar "arg#" in
          let fa = Formula.of_bool_var a in
          ( Ident.Pvar n,
            ( [ (a, bs) ],
              Formula.or_of
                [
                  Formula.and_of [ fa; c true ];
                  Formula.and_of [ Formula.mk_neg fa; c false ];
                ] ) )
      | _ -> failwith "arity")
  |> Map.Poly.of_alist_exn

(* the formulas of a problem, each closed universally over its term variables
   and with its unknowns replaced by their encodings *)
let encoded pcsp =
  let psub = encoding (PCSP.Problem.senv_of pcsp) in
  Set.to_list (PCSP.Problem.old_formulas_of pcsp)
  |> List.map ~f:(fun phi ->
      Formula.mk_forall_if_bounded (term_vars phi)
        (Formula.subst_preds psub phi))

let fenv = Map.Poly.empty

let sat_of pcsp =
  Z3Smt.Z3interface.check_sat ~id:None fenv [ Formula.and_of (encoded pcsp) ]

let is_sat pcsp =
  match sat_of pcsp with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

(* a solution of the unknowns [senv] reads from a model of the encoding *)
let solution_of_model senv model =
  let value x =
    List.find_map model ~f:(fun ((y, _), v) ->
        if Ident.tvar_equal x y then v else None)
    |> function
    | Some t -> T_bool.is_true t
    | None -> false
  in
  Map.Poly.mapi senv ~f:(fun ~key ~data ->
      let n = Ident.name_of_tvar key in
      let c b = Logic.BoolTerm.mk_bool (value (const n b)) in
      match Logic.Sort.args_of data with
      | [] -> c true
      | [ _ ] ->
          let a = Ident.Tvar "arg#" in
          let la = Logic.Term.mk_var a in
          Logic.Term.mk_lambda
            [ (a, lbool) ]
            (Logic.BoolTerm.or_of
               [
                 Logic.BoolTerm.and_of [ la; c true ];
                 Logic.BoolTerm.and_of [ Logic.BoolTerm.neg_of la; c false ];
               ])
      | _ -> failwith "arity")

let valid uni_senv phi =
  Z3Smt.Z3interface.is_valid ~id:None fenv
    (Logic.ExtTerm.to_old_fml exi_senv uni_senv phi)

let show what pcsp res =
  printf "--- %s, input:\n" what;
  Set.iter (PCSP.Problem.old_formulas_of pcsp) ~f:(fun f ->
      print_endline (Formula.str_of f));
  printf "--- result:\n";
  Set.iter (PCSP.Problem.old_formulas_of res) ~f:(fun f ->
      print_endline (Formula.str_of f))

(* [Some holds] when the result is satisfiable and every unknown it lost has a
   recorded definition: whether a model of the result, completed by the
   definitions as the preprocessor completes a solution, solves the input.
   [None] when the result is not satisfiable, or when an unknown was resolved
   away without a definition (a disjunctive head), which no recovery covers. *)
let completes pcsp elim resolved without res =
  if not (Set.is_empty without) then None
  else
    match sat_of res with
    | `Sat model -> (
        let sol0 = solution_of_model (PCSP.Problem.senv_of res) model in
        let sol0 =
          PCSP.Problem.recover_elimed_params_of_sol
            (PCSP.Problem.args_record_of res)
            sol0
        in
        let recorded =
          Map.Poly.merge
            (Map.Poly.merge elim (PCSP.Problem.sol_for_eliminated_of res)
               ~f:(fun ~key:_ -> function
              | `Left v | `Right v | `Both (v, _) -> Some v))
            (Map.Poly.map ~f:Lazy.force resolved)
            ~f:(fun ~key:_ -> function
              | `Left v | `Right v -> Some v | `Both (_, r) -> Some r)
        in
        (* an unknown of the input that the result no longer applies and no
           elimination accounted for is unconstrained: it gets [true], as the
           preprocessor gives such an unknown a default before the
           definitions are closed *)
        let defs =
          Map.Poly.fold exi_senv ~init:recorded ~f:(fun ~key ~data:_ acc ->
              if Map.Poly.mem acc key || Map.Poly.mem sol0 key then acc
              else
                Map.Poly.set acc ~key
                  ~data:
                    (Logic.Term.mk_lambda
                       [ (Ident.Tvar "arg#", lbool) ]
                       (Logic.BoolTerm.mk_bool true)))
        in
        match PCSP.Problem.extend_sol (PCSP.Problem.Sat sol0) defs with
        | PCSP.Problem.Sat sol ->
            if List.for_all (Map.Poly.keys exi_senv) ~f:(Map.Poly.mem sol) then
              Some (PCSP.Problem.check_valid valid pcsp sol)
            else Some false
        | _ -> Some false)
    | _ -> None

let random_problems () =
  Random.init 20261007;
  let total = 200 in
  let bounds = [ 0; 20; 80 ] in
  let refused = ref 0 and subset = ref 0 and runs = ref 0 and acted = ref 0 in
  let differs = ref 0
  and recovered = ref 0
  and sats = ref 0
  and unsats = ref 0 in
  let not_recovered = ref 0
  and recovered_off = ref 0
  and not_recovered_off = ref 0 in
  for index = 1 to total do
    let phis = List.init (5 + Random.int 6) ~f:(fun _ -> formula ()) in
    let focus = Option.map (Sys.getenv "FOCUS") ~f:Int.of_string in
    if Option.value_map focus ~default:true ~f:(fun f -> f = index) then begin
      if Option.is_some (Sys.getenv "SHOW") then printf "problem %d\n" index;
      let pcsp = problem_of phis in
      let input_enc = Formula.and_of (encoded pcsp) in
      let verdict0 = is_sat pcsp in
      (match verdict0 with
      | Some true -> incr sats
      | Some false -> incr unsats
      | None -> ());
      let (elim_off, _, resolved_off, without_off), res_off =
        fst (eliminate None pcsp)
      in
      (match completes pcsp elim_off resolved_off without_off res_off with
      | Some true -> incr recovered_off
      | Some false ->
          incr not_recovered_off;
          if Option.is_some (Sys.getenv "SHOW") then
            show "unguarded" pcsp res_off
      | None -> ());
      let v_off = is_sat res_off in
      check "the unguarded result has the input's verdict"
        (Option.is_none verdict0 || Option.is_none v_off
        || Stdlib.(verdict0 = v_off));
      List.iter bounds ~f:(fun b ->
          incr runs;
          let ((elim, _, resolved, without), res), n =
            eliminate (Some b) pcsp
          in
          refused := !refused + n;
          if n > 0 then incr acted;
          let keys m = Set.Poly.of_list (Map.Poly.keys m) in
          if
            Set.is_subset
              (Set.union (keys elim) (keys resolved))
              ~of_:(Set.union (keys elim_off) (keys resolved_off))
          then incr subset;
          let v = is_sat res in
          check
            (sprintf "the guarded result (bound %d) has the input's verdict" b)
            (Option.is_none verdict0 || Option.is_none v
            || Stdlib.(verdict0 = v));
          if
            Option.is_some verdict0 && Option.is_some v
            && Stdlib.(verdict0 <> v)
          then incr differs;
          (* every formula left is implied by the input, for every
           interpretation of the unknowns *)
          List.iter (encoded res) ~f:(fun psi ->
              (* the unknowns the input has and the result lost leave no
               constant behind; those the result keeps are the input's *)
              check
                (sprintf
                   "a guarded result's formula (bound %d) follows from the \
                    input"
                   b)
                (Z3Smt.Z3interface.is_valid ~id:None fenv
                   (Formula.mk_imply input_enc psi)));
          (* completing a model of what is left by the recorded definitions *)
          match completes pcsp elim resolved without res with
          | Some true -> incr recovered
          | Some false ->
              incr not_recovered;
              if Option.is_some (Sys.getenv "SHOW") then show "guarded" pcsp res
          | None -> ())
    end
  done;
  printf "random problems: %d (sat %d, unsat %d)\n" total !sats !unsats;
  printf "guarded runs: %d; steps refused by the guard: %d, in %d runs\n" !runs
    !refused !acted;
  printf
    "guarded runs whose eliminated unknowns are among the unguarded run's: %d \
     of %d\n"
    !subset !runs;
  printf "guarded runs whose verdict differs: %d\n" !differs;
  printf
    "satisfiable results completed into a solution of the input: guarded %d \
     (not: %d), unguarded %d (not: %d)\n"
    !recovered !not_recovered !recovered_off !not_recovered_off;
  check
    "every satisfiable guarded result whose eliminated unknowns all have a \
     definition is completed into a solution of the input"
    (!not_recovered = 0);
  check "the guard refuses a step in at least 10 runs" (!acted >= 10);
  check "some problems are satisfiable and some are not"
    (!sats > 0 && !unsats > 0)

(* ---------- the chain where each definition re-applies the earlier ones ---------- *)

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let iv n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let cname k = sprintf "C%d" k

let capp k x =
  Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar (cname k)) [ int_s ] [ x ])

let chain_problem len =
  let senv =
    Map.Poly.of_alist_exn
      (List.init len ~f:(fun k ->
           (Ident.Tvar (cname k), Logic.Sort.mk_fun [ lint; lbool ]))
      @ [ (Ident.Tvar "L", Logic.Sort.mk_fun [ lint; lbool ]) ])
  in
  (* point [k]: C_k(x) <= phi_k(x, y_k) /\ C_j(z_kj) /\ x <= z_kj <= x + 1
     for every j < k: each definition re-applies every earlier point, at its
     own variable, so the applications stay distinct atoms *)
  let def k =
    let y = sprintf "y%d" k in
    let z j = sprintf "z%d_%d" k j in
    Formula.or_of
      (Formula.mk_neg
         (Formula.and_of
            (List.init 6 ~f:(fun j ->
                 Formula.leq
                   (T_int.mk_add (iv y) (num j))
                   (T_int.mk_add (iv "x") (num (k + j))))
            @ List.concat
                (List.init k ~f:(fun j ->
                     [
                       Formula.leq (iv "x") (iv (z j));
                       Formula.leq (iv (z j)) (T_int.mk_add (iv "x") (num 1));
                     ]))))
       :: List.init k ~f:(fun j -> Formula.mk_neg (capp j (iv (z j))))
      @ [ capp k (iv "x") ])
  in
  (* the last point is used by [L], an unknown with a self-loop, which no
     elimination removes, so what the chain's elimination leaves is the
     clause defining [L] from the inlined points *)
  let lapp x =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "L") [ int_s ] [ x ])
  in
  let goal =
    Formula.or_of [ Formula.mk_neg (capp (len - 1) (iv "x")); lapp (iv "x") ]
  in
  let loop =
    Formula.or_of
      [ Formula.mk_neg (lapp (iv "x")); lapp (T_int.mk_add (iv "x") (num 1)) ]
  in
  let bound =
    Formula.or_of
      [ Formula.mk_neg (lapp (iv "x")); Formula.geq (iv "x") (num (-1000)) ]
  in
  let phis = goal :: loop :: bound :: List.init len ~f:def in
  let params = PCSP.Params.make senv in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.of_list
       (List.map phis ~f:(fun phi ->
            ( Map.Poly.of_alist_exn (Set.to_list (Formula.term_sort_env_of phi)),
              phi ))))

let largest pcsp =
  Set.fold (PCSP.Problem.old_formulas_of pcsp) ~init:0 ~f:(fun m phi ->
      Int.max m (Formula.ast_size phi))

let chain () =
  let bound = 400 in
  let sizes =
    List.map [ 8; 10; 12 ] ~f:(fun len ->
        let pcsp = chain_problem len in
        let input = largest pcsp in
        let (_, off), _ = eliminate None pcsp in
        let (_, on), n = eliminate (Some bound) pcsp in
        let l_off = largest off and l_on = largest on in
        printf
          "chain of %d points: largest input formula %d nodes; largest after \
           the elimination %d off, %d with the guard at %d (%d steps refused, \
           %d unknowns kept)\n"
          len input l_off l_on bound n
          (PCSP.Problem.num_pvars on);
        check (sprintf "the guard refuses a step on the chain of %d" len) (n > 0);
        (l_off, l_on))
  in
  match sizes with
  | [ (off8, on8); (off10, on10); (off12, on12) ] ->
      (* off: the copies of the first points double with each point added;
         on: once the definitions reach the bound they stay named, so two
         more points add about as much as two more input clauses *)
      check
        "without the guard the largest clause at least triples per two points"
        (off10 >= 3 * off8 && off12 >= 3 * off10);
      check
        "with the guard the largest clause grows by less than half per two \
         points"
        (2 * on10 <= 3 * on8 && 2 * on12 <= 3 * on10);
      check
        "with the guard the largest clause at twelve points is under a tenth \
         of the unguarded one"
        (10 * on12 < off12)
  | _ -> assert false

(* API-level scope check: unlike a parsed input, a directly constructed
   solution need not have registered its names with Ident. Restoring an
   irrelevant argument must not change which retained argument the body reads.
   The expected truth values below come directly from the original relation
   P(a,b) = (a = 0), independently of the restoration implementation. *)
let recovery_scope () =
  List.iter [ false; true ] ~f:(fun collision ->
      let retained =
        Ident.Tvar
          (if collision then
             Ident.default_tvar_prefix
             ^ Int.to_string (Atomic.get Ident.tvar_count)
           else "recovery_retained_argument")
      in
      let key = Ident.Tvar "RecoveryScopeP" in
      let reduced =
        Logic.Term.mk_lambda [ (retained, lint) ]
          (Logic.BoolTerm.eq_of lint (Logic.Term.mk_var retained)
             (Logic.IntTerm.mk_int Z.zero))
      in
      let restored =
        PCSP.Problem.recover_elimed_params_of_sol
          (Map.Poly.singleton (Ident.tvar_to_pvar key)
             ([| true; false |], [ lint; lint ]))
          (Map.Poly.singleton key reduced)
        |> fun sol -> Map.Poly.find_exn sol key
      in
      let label = if collision then "next-name collision" else "ordinary control" in
      List.iter [ (0, 1, true); (1, 0, false) ] ~f:(fun (a, b, expected) ->
          let applied =
            Logic.Term.mk_apps restored
              (List.map [ a; b ] ~f:(fun n -> Logic.IntTerm.mk_int (Z.of_int n)))
            |> Logic.ExtTerm.subst Map.Poly.empty
            |> Logic.ExtTerm.to_old_fml Map.Poly.empty Map.Poly.empty
          in
          let claim = if expected then applied else Formula.mk_neg applied in
          check
            (sprintf "argument recovery %s: P(%d,%d) = %b" label a b expected)
            (Z3Smt.Z3interface.is_valid ~id:None fenv claim)));
  (* Reservation controls do not ask Z3 to interpret deliberately open API
     terms. They check precisely which name the added binder may use. *)
  List.iter [ "unused retained"; "free variable"; "function head"; "body binder" ]
    ~f:(fun kind ->
      let occupied =
        Ident.Tvar (Ident.default_tvar_prefix
          ^ Int.to_string (Atomic.get Ident.tvar_count))
      in
      let retained =
        if String.equal kind "unused retained" then occupied
        else Ident.Tvar "recovery_existing_argument"
      in
      let body =
        match kind with
        | "free variable" -> Logic.Term.mk_var occupied
        | "function head" ->
            Logic.Term.mk_var_app occupied [ Logic.Term.mk_var retained ]
        | "body binder" ->
            Logic.BoolTerm.mk_forall [ (occupied, lint) ]
              (Logic.BoolTerm.mk_bool true)
        | _ -> Logic.BoolTerm.mk_bool true
      in
      let key = Ident.Tvar "RecoveryScopeReserved" in
      let restored =
        PCSP.Problem.recover_elimed_params_of_sol
          (Map.Poly.singleton (Ident.tvar_to_pvar key)
             ([| true; false; false |], [ lint; lint; lint ]))
          (Map.Poly.singleton key
             (Logic.Term.mk_lambda [ (retained, lint) ] body))
        |> fun sol -> Map.Poly.find_exn sol key
      in
      let params, _ = Logic.Term.let_lam restored in
      let added = List.drop params 1 |> List.map ~f:fst in
      check ("argument recovery reserves " ^ kind)
        (List.for_all added ~f:(fun x -> not (Ident.tvar_equal x occupied)));
      check ("argument recovery added parameters are distinct: " ^ kind)
        (Set.length (Set.Poly.of_list added) = List.length added))

let () =
  if Array.mem (Sys.get_argv ()) "--recovery-scope-only" ~equal:String.equal then
    recovery_scope ()
  else (
    random_problems ();
    chain ());
  printf "resolution_growth_guard: %d ok, %d failed\n" !ok !bad;
  printf "resolution_growth_guard: %s\n" (if !bad = 0 then "ok" else "FAILED");
  if !bad > 0 then exit 1
