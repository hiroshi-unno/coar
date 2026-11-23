(* Does merging the defining clauses of a predicate before it is resolved away
 * ([preprocessor.elimination.merge_definitions], [PvarEliminator.MergeDefs]) keep
 * its contract, and does it keep the elimination of nested conditionals
 * polynomial?
 *
 * The merge turns clauses whose atoms carry the same predicates with the
 * same signs into one clause over fresh argument variables, with one
 * disjunction per input clause (its argument equations and its pure part) as
 * a conjunction in the pure part.  It must be equivalent to the conjunction
 * of its inputs for every interpretation of the predicates.
 *
 * Checked:
 * - on 400 random groups of clauses over Boolean-argument unknowns with one
 *   skeleton (whose predicates Z3 quantifies over directly: an unknown [P] over
 *   the Booleans is [lambda a. (a /\ P1) \/ (not a /\ P0)] for two Boolean
 *   constants left free), the merged clause is equivalent to the conjunction
 *   of the group, asked of Z3 as a validity; a mutant that joins the clauses'
 *   parts by a disjunction instead of a conjunction is caught on some group,
 *   so the check can fail;
 * - on 150 random groups of two or three clauses over integer arguments drawn
 *   from [x], [y], [x + 1], [y + 1], [x + y] and [0] (the predicates read as
 *   free arrays of Booleans), the merged clause is equivalent to the group
 *   wherever Z3 decides it (never refuted, at least 100 proved), and the
 *   generalisation keeps a compound argument (a column of applications of one
 *   function symbol, generalised argument by argument) on some group;
 * - on 200 random problems eliminated with the threshold unbounded (as the
 *   refinement-type checker eliminates), with the merge on: the result has the
 *   input's verdict, every formula of it follows from the input, the merge
 *   acts on at least ten problems (each clause is drawn as two or three
 *   copies of one skeleton, so that predicates have several definitions), and
 *   a model of the result completed by the recorded definitions solves the
 *   input, unless the same elimination without the merge fails the same way,
 *   which is reported apart as not the merge's doing;
 * - on the family of nested conditionals [nested n] (a two-path definition of
 *   [R_i] at each level, its result used by the next level's condition, as a
 *   two-branch function called inside nested [if]s generates), the
 *   resolvents built grow at most linearly in [n] with the merge (at most
 *   [6 n + 6] up to [n = 12]) while without it they grow geometrically (at
 *   least [2^(n-1)] at [n = 6, 8]; 107 and 323 when written); with and
 *   without the merge the clauses left at [n = 4] are equivalent, and the satisfiable and unsatisfiable
 *   members keep their verdicts.
 *
 * VERBOSE=1 turns on the eliminator's trace.
 *
 *   dune build test/merge_definitions.exe && ./_build/default/test/merge_definitions.exe *)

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

let make_eliminator ~threshold ~merge =
  let module E =
    PE.Make
      ((val if Option.is_some (Sys.getenv "VERBOSE") then
              Common.Debug.Config.enable
            else Common.Debug.Config.disable))
      (struct
        let resolution_threshold = threshold
        let resolution_complete_max_clauses = 0
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = true
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = true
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
        let merge_definitions = merge
      end)
  in
  ( (fun pcsp -> E.elim_pvs pcsp),
    fun () ->
      let n = !(E.resolvents_normalised ()) in
      E.resolvents_normalised () := 0;
      n )

(* ---------- Boolean-argument unknowns, decided by Z3 ---------- *)

let bs = T_bool.SBool
let lbool = Logic.ExtTerm.of_old_sort bs
let names = [| "P"; "Q"; "R"; "S" |]
let pv i = Ident.Pvar names.(i)
let bvar x = Term.mk_var (Ident.Tvar x) bs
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

let rec pure depth =
  if depth = 0 || Random.int 3 = 0 then lit (pick vars) (Random.bool ())
  else
    let parts = List.init (2 + Random.int 2) ~f:(fun _ -> pure (depth - 1)) in
    if Random.bool () then Formula.and_of parts else Formula.or_of parts

let is_unknown x = Array.mem names (Ident.name_of_tvar x) ~equal:String.equal

let term_vars phi =
  Set.to_list (Formula.term_sort_env_of phi)
  |> List.filter ~f:(fun (x, _) -> not (is_unknown x))

let const n b = Ident.Tvar (sprintf "%s_%d" n (if b then 1 else 0))

let psub =
  Array.to_list names
  |> List.map ~f:(fun n ->
      let c b = Formula.of_bool_var (const n b) in
      let a = Ident.Tvar "arg#" in
      let fa = Formula.of_bool_var a in
      ( Ident.Pvar n,
        ( [ (a, bs) ],
          Formula.or_of
            [
              Formula.and_of [ fa; c true ];
              Formula.and_of [ Formula.mk_neg fa; c false ];
            ] ) ))
  |> Map.Poly.of_alist_exn

(* a formula closed universally over its term variables, its unknowns
   replaced by their encodings *)
let enc phi =
  Formula.mk_forall_if_bounded (term_vars phi) (Formula.subst_preds psub phi)

let fenv = Map.Poly.empty
let valid phi = Z3Smt.Z3interface.is_valid ~id:None fenv phi

(* ---------- the merge itself ---------- *)

let barg () =
  match Random.int 5 with
  | 0 -> T_bool.mk_true ()
  | 1 -> T_bool.mk_false ()
  | _ -> bvar (pick vars)

let batom i = Atom.mk_pvar_app (pv i) [ bs ] [ barg () ]

let vars_list = Array.to_list vars

let random_clause () : ClauseOld.t =
  let ps = Set.Poly.of_list [ batom 0 ] in
  let ns = Set.Poly.of_list [ batom 1; batom 1; batom 2 ] in
  let phi = pure 2 in
  let senv =
    Map.Poly.of_alist_exn
      (List.map vars_list ~f:(fun x -> (Ident.Tvar x, lbool)))
  in
  (senv, ps, ns, phi)

let clause_formula cl = snd (ClauseOld.to_formula cl)

let merge_groups () =
  Random.init 20261019;
  let tried = ref 0 and caught = ref 0 in
  for _ = 1 to 400 do
    let c0 = random_clause () in
    let key = PE.MergeDefs.skeleton c0 in
    let rest =
      List.init (2 + Random.int 2) ~f:(fun _ -> random_clause ())
      |> List.filter ~f:(fun c -> Stdlib.(PE.MergeDefs.skeleton c = key))
    in
    if not (List.is_empty rest) then begin
      incr tried;
      let group = c0 :: rest in
      let ((_, _, _, mphi) as merged) = PE.MergeDefs.merge group in
      let conj = Formula.and_of (List.map group ~f:(fun c -> enc (clause_formula c))) in
      check "the merged clause is equivalent to the group"
        (valid (Formula.mk_iff conj (enc (clause_formula merged))));
      (* the mutant: the per-clause parts joined by a disjunction *)
      let mutant =
        let s, p, n, _ = merged in
        (s, p, n, Formula.or_of (Formula.conjuncts_list_of mphi))
      in
      if not (valid (Formula.mk_iff conj (enc (clause_formula mutant)))) then
        incr caught
    end
  done;
  printf "merge: %d groups merged, the disjunction mutant caught on %d\n"
    !tried !caught;
  check "at least 100 groups were merged" (!tried >= 100);
  check "the mutant is caught on some group" (!caught > 0)

(* ---------- the merge over integer arguments with compound terms ---------- *)

(* Integer arguments drawn from [x], [y], [x + 1], [y + 1], [x + y] and [0],
   so that a column of applications of one function symbol is generalised
   argument by argument.  The predicates are read as arrays of Booleans left
   free, so a validity is over every interpretation. *)
let int_s0 = T_int.SInt
let ivar0 x = Term.mk_var (Ident.Tvar x) int_s0

let iarg () =
  match Random.int 6 with
  | 0 -> ivar0 "x"
  | 1 -> ivar0 "y"
  | 2 -> T_int.mk_add (ivar0 "x") (T_int.mk_int Z.one)
  | 3 -> T_int.mk_add (ivar0 "y") (T_int.mk_int Z.one)
  | 4 -> T_int.mk_add (ivar0 "x") (ivar0 "y")
  | _ -> T_int.mk_int Z.zero

let iatom p n = Atom.mk_pvar_app (Ident.Pvar p) (List.init n ~f:(fun _ -> int_s0)) (List.init n ~f:(fun _ -> iarg ()))

let ipure () =
  let lit () =
    let a = iarg () and b = iarg () in
    match Random.int 3 with 0 -> Formula.leq a b | 1 -> Formula.eq a b | _ -> Formula.neq a b
  in
  Formula.or_of (List.init (1 + Random.int 2) ~f:(fun _ -> lit ()))

let iclause () : ClauseOld.t =
  let lint0 = Logic.ExtTerm.of_old_sort int_s0 in
  ( Map.Poly.of_alist_exn [ (Ident.Tvar "x", lint0); (Ident.Tvar "y", lint0) ],
    Set.Poly.of_list [ iatom "IP" 2 ],
    Set.Poly.of_list [ iatom "IQ" 1 ],
    ipure () )

let encode_atom = function
  | Atom.App (Predicate.Var (Ident.Pvar p, sargs), args, _) ->
      let sort =
        List.fold_right sargs ~init:T_bool.SBool ~f:(fun s acc ->
            T_array.mk_array_sort s acc)
      in
      let arr = Term.mk_var (Ident.Tvar ("arr_" ^ p)) sort in
      Formula.eq (T_array.mk_select_app arr args) (T_bool.mk_true ())
  | a -> Formula.mk_atom a

let iclosure ((_, ps, ns, phi) : ClauseOld.t) =
  let body =
    Formula.or_of
      (List.map (Set.to_list ps) ~f:encode_atom
      @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (encode_atom a))
      @ [ phi ])
  in
  let fv =
    Set.to_list (Formula.term_sort_env_of body)
    |> List.filter ~f:(fun (x, _) ->
           not (String.is_prefix (Ident.name_of_tvar x) ~prefix:"arr_"))
  in
  Formula.forall fv body

let merge_int_groups () =
  Random.init 20261021;
  let eq = ref 0 and unk = ref 0 and descended = ref 0 in
  for _ = 1 to 150 do
    let group = List.init (2 + Random.int 2) ~f:(fun _ -> iclause ()) in
    let ((_, mps, mns, _) as merged) = PE.MergeDefs.merge group in
    if
      Set.exists (Set.union mps mns) ~f:(fun a ->
          let _, _, args, _ = Atom.let_pvar_app a in
          List.exists args ~f:(function Term.FunApp _ -> true | _ -> false))
    then incr descended;
    let query =
      Formula.mk_neg
        (Formula.mk_iff
           (Formula.and_of (List.map group ~f:iclosure))
           (iclosure merged))
    in
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ query ]
    with
    | `Unsat -> incr eq
    | `Sat _ -> check "an integer merge is equivalent to its group" false
    | _ -> incr unk
  done;
  printf
    "merge over integers: %d of 150 groups proved equivalent, %d undecided, \
     %d with a compound argument kept in the merged atoms\n"
    !eq !unk !descended;
  check "most integer groups are proved equivalent" (!eq >= 100);
  check "the generalisation descends into a compound column on some group"
    (!descended > 0)

(* ---------- random problems eliminated with the threshold unbounded ---------- *)

let app i x = Formula.mk_atom (Atom.mk_pvar_app (pv i) [ bs ] [ bvar x ])

(* two or three clauses over the same predicates with the same signs (each
   with arguments and a pure part of its own; usually a definition), so that a predicate often has
   several definitions of one skeleton, as a definition per path does *)
let formulas () =
  let negs = List.init (Random.int 3) ~f:(fun _ -> Random.int 4) in
  let pos = if Random.int 6 = 0 then None else Some (Random.int 4) in
  List.init (2 + Random.int 2) ~f:(fun _ ->
      Formula.nnf_of
      @@ Formula.or_of
           (List.map negs ~f:(fun i -> Formula.mk_neg (app i (pick vars)))
           @ [ Formula.mk_neg (pure 2) ]
           @ Option.to_list (Option.map pos ~f:(fun i -> app i (pick vars)))))

let problem_of phis =
  let params = PCSP.Params.make exi_senv in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.of_list
       (List.map phis ~f:(fun phi ->
            (Map.Poly.of_alist_exn (term_vars phi), phi))))

let encoded pcsp = List.map (Set.to_list (PCSP.Problem.old_formulas_of pcsp)) ~f:enc

let sat_of pcsp =
  Z3Smt.Z3interface.check_sat ~id:None fenv [ Formula.and_of (encoded pcsp) ]

let is_sat pcsp =
  match sat_of pcsp with `Sat _ -> Some true | `Unsat -> Some false | _ -> None

let solution_of_model senv model =
  let value x =
    List.find_map model ~f:(fun ((y, _), v) ->
        if Ident.tvar_equal x y then v else None)
    |> function
    | Some t -> T_bool.is_true t
    | None -> false
  in
  Map.Poly.mapi senv ~f:(fun ~key ~data:_ ->
      let n = Ident.name_of_tvar key in
      let c b = Logic.BoolTerm.mk_bool (value (const n b)) in
      let a = Ident.Tvar "arg#" in
      let la = Logic.Term.mk_var a in
      Logic.Term.mk_lambda
        [ (a, lbool) ]
        (Logic.BoolTerm.or_of
           [
             Logic.BoolTerm.and_of [ la; c true ];
             Logic.BoolTerm.and_of [ Logic.BoolTerm.neg_of la; c false ];
           ]))

let valid_logic uni_senv phi =
  Z3Smt.Z3interface.is_valid ~id:None fenv
    (Logic.ExtTerm.to_old_fml exi_senv uni_senv phi)

(* [Some holds]: whether a model of the result, completed by the recorded
   definitions (an unknown nothing accounts for gets [true]), solves the
   input; [None] when the result is unsatisfiable or an unknown was resolved
   away without a definition *)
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
              Some (PCSP.Problem.check_valid valid_logic pcsp sol)
            else Some false
        | _ -> Some false)
    | _ -> None

(* Replay the actual five-clause failure saved from this check's first run
   (made while repairing the predicate-elimination blow-up), without depending on the subsequently changed random generator. *)
let historical_completion () =
  let x = lit "x" true and y = lit "y" true and z = lit "z" true in
  let neg = Formula.mk_neg in
  let r a = app 2 a and q a = app 1 a and sp a = app 3 a in
  let phis =
    [ Formula.or_of [ neg (r "z"); neg (r "x");
                      Formula.and_of [ neg y; x; x ]; r "y" ];
      Formula.or_of [ neg y; neg x; z; y; neg x; neg x; neg z; q "z" ];
      Formula.or_of [ x; sp "x" ];
      Formula.or_of [ neg (sp "y"); neg (sp "z"); neg y; z;
                      Formula.and_of [ neg x; x; neg z ]; neg x ];
      Formula.or_of [ neg (sp "x"); y; sp "y" ] ]
  in
  printf "Boolean model true prints as %S\n%!" (Term.str_of (T_bool.mk_true ()));
  let known = solution_of_model exi_senv
      [ ((const "S" false, bs), Some (T_bool.mk_true ())) ] in
  let needs_true = problem_of
      [ Formula.mk_atom (Atom.mk_pvar_app (pv 3) [ bs ] [ T_bool.mk_false () ]) ] in
  check "a true Boolean model bit is read as true"
    (PCSP.Problem.check_valid valid_logic needs_true known);
  List.iter [ true; false ] ~f:(fun merge ->
      let elim, _ = make_eliminator ~threshold:Int.max_value ~merge in
      let pcsp = problem_of phis in
      let (e, _, resolved, without), res = elim pcsp in
      let restored = completes pcsp e resolved without res in
      printf "historical merge=%b input_sat=%s recovery=%s\n%!" merge
        (Option.value_map (is_sat pcsp) ~default:"unknown" ~f:Bool.to_string)
        (Option.value_map restored ~default:"unchecked" ~f:Bool.to_string);
      check "the historical five-clause input is satisfiable" (Option.value (is_sat pcsp) ~default:false);
      check "the historical completed model solves its input"
        (Option.value restored ~default:false))

let random_problems () =
  Random.init 20261020;
  let elim, count = make_eliminator ~threshold:Int.max_value ~merge:true in
  let elim_off, count_off =
    make_eliminator ~threshold:Int.max_value ~merge:false
  in
  let fewer = ref 0 and recovered = ref 0 and not_recovered = ref 0 in
  let not_recovered_off = ref 0 and not_recovered_both = ref 0 in
  let fired = ref 0 in
  for _ = 1 to 200 do
    let phis = List.concat (List.init (3 + Random.int 3) ~f:(fun _ -> formulas ())) in
    let pcsp = problem_of phis in
    let input_enc = Formula.and_of (encoded pcsp) in
    let verdict0 = is_sat pcsp in
    let m0 = Atomic.get PE.MergeDefs.groups_merged in
    let (e, _, resolved, without), res = elim pcsp in
    if Atomic.get PE.MergeDefs.groups_merged > m0 then incr fired;
    let n_on = count () in
    let (e_off, _, resolved_off, without_off), res_off = elim_off pcsp in
    let n_off = count_off () in
    (match completes pcsp e_off resolved_off without_off res_off with
    | Some false -> incr not_recovered_off
    | _ -> ());
    if n_on < n_off then incr fewer;
    let v = is_sat res in
    check "the result with the merge has the input's verdict"
      (Option.is_none verdict0 || Option.is_none v || Stdlib.(verdict0 = v));
    List.iter (encoded res) ~f:(fun psi ->
        check "a formula of the result follows from the input"
          (valid (Formula.mk_imply input_enc psi)));
    match completes pcsp e resolved without res with
    | Some true -> incr recovered
    | Some false when Stdlib.(completes pcsp e_off resolved_off without_off res_off = Some false) ->
        (* the same elimination without the merge fails the same way: not
           the merge's doing (see the report line below) *)
        incr not_recovered_both
    | Some false ->
        incr not_recovered;
        if Option.is_some (Sys.getenv "SHOW") then (
          printf "--- not completed, input:\n";
          List.iter phis ~f:(fun f -> print_endline (Formula.str_of f));
          printf "--- result:\n";
          Set.iter (PCSP.Problem.old_formulas_of res) ~f:(fun f ->
              print_endline (Formula.str_of f)))
    | None -> ()
  done;
  printf
    "random problems: not completed without the merge: %d; not completed \
     with and without it: %d\n"
    !not_recovered_off !not_recovered_both;
  printf
    "random problems: the merge built fewer resolvents on %d of 200; \
     completed into a solution of the input: %d (not: %d)\n"
    !fewer !recovered !not_recovered;
  printf "random problems: the merge acted on %d of 200\n" !fired;
  check "the merge acts on at least ten problems" (!fired >= 10);
  check "every completed model solves the input" (!not_recovered = 0)

(* ---------- nested conditionals ---------- *)

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let iv n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)

let iapp name args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar name)
       (List.map args ~f:(fun _ -> int_s))
       args)

(* level [i]: [R_i] is defined once per path of [if x >= i then x else i],
   from the previous level's [Q_(i-1)]; [Q_i] reads [R_i]'s result.  Without
   the merge every elimination of an [R_i] duplicates the clauses defining
   [Q_i], and every later level inherits the duplicates.  [sat] chooses the
   goal: [Q_n(x) => x >= lo] with every [x >= lo] in [Q_0] (satisfiable), or
   [Q_n(x) => x >= lo + 1] (unsatisfiable). *)
let nested ~sat n =
  let lo = -5 in
  let q i = sprintf "Q%d" i and r i = sprintf "R%d" i in
  let senv =
    Map.Poly.of_alist_exn
      (List.init (n + 1) ~f:(fun i ->
           (Ident.Tvar (q i), Logic.Sort.mk_fun [ lint; lbool ]))
      @ List.init n ~f:(fun i ->
          (Ident.Tvar (r (i + 1)), Logic.Sort.mk_fun [ lint; lint; lbool ])))
  in
  let x = iv "x" and y = iv "y" in
  let fact = Formula.mk_imply (Formula.geq x (num lo)) (iapp (q 0) [ x ]) in
  let level i =
    [
      Formula.mk_imply
        (Formula.and_of [ iapp (q (i - 1)) [ x ]; Formula.geq x (num i) ])
        (iapp (r i) [ x; x ]);
      Formula.mk_imply
        (Formula.and_of [ iapp (q (i - 1)) [ x ]; Formula.lt x (num i) ])
        (iapp (r i) [ x; num i ]);
      Formula.mk_imply
        (Formula.and_of [ iapp (r i) [ x; y ]; Formula.geq y x ])
        (iapp (q i) [ x ]);
    ]
  in
  let goal =
    Formula.mk_imply (iapp (q n) [ x ])
      (Formula.geq x (num (if sat then lo else lo + 1)))
  in
  let phis =
    List.map ~f:Formula.nnf_of
      ((fact :: List.concat (List.init n ~f:(fun i -> level (i + 1)))) @ [ goal ])
  in
  let params = PCSP.Params.make senv in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.of_list
       (List.map phis ~f:(fun phi ->
            ( Map.Poly.of_alist_exn (Set.to_list (Formula.term_sort_env_of phi)),
              phi ))))

let closed_conj pcsp =
  Formula.and_of
    (List.map (Set.to_list (PCSP.Problem.old_formulas_of pcsp)) ~f:(fun phi ->
         Formula.mk_forall_if_bounded
           (Set.to_list (Formula.term_sort_env_of phi))
           phi))

let nested_family () =
  let elim, count = make_eliminator ~threshold:Int.max_value ~merge:true in
  let elim_off, count_off =
    make_eliminator ~threshold:Int.max_value ~merge:false
  in
  List.iter [ 2; 4; 6; 8; 10; 12 ] ~f:(fun n ->
      List.iter [ true; false ] ~f:(fun sat ->
          let _, res = elim (nested ~sat n) in
          let built = count () in
          printf "nested %d (%s): %d resolvents with the merge, %d unknowns left\n"
            n (if sat then "sat" else "unsat") built (PCSP.Problem.num_pvars res);
          check (sprintf "nested %d: linear with the merge" n) (built <= (6 * n) + 6);
          check (sprintf "nested %d: every unknown eliminated" n)
            (PCSP.Problem.num_pvars res = 0);
          check
            (sprintf "nested %d (%s): verdict kept" n
               (if sat then "sat" else "unsat"))
            (Bool.equal (valid (closed_conj res)) sat)));
  List.iter [ 6; 8 ] ~f:(fun n ->
      let _ = elim_off (nested ~sat:true n) in
      let built = count_off () in
      printf "nested %d without the merge: %d resolvents\n" n built;
      check
        (sprintf "nested %d: without the merge the resolvents grow geometrically" n)
        (built >= 1 lsl (n - 1)));
  List.iter [ true; false ] ~f:(fun sat ->
      let _, on = elim (nested ~sat 4) in
      let _, off = elim_off (nested ~sat 4) in
      check "nested 4: the clauses left with and without the merge are equivalent"
        (valid (Formula.mk_iff (closed_conj on) (closed_conj off))))

(* Scalar freshening must leave the independent symbol namespaces intact. *)
let scope_controls () =
  let si = T_int.SInt in
  let x = Ident.Tvar "merge_scope_x" in
  let vx = Term.mk_var x si in
  let p = Ident.Pvar "merge_scope_P" in
  let uni = Map.Poly.singleton x (Logic.ExtTerm.of_old_sort si) in
  let num n = T_int.mk_int (Z.of_int n) in
  let atom pred arg = Atom.mk_pvar_app pred [si] [arg] in
  let clause pred phi = uni,Set.Poly.singleton (atom pred vx),Set.Poly.empty,phi in
  let fx = Term.mk_fvar_app x [si] si [num 0] in
  let unsafe_group = List.map [0;1] ~f:(fun n -> clause p (Formula.eq fx (num n))) in
  let originals = Set.Poly.of_list unsafe_group in
  check "merge groups retain independent function heads"
    (Set.equal originals (PE.MergeDefs.merge_groups originals));
  let refuses group = try ignore (PE.MergeDefs.merge group); false
    with PE.MergeDefs.Unsafe_scalar_freshening -> true in
  check "direct merge explicitly refuses independent function freshening"
    (refuses unsafe_group);
  let same_name = Ident.tvar_to_pvar x in
  let group = List.map [0;1] ~f:(fun n -> clause same_name (Formula.eq vx (num n))) in
  let _, heads, _, _ = PE.MergeDefs.merge group in
  check "scalar freshening preserves a same-spelled predicate head"
    (Set.for_all heads ~f:(fun a -> Stdlib.(Atom.pvar_of a = same_name)));
  let shadow = Formula.mk_forall [(x,T_bool.SBool)] (Formula.eq vx (num 0)) in
  let shadow_group = [clause p shadow;clause p (Formula.eq vx (num 1))] in
  check "direct merge refuses a differently sorted shadowing binder"
    (refuses shadow_group);
  let originals = Set.Poly.of_list shadow_group in
  check "merge groups retain a differently sorted shadowing binder"
    (Set.equal originals (PE.MergeDefs.merge_groups originals));
  let scalar_group = List.map [0;1] ~f:(fun n -> clause p (Formula.eq vx (num n))) in
  let result = PE.MergeDefs.merge_groups (Set.Poly.of_list scalar_group) in
  check "ordinary scalar groups still merge" (Set.length result = 1)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then
    scope_controls ()
  else if Array.exists (Sys.get_argv ()) ~f:(String.equal "--historical-completion") then
    historical_completion ()
  else (
    scope_controls ();
    merge_groups ();
    merge_int_groups ();
    random_problems ();
    nested_family ();
    historical_completion ());
  printf "merge_definitions: %d ok, %d failed\n" !ok !bad;
  printf "merge_definitions: %s\n" (if !bad = 0 then "ok" else "FAILED");
  if !bad > 0 then exit 1
