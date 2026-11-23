(* Does naming the quantified premises of an input ([PCSP.Parser.premise_definitions], behind
 * PCSat's [name_quantified_premises]) keep satisfiability both ways, and are the fresh unknowns
 * kept from predicate elimination?
 *
 * Random problems over Boolean variables only, so that every quantifier ranges over two values
 * and satisfiability is decided by enumerating every interpretation of the unknowns (two of
 * arity one, one nullary) and of the fresh ones:
 * - every solution of the named problem, restricted to the old unknowns, solves the old problem;
 * - when the old problem has a solution, the named problem has one;
 * - each fresh unknown is applied where the premise stood and defined by one assertion
 *   [forall ys. premise => P(ys)], its free variables all bound;
 * - two mutants of the definitions are told apart: dropping them breaks the first property,
 *   reversing them ([P => premise]) breaks the second (or the first);
 * - the elimination ([PvarEliminator.elim_pvs]) given the fresh unknowns as [bpvs]
 *   ([PCSP.Parser.premise_unknowns_of]) eliminates none of them, and without them eliminates
 *   some on some problem (the mutant that lets elimination take them).
 *
 * Build and run with
 *   dune build test/premise_definitions.exe && ./_build/default/test/premise_definitions.exe *)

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

let bvar x = Term.mk_var (Ident.Tvar x) T_bool.SBool
let unknowns = [ ("p0", 0); ("p1", 1); ("p2", 1) ]

let app p args =
  Formula.mk_atom
  @@ Atom.mk_pvar_app (Ident.Pvar p)
       (List.map args ~f:(fun _ -> T_bool.SBool))
       args

let counter = ref 0

(* whether the generator writes [iff]; off for the elimination part, whose quantifier removal
   reads none (the solver normalises before it) *)
let allow_iff = ref true

let fresh_var () =
  incr counter;
  sprintf "q%d" !counter

let leaf st scope =
  let v () = bvar (List.nth_exn scope (Random.State.int st (List.length scope))) in
  let lit =
    match Random.State.int st 5 with
    | 0 -> app "p0" []
    | 1 -> app "p1" [ v () ]
    | 2 -> app "p2" [ v () ]
    | 3 -> app (if Random.State.bool st then "p1" else "p2") [ T_bool.mk_true () ]
    | _ -> Formula.mk_atom (T_bool.mk_eq (v ()) (T_bool.mk_true ()))
  in
  if Random.State.bool st then lit else Formula.mk_neg lit

(* a formula whose binders stay within [binders] more, so that a premise has at most a few free
   variables and its fresh unknown a small truth table *)
let rec gen st depth binders scope =
  if depth = 0 then leaf st scope
  else
    let sub ?(scope = scope) ?(binders = binders) () =
      gen st (depth - 1) binders scope
    in
    let quant b =
      if binders = 0 then sub ()
      else
        let q = fresh_var () in
        Formula.mk_bind b
          [ (Ident.Tvar q, T_bool.SBool) ]
          (gen st (depth - 1) (binders - 1) (q :: scope))
    in
    match Random.State.int st 11 with
    | 0 | 1 -> Formula.mk_and (sub ()) (sub ())
    | 2 | 3 -> Formula.mk_or (sub ()) (sub ())
    | 4 -> Formula.mk_imply (sub ()) (sub ())
    | 5 -> Formula.mk_neg (sub ())
    | 6 when !allow_iff -> Formula.mk_iff (sub ()) (sub ())
    | 6 -> Formula.mk_or (sub ()) (sub ())
    | 7 -> quant Formula.Forall
    | 8 -> quant Formula.Exists
    | _ ->
        (* a premise: [(forall q. body) /\ rest => head] *)
        Formula.mk_imply
          (Formula.mk_and (quant Formula.Forall) (sub ()))
          (sub ())

let gen_problem st =
  List.init
    (1 + Random.State.int st 3)
    ~f:(fun _ ->
      let x = fresh_var () in
      Formula.mk_forall
        [ (Ident.Tvar x, T_bool.SBool) ]
        (gen st 4 2 [ x ]))

(* an interpretation: a truth table (as a bit mask over the rows) per unknown name *)
let rec eval_t env interp = function
  | Term.Var (x, _, _) -> Map.Poly.find_exn env x
  | Term.FunApp (T_bool.Formula phi, [], _) -> eval env interp phi
  | t -> failwith ("term " ^ Term.str_of t)

and eval env interp = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar p, _), args, _), _) ->
      let row =
        List.foldi args ~init:0 ~f:(fun i acc t ->
            if eval_t env interp t then acc lor (1 lsl i) else acc)
      in
      (Map.Poly.find_exn interp p lsr row) land 1 = 1
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) ->
      Bool.(eval_t env interp a = eval_t env interp b)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ a; b ], _), _) ->
      Bool.(eval_t env interp a <> eval_t env interp b)
  | Formula.UnaryOp (Formula.Not, a, _) -> not (eval env interp a)
  | Formula.BinaryOp (op, a, b, _) -> (
      let a = eval env interp a and b = eval env interp b in
      match op with
      | Formula.And -> a && b
      | Formula.Or -> a || b
      | Formula.Imply -> (not a) || b
      | Formula.Iff -> Bool.(a = b)
      | Formula.Xor -> Bool.(a <> b))
  | Formula.Bind (b, senv, body, _) ->
      let rec all env = function
        | [] -> [ env ]
        | (x, _) :: rest ->
            List.concat_map [ true; false ] ~f:(fun v ->
                all (Map.Poly.set env ~key:x ~data:v) rest)
      in
      let vals = List.map (all env senv) ~f:(fun env -> eval env interp body) in
      (match b with
      | Formula.Forall -> List.for_all vals ~f:Fn.id
      | Formula.Exists -> List.exists vals ~f:Fn.id
      | _ -> failwith "binder")
  | phi -> failwith ("formula " ^ Formula.str_of phi)

(* every interpretation of [sig_] (name, arity), lazily, as a list of maps; [None] when there
   are more than [limit] *)
let interps sig_ limit =
  let total =
    List.fold sig_ ~init:1 ~f:(fun acc (_, k) ->
        if acc > limit then acc else acc * (1 lsl (1 lsl k)))
  in
  if total > limit then None
  else
    Some
      (List.fold sig_ ~init:[ Map.Poly.empty ] ~f:(fun acc (p, k) ->
           List.concat_map acc ~f:(fun m ->
               List.init (1 lsl (1 lsl k)) ~f:(fun t ->
                   Map.Poly.set m ~key:p ~data:t))))

let solutions sig_ phis limit =
  Option.map (interps sig_ limit) ~f:(fun all ->
      List.filter all ~f:(fun interp ->
          List.for_all phis ~f:(eval Map.Poly.empty interp)))

let envs_of_unknowns () : SMT.Problem.envs =
  let exi_senv =
    Map.Poly.of_alist_exn
    @@ List.map unknowns ~f:(fun (p, k) ->
        ( Ident.Tvar p,
          Sort.mk_fun (List.init k ~f:(fun _ -> T_bool.SBool) @ [ T_bool.SBool ]) ))
  in
  {
    decl_reading = SMT.Problem.Synthesize;
    uni_sort = Set.Poly.empty;
    uni_senv = Map.Poly.empty;
    exi_senv;
    dep_map = Map.Poly.map exi_senv ~f:(fun _ -> []);
    kind_map = Map.Poly.map exi_senv ~f:(fun _ -> Kind.Ord);
    fenv = Map.Poly.empty;
    dtenv = Map.Poly.empty;
    lifted_universals = Map.Poly.empty;
    candidates = Map.Poly.empty;
  }

let arity_of (envs : SMT.Problem.envs) x =
  List.length (Sort.args_of (Map.Poly.find_exn envs.exi_senv x))

(* the definition of a fresh unknown, [forall ys. F => P(ys)], with [P => F] in its place *)
let reverse_def = function
  | Formula.Bind (Formula.Forall, ys, Formula.BinaryOp (Formula.Imply, f, p, _), _)
    ->
      Formula.mk_forall ys (Formula.mk_imply p f)
  | Formula.BinaryOp (Formula.Imply, f, p, _) -> Formula.mk_imply p f
  | phi -> failwith ("not a definition: " ^ Formula.str_of phi)

let limit = 1 lsl 18

let part_sat st =
  let total = 3000 in
  let decided = ref 0 and named_cases = ref 0 and names_total = ref 0 in
  let sat_old = ref 0 and drop_caught = ref 0 and reverse_caught = ref 0 in
  for i = 1 to total do
    let phis = gen_problem st in
    let envs = envs_of_unknowns () in
    let phis', envs', names = PCSP.Parser.premise_definitions phis envs in
    let n_old = List.length phis in
    let defs = List.drop phis' n_old in
    check (sprintf "case %d: one definition per name" i)
      (List.length defs = List.length names);
    List.iter defs ~f:(fun d ->
        check
          (sprintf "case %d: definition closed" i)
          (Set.is_empty (Formula.tvs_of d)));
    List.iter names ~f:(fun x ->
        check
          (sprintf "case %d: fresh unknown ordinary with empty dependencies" i)
          (Stdlib.( = ) (Map.Poly.find envs'.kind_map x) (Some Kind.Ord)
          && Stdlib.( = ) (Map.Poly.find envs'.dep_map x) (Some [])));
    if not (List.is_empty names) then (
      incr named_cases;
      names_total := !names_total + List.length names);
    let sig_old = unknowns in
    let sig_new =
      sig_old @ List.map names ~f:(fun x -> (Ident.name_of_tvar x, arity_of envs' x))
    in
    match
      ( solutions sig_old phis limit,
        solutions sig_new phis' limit,
        solutions sig_new (List.take phis' n_old) limit,
        solutions sig_new (List.take phis' n_old @ List.map defs ~f:reverse_def) limit )
    with
    | Some old_sols, Some new_sols, Some drop_sols, Some rev_sols ->
        incr decided;
        let restricts_ok sols =
          List.for_all sols ~f:(fun interp ->
              List.for_all phis ~f:(eval Map.Poly.empty interp))
        in
        check (sprintf "case %d: new solutions restrict to old ones" i)
          (restricts_ok new_sols);
        let old_sat = not (List.is_empty old_sols) in
        if old_sat then incr sat_old;
        check (sprintf "case %d: old sat implies new sat" i)
          ((not old_sat) || not (List.is_empty new_sols));
        check (sprintf "case %d: new sat implies old sat" i)
          (List.is_empty new_sols || old_sat);
        if not (restricts_ok drop_sols) then incr drop_caught;
        if
          (not (restricts_ok rev_sols))
          || (old_sat && List.is_empty rev_sols)
        then incr reverse_caught
    | _ -> ()
  done;
  printf
    "satisfiability: %d problems, %d decided by enumeration, %d with a premise named (%d fresh \
     unknowns), %d old problems satisfiable; mutant 'definitions dropped' caught on %d, \
     'definitions reversed' on %d\n%!"
    total !decided !named_cases !names_total !sat_old !drop_caught !reverse_caught;
  check "some premises named" (!named_cases > 0);
  check "dropping the definitions is caught" (!drop_caught > 0);
  check "reversing the definitions is caught" (!reverse_caught > 0)

let part_elim st =
  let total = 300 in
  let tried = ref 0 and taken_without = ref 0 in
  for i = 1 to total do
    let phis = gen_problem st in
    let envs = envs_of_unknowns () in
    let phis', envs', names = PCSP.Parser.premise_definitions phis envs in
    if not (List.is_empty names) then (
      incr tried;
      PCSP.Parser.add_premise_names (Set.Poly.of_list names);
      let eliminated bpvs =
        let pcsp = PCSP.Problem.make ~skolem_pred:true phis' envs' in
        let bpvs =
          if bpvs then
            PCSP.Parser.premise_unknowns_of (PCSP.Problem.senv_of pcsp)
          else Set.Poly.empty
        in
        let module E = PE.Make
            ((val Common.Debug.Config.disable))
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
              let condense_pure_max_search_nodes = None
              let condense_pure_shape_commutative = false
              let condense_pure_inclusion_candidates = false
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
        let (elim, _, _, _), _ = E.elim_pvs ~bpvs pcsp in
        List.filter names ~f:(Map.Poly.mem elim)
      in
      check
        (sprintf "case %d: no fresh unknown eliminated with the protection" i)
        (List.is_empty (eliminated true));
      if not (List.is_empty (eliminated false)) then incr taken_without)
  done;
  printf
    "elimination: %d problems with a fresh unknown; without the protection the elimination \
     took one on %d\n%!"
    !tried !taken_without;
  check "the unprotected elimination takes a fresh unknown" (!taken_without > 0)

(* with file arguments, a parse-only census instead of the property test: per input, the number
   of premises named and the fresh unknowns' arities, and the reading time with the switch off
   and on (the problem made, nothing preprocessed, no solver asked) *)
let census files =
  List.iter files ~f:(fun file ->
      let read on =
        PCSP.Parser.name_quantified_premises := on;
        let before = Set.length (Atomic.get PCSP.Parser.premise_names) in
        let t0 = Caml_unix.gettimeofday () in
        let pcsp =
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true file
        in
        let dt = Caml_unix.gettimeofday () -. t0 in
        let senv = PCSP.Problem.senv_of pcsp in
        let fresh = PCSP.Parser.premise_unknowns_of senv in
        let arities =
          List.map (Set.to_list fresh) ~f:(fun x ->
              List.length (Logic.Sort.args_of (Map.Poly.find_exn senv x)))
        in
        printf
          "CENSUS %s naming=%b read=%.1fs unknowns=%d formulas=%d named=%d new_names=%d arities=%s\n%!"
          (Filename.basename file) on dt (Map.Poly.length senv)
          (Set.length (PCSP.Problem.old_formulas_of pcsp))
          (Set.length fresh)
          (Set.length (Atomic.get PCSP.Parser.premise_names) - before)
          (String.concat ~sep:","
             (List.map (List.sort arities ~compare:Int.compare) ~f:Int.to_string))
      in
      read false;
      read true);
  printf "DONE\n"

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | _ :: _ as files -> census files
  | [] ->
  let st = Random.State.make [| 20261010 |] in
  part_sat st;
  allow_iff := false;
  part_elim st;
  let names =
    List.init 8 ~f:(fun _ ->
        Domain.spawn (fun () ->
            List.init 2_500 ~f:(fun _ -> PCSP.Parser.fresh_premise_name ())))
    |> List.concat_map ~f:Domain.join
  in
  check "fresh premise names: exact concurrent uniqueness"
    (List.length names = 20_000
    && Set.length (String.Set.of_list names) = 20_000);
  printf "%d checks, %d failures\n" (!ok + !bad) !bad;
  if !bad > 0 then exit 1
