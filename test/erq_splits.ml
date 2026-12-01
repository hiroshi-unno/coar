(* Check of the quantifier erasure's [Keep_same_scc_if_grows_or_splits] rule (the
   [same_scc_calls] choice of [quantifier_erasure]'s [Erase]), solver-free.

   On a nested loop whose inner self-call is quantified over a havocked variable, the plain
   erasure leaves the original outer cycle recursive beside a recursive fresh copy of both
   loop heads; the rule must decline that erasure (giving the unerased problem), while
   [Keep_same_scc_if_grows] keeps it.  On a single loop whose fresh copy replaces the
   original in the recursion, the two rules must give the same problem, and it must contain
   the fresh copy (the erasure was kept).  The configuration spelling must load from JSON.

   Usage: erq_splits.exe SPLIT.hes REPLACE.hes
   (benchmarks/muCLP/simple/erase_split_nested_loop_valid.hes and
   erase_replace_loop_valid.hes); prints one line per check and a tally, exit 1 on a
   failure. *)
open Core

let cfg rule ~none =
  MuCLP.Optimizer.Config.
    {
      enable = true;
      quantifier_erasure =
        (if none then No_erasure
         else
           Erase
             { keep_query_binder = true; same_scc_calls = rule; made_bodies = Copy_and_erase });
      elim_irrelevant_args = false;
      erase_determined_args = false;
      inline_cycle_passthrough = No_passthrough;
      passthrough_growth_bound = None;
      passthrough_size_cap = None;
      one_point_quantifiers = false;
      one_point_split = false;
      one_point_split_factor = false;
      one_point_linear_real = false;
      one_point_linear_real_atomic = false;
      topbot_exact_qe = false;
      verbose = false;
    }

let optimize c muclp =
  let (module O : MuCLP.Optimizer.OptimizerType) = MuCLP.Optimizer.make c in
  let once m =
    O.f ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
      (MuCLP.Problem.simplify m)
  in
  muclp |> once |> once

let ok = ref 0
let failed = ref 0

let check name b =
  if b then incr ok else incr failed;
  printf "%s %s\n%!" (if b then "ok" else "FAIL") name

let fresh_scope_checks () =
  let module O = MuCLP.Optimizer.Make (struct
    let config = cfg Erase_same_scc ~none:false
  end) in
  let open Ast in
  let open LogicOld in
  let saved = Atomic.get Ident.pvar_count in
  Exn.protect
    ~finally:(fun () -> Atomic.set Ident.pvar_count saved)
    ~f:(fun () ->
      (* A constant true body has the true least fixpoint, independently of
         any quantifier-erasure implementation or SMT interpretation. *)
      let true_query m =
        match Set.to_list (Formula.pvs_of m.MuCLP.Problem.query) with
        | [ p ] ->
            List.exists m.preds ~f:(fun clause_pred ->
                Stdlib.(clause_pred.MuCLP.Pred.name = p)
                && List.is_empty clause_pred.args
                && Formula.is_true clause_pred.body)
        | _ -> Formula.is_true m.query
      in
      let run name =
        let p = Ident.Pvar name in
        let input =
          MuCLP.Problem.make
            [ MuCLP.Pred.make Predicate.Mu p [] (Formula.mk_true ()) ]
            (Formula.mk_atom (Atom.pvar_app_of_senv p []))
        in
        check (name ^ ": original constant fixpoint query is true")
          (true_query input);
        let output = O.EraseQuantifiers.optimize input in
        let defined =
          Set.Poly.of_list
            (List.map output.preds ~f:(fun pred -> pred.MuCLP.Pred.name))
        in
        check (name ^ ": query predicate remains defined")
          (Set.is_subset (Formula.pvs_of output.query) ~of_:defined);
        check (name ^ ": constant fixpoint truth is preserved")
          (true_query output)
      in
      run "fresh_scope_control";
      let next = Atomic.get Ident.pvar_count in
      run (sprintf "#pvar%d" next);
      (* The first draw is the sentinel; occupy the following draw with a
         different predicate so a quantified copy must skip it as well. *)
      let next = Atomic.get Ident.pvar_count in
      let p = Ident.Pvar "fresh_copy_source" in
      let occupied = Ident.Pvar (sprintf "#pvar%d" (next + 1)) in
      let x = Ident.Tvar "fresh_copy_argument" in
      let args = [ x, T_int.SInt ] in
      let input =
        MuCLP.Problem.make
          [ MuCLP.Pred.make Predicate.Mu p args (Formula.mk_true ());
            MuCLP.Pred.make Predicate.Mu occupied [] (Formula.mk_false ()) ]
          (Formula.mk_forall args
             (Formula.mk_atom (Atom.pvar_app_of_senv p args)))
      in
      let output = O.EraseQuantifiers.optimize input in
      check "fresh copy: occupied original definition remains false"
        (List.exists output.preds ~f:(fun clause_pred ->
             Stdlib.(clause_pred.MuCLP.Pred.name = occupied)
             && List.is_empty clause_pred.args
             && Formula.is_false clause_pred.body));
      check "fresh copy: query does not call the occupied false predicate"
        (not (Set.mem (Formula.pvs_of output.query) occupied));
      check "fresh copy: the erased query calls a new predicate"
        (Set.exists (Formula.pvs_of output.query) ~f:(fun q ->
             Stdlib.(q <> p && q <> occupied)));
      check "fresh copy: predicate names remain distinct"
        (Set.length
           (Set.Poly.of_list
              (List.map output.preds ~f:(fun clause_pred -> clause_pred.MuCLP.Pred.name)))
         = List.length output.preds))

(* The oracle is the two-element Boolean domain, not the erasure's free-name
   collector: P(n) is n = 0, hence P(ite(false,0,1)) is false. *)
let bool_scope_checks () =
  let module O = MuCLP.Optimizer.Make (struct
    let config = cfg Erase_same_scc ~none:false
  end) in
  let open Ast in
  let open LogicOld in
  let b = Ident.Tvar "erq_scope_bool" in
  let bp = Ident.tvar_to_pvar b in
  let x = Ident.Tvar "erq_scope_argument" in
  let p = Ident.Pvar "erq_scope_predicate" in
  let ci n = T_int.mk_int (Z.of_int n) in
  let alias = Term.mk_fsym_app
      (T_bool.Formula (Formula.mk_atom (Atom.mk_pvar_app bp [] []))) [] in
  let value = T_bool.mk_if_then_else alias (ci 0) (ci 1) in
  let body = Formula.eq (Term.mk_var x T_int.SInt) (ci 0) in
  let pred = MuCLP.Pred.make Predicate.Mu p [x,T_int.SInt] body in
  let app = Formula.mk_atom (Atom.mk_pvar_app p [T_int.SInt] [value]) in
  let raw = Formula.mk_forall [b,T_bool.SBool] app in
  let controls = ["predicate application", [pred], raw;
    "theory condition", [], Formula.mk_forall [b,T_bool.SBool]
      (Formula.eq value (ci 0))] in
  List.iter controls ~f:(fun (label,preds,query) ->
    check (label ^ ": finite Boolean oracle is false")
      (not (List.for_all [false;true] ~f:(fun b -> (if b then 0 else 1) = 0)));
    check (label ^ ": original explicitly bound query is closed")
      (Set.is_empty (Set.diff (Formula.fvs_of query)
         (Set.Poly.of_list (List.map preds ~f:(fun pred -> Ident.pvar_to_tvar pred.MuCLP.Pred.name)))));
    check (label ^ ": preliminary redundant-binder removal retains closure")
      (not (Set.mem (Formula.fvs_of (Formula.elim_redundant_quantifiers query)) b));
    let output = O.EraseQuantifiers.optimize ~keep_query_binder:false
      (MuCLP.Problem.make preds query) in
    check (label ^ ": erasure retains Boolean alias scope")
      (not (Set.mem (Formula.fvs_of output.query) b));
    check (label ^ ": erasure query remains closed apart from defined predicates")
      (Set.is_subset (Formula.fvs_of output.query)
         ~of_:(Set.Poly.of_list (List.map output.preds
           ~f:(fun pred -> Ident.pvar_to_tvar pred.MuCLP.Pred.name))));
    (* Inline the specified nonrecursive relation directly. Do not use the
       optimizer's definitions or universally close leaked free variables. *)
    let evaluated = Formula.map_atom output.query ~f:(function
      | Atom.App (Predicate.Var (q, _), [argument], _)
        when Stdlib.(q = p) -> Formula.eq argument (ci 0)
      | atom -> Formula.mk_atom atom) in
    let output_is_false =
      Set.is_empty (Formula.pvs_of evaluated)
      && Set.is_empty (Formula.fvs_of evaluated)
      && match Z3Smt.Z3interface.check_valid ~timeout:(Some 1000) ~id:None
          (LogicOld.get_fenv ()) (Formula.mk_neg evaluated) with
         | `Valid -> true
         | _ -> false
    in
    check (label ^ ": optimized query is independently false") output_is_false);
  let alias_query = Formula.mk_forall [b,T_bool.SBool]
    (Formula.mk_atom (Atom.mk_pvar_app bp [] [])) in
  let alias_output = O.EraseQuantifiers.optimize ~keep_query_binder:false
    (MuCLP.Problem.make [] alias_query) in
  check "direct Boolean alias: binder is retained"
    (not (Set.mem (Formula.fvs_of alias_output.query) b));
  let embedded_head = Term.mk_fsym_app
    (T_bool.Formula (Formula.mk_atom
      (Atom.mk_pvar_app bp [T_int.SInt] [ci 0]))) [] in
  check "positive-arity predicate head is not a scalar dependency"
    (not (Set.mem (SimpleFormula.get_ftv
      (SimpleFormula.of_formula
        (Formula.mk_atom (T_bool.mk_eq embedded_head (T_bool.mk_true ()))))) b));
  let ordinary = Formula.mk_forall [x,T_int.SInt]
    (Formula.mk_atom (Atom.pvar_app_of_senv p [x,T_int.SInt])) in
  let output = O.EraseQuantifiers.optimize ~keep_query_binder:false
    (MuCLP.Problem.make [pred] ordinary) in
  check "integer control: erasure still introduces a quantified copy"
    (Set.exists (Formula.pvs_of output.query) ~f:(fun q -> Stdlib.(q <> p)))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ "--bool-scope-only" ] ->
      bool_scope_checks ();
      printf "%d ok, %d failed\n" !ok !failed;
      if !failed > 0 then exit 1
  | [ "--fresh-scope-only" ] ->
      fresh_scope_checks ();
      printf "%d ok, %d failed\n" !ok !failed;
      if !failed > 0 then exit 1
  | [ split; replace ] ->
      let load f =
        Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) f)
      in
      let run rule ~none m =
        let p0 = Atomic.get Ast.Ident.pvar_count
        and t0 = Atomic.get Ast.Ident.tvar_count in
        let s = MuCLP.Problem.str_of @@ optimize (cfg rule ~none) m in
        Atomic.set Ast.Ident.pvar_count p0;
        Atomic.set Ast.Ident.tvar_count t0;
        s
      in
      let has_fresh s = String.is_substring s ~substring:"#" in
      let m = load split in
      let g = run Keep_same_scc_if_grows ~none:false m in
      let s = run Keep_same_scc_if_grows_or_splits ~none:false m in
      let n = run Erase_same_scc ~none:true m in
      check "split: grows-only keeps the erasure (a fresh predicate)" (has_fresh g);
      check "split: the splitting rule declines it" (not (has_fresh s));
      check "split: declined problem is the unerased one" (String.equal s n);
      let m = load replace in
      let g = run Keep_same_scc_if_grows ~none:false m in
      let s = run Keep_same_scc_if_grows_or_splits ~none:false m in
      check "replace: grows-only keeps the erasure" (has_fresh g);
      check "replace: the splitting rule gives the same problem" (String.equal s g);
      let json =
        Yojson.Safe.from_string
          {|{"quantifier_erasure":["Erase",{"same_scc_calls":["Keep_same_scc_if_grows_or_splits"]}]}|}
      in
      check "config: the rule loads from JSON"
        (match MuCLP.Optimizer.Config.of_yojson json with
        | Ok { quantifier_erasure = Erase { same_scc_calls = Keep_same_scc_if_grows_or_splits; _ }; _ }
          ->
            true
        | _ -> false);
      printf "%d ok, %d failed\n" !ok !failed;
      if !failed > 0 then exit 1
  | _ ->
      eprintf "usage: erq_splits.exe SPLIT.hes REPLACE.hes | --fresh-scope-only\n";
      exit 2
