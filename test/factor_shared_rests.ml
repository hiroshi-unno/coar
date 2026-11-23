(* Does merging the disjuncts that carry the same unknown-mentioning conjuncts
 * ([Preprocessing.PvarEliminator.factor_shared_rests], behind
 * [preprocessor.elimination.factor_shared_rests]) keep its contract?
 *
 * On random formulas in negation normal form: nested disjunctions of
 * conjunctions whose pure conjuncts (guards) are integer comparisons and
 * whose other conjuncts are drawn from a small pool of applications of two
 * unknowns (so that disjuncts with the same rest occur, also in another
 * order and with a repeated conjunct), some with no guard:
 * - the rewritten formula is equivalent to the input at every valuation of
 *   the integer variables (over a small range) and every truth assignment of
 *   the unknowns' atoms;
 * - it mentions exactly the unknown atoms the input does;
 * - its predicted clausal form ([PvarEliminator.predicted_cnf_clauses]) is
 *   strictly smaller; the actual one ([Formula.cnf_of]) is compared too, and
 *   a growth (where the input's distributed clauses coincided) is counted in a
 *   note, not failed;
 * - the rule fires on a good share of the inputs (else the test tests
 *   nothing), and with a floor above every input's predicted count on none;
 * - a formula with nothing to merge comes back as [None];
 * - a mutant that drops the merged guards' disjunction is told apart;
 * - [factor_shared_rests] returns what its definition
 *   [factor_shared_rests_plain] returns, with as many distinct nodes (the
 *   same sharing), on these inputs and on inputs whose subformulas are
 *   shared physically on many paths, and on inputs whose atoms carry
 *   formulas as terms (with an unknown inside, with none, and under a
 *   quantifier, which the direct leaf test leaves to the definition); the
 *   rewrite fires on a good share of each set.
 *
 * Build and run with
 *   dune build test/factor_shared_rests.exe && ./_build/default/test/factor_shared_rests.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let xnames = [ "x0"; "x1" ]
let xs = List.map xnames ~f:(fun n -> Term.mk_var (Ident.Tvar n) T_int.SInt)
let unknown_names = [ "P0"; "P1" ]

let unknowns =
  Set.Poly.of_list (List.map unknown_names ~f:(fun n -> Ident.Tvar n))

let exi_senv =
  Map.Poly.of_alist_exn
    (List.map unknown_names ~f:(fun n ->
         (Ident.Tvar n, Sort.mk_arrow T_int.SInt T_bool.SBool)))

let rand_guard st =
  let x = List.nth_exn xs (Random.State.int st 2) in
  let c = T_int.mk_int (Z.of_int (Random.State.int st 3 - 1)) in
  match Random.State.int st 3 with
  | 0 -> Formula.mk_atom (T_int.mk_gt x c)
  | 1 -> Formula.mk_atom (T_int.mk_leq x c)
  | _ -> Formula.eq x c

(* the pool of unknown literals: 2 unknowns x 2 arguments x 2 signs *)
let pool =
  List.concat_map unknown_names ~f:(fun p ->
      List.concat_map xs ~f:(fun x ->
          let a =
            Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ x ]
          in
          [ a; Formula.mk_neg a ]))

let rand_lit st = List.nth_exn pool (Random.State.int st (List.length pool))

(* a few rests per formula, so that disjuncts share them *)
let rec rand_fml st rests depth =
  let n = 2 + Random.State.int st 4 in
  Formula.or_of
  @@ List.init n ~f:(fun _ ->
      match Random.State.int st 6 with
      | 0 -> rand_lit st
      | 1 -> rand_guard st
      | _ ->
          let guards =
            List.init (Random.State.int st 3) ~f:(fun _ -> rand_guard st)
          in
          let rest =
            if depth > 0 && Random.State.int st 4 = 0 then
              [ rand_fml st rests (depth - 1) ]
            else
              let r = List.nth_exn rests (Random.State.int st (List.length rests)) in
              (* the same rest in another order, sometimes with a conjunct repeated *)
              let r = if Random.State.bool st then List.rev r else r in
              if Random.State.int st 4 = 0 then List.hd_exn r :: r else r
          in
          let cs = guards @ rest in
          Formula.and_of (if Random.State.bool st then cs else List.rev cs))

let rand_rests st =
  List.init (1 + Random.State.int st 3) ~f:(fun _ ->
      List.init (1 + Random.State.int st 2) ~f:(fun _ -> rand_lit st))

let rec eval vals env = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom ((Atom.App (Predicate.Var _, _, _) as a), _) ->
      Map.Poly.find_exn env (Atom.str_of a)
  | Formula.Atom (a, _) ->
      let sub =
        Map.Poly.of_alist_exn
          (List.map xnames ~f:(fun n ->
               (Ident.Tvar n, T_int.mk_int (Z.of_int (Map.Poly.find_exn vals n)))))
      in
      Evaluator.eval_atom (Atom.subst sub a)
  | Formula.UnaryOp (Formula.Not, a, _) -> not (eval vals env a)
  | Formula.BinaryOp (Formula.And, a, b, _) -> eval vals env a && eval vals env b
  | Formula.BinaryOp (Formula.Or, a, b, _) -> eval vals env a || eval vals env b
  | _ -> failwith "eval"

let unknown_atoms phi =
  let rec go acc = function
    | Formula.Atom ((Atom.App (Predicate.Var _, _, _) as a), _) ->
        Set.add acc (Atom.str_of a)
    | Formula.Atom _ -> acc
    | Formula.UnaryOp (_, a, _) -> go acc a
    | Formula.BinaryOp (_, a, b, _) -> go (go acc a) b
    | _ -> failwith "atoms"
  in
  go Set.Poly.empty phi

let valuations =
  List.concat_map [ -2; -1; 0; 1; 2 ] ~f:(fun a ->
      List.map [ -2; -1; 0; 1; 2 ] ~f:(fun b ->
          Map.Poly.of_alist_exn [ ("x0", a); ("x1", b) ]))

let assignments keys =
  let keys = Array.of_list keys in
  let n = Array.length keys in
  List.init (1 lsl n) ~f:(fun bits ->
      Map.Poly.of_alist_exn
        (Array.to_list (Array.mapi keys ~f:(fun i k -> (k, bits land (1 lsl i) <> 0)))))

let equivalent phi psi =
  let keys = Set.to_list (Set.union (unknown_atoms phi) (unknown_atoms psi)) in
  let asg = assignments keys in
  List.for_all valuations ~f:(fun vals ->
      List.for_all asg ~f:(fun env -> Bool.equal (eval vals env phi) (eval vals env psi)))

(* the mutant: every [(G_1 \/ ..) /\ Y] the rule built loses its pure
   disjunction of guards *)
let rec drop_guard_disjunction = function
  | Formula.BinaryOp (Formula.Or, a, b, _) ->
      Formula.mk_or (drop_guard_disjunction a) (drop_guard_disjunction b)
  | Formula.BinaryOp (Formula.And, a, b, _) -> (
      match a with
      | Formula.BinaryOp (Formula.Or, _, _, _) when Set.is_empty (unknown_atoms a) ->
          drop_guard_disjunction b
      | _ -> Formula.mk_and (drop_guard_disjunction a) (drop_guard_disjunction b))
  | phi -> phi

let factor = Preprocessing.PvarEliminator.factor_shared_rests
let plain = Preprocessing.PvarEliminator.factor_shared_rests_plain

(* the distinct nodes of a formula, by physical identity.  The table hashes a
   node by its address, which a minor collection changes for a young node (it
   is moved to the major heap), and then a node met again is missed and
   counted twice: the formulas compared here are freshly built, so the count
   is taken after a minor collection, which leaves every node of [phi] in the
   major heap, where it stays put (no compaction runs here) *)
let dag_size phi =
  Stdlib.Gc.minor ();
  let seen = Ast.ClauseOld.PhysFormula.create 64 in
  let rec go phi =
    if not (Ast.ClauseOld.PhysFormula.mem seen phi) then (
      Ast.ClauseOld.PhysFormula.replace seen phi ();
      match phi with
      | Formula.UnaryOp (_, a, _) -> go a
      | Formula.BinaryOp (_, a, b, _) ->
          go a;
          go b
      | _ -> ())
  in
  go phi;
  Ast.ClauseOld.PhysFormula.length seen

(* a formula whose subformulas are physically shared: each level is a
   disjunction of guarded conjunctions over a few nodes of the level below,
   each node used on many paths *)
let rand_shared st rests =
  let level0 = List.init 3 ~f:(fun _ -> Formula.nnf_of (rand_fml st rests 1)) in
  let next below =
    List.init 3 ~f:(fun _ ->
        Formula.or_of
        @@ List.init (2 + Random.State.int st 3) ~f:(fun _ ->
            let sub = List.nth_exn below (Random.State.int st (List.length below)) in
            match Random.State.int st 3 with
            | 0 -> sub
            | _ -> Formula.mk_and (rand_guard st) sub))
  in
  List.hd_exn (next (next (next level0)))

(* an atom carrying [phi] as a term: [phi = true] *)
let carried phi =
  Formula.mk_atom (T_bool.mk_eq (T_bool.of_formula phi) (T_bool.mk_true ()))

(* a leaf whose unknown (if any) sits inside a carried formula *)
let rand_carried st =
  match Random.State.int st 3 with
  | 0 -> carried (Formula.mk_and (rand_guard st) (rand_lit st))
  | 1 -> carried (rand_guard st)
  | _ ->
      carried
        (Formula.mk_exists [ (Ident.Tvar "y", T_int.SInt) ]
           (Formula.mk_and (rand_guard st) (rand_lit st)))

(* disjunctions of guarded conjunctions whose rests mix pool literals and
   carried leaves, the same carried leaf reused so that rests repeat *)
let rand_with_carried st =
  let cs = List.init 3 ~f:(fun _ -> rand_carried st) in
  let pick () = List.nth_exn cs (Random.State.int st 3) in
  Formula.or_of
  @@ List.init (2 + Random.State.int st 5) ~f:(fun _ ->
      Formula.and_of
        ((if Random.State.bool st then [ rand_guard st ] else [])
        @ [ pick () ]
        @ if Random.State.bool st then [ rand_lit st ] else []))

(* [factor] and [plain] agree: the same value (or both [None]) and as many
   distinct nodes *)
let same_as_plain name ~floor phi =
  match (factor ~floor unknowns phi, plain ~floor unknowns phi) with
  | None, None -> check (name ^ ": both None") true; false
  | Some a, Some b ->
      check (name ^ ": the same value as the definition") (Stdlib.compare a b = 0);
      let da = dag_size a and db = dag_size b in
      check (sprintf "%s: the same sharing (%d, %d distinct nodes)" name da db)
        (da = db);
      true
  | _ -> check (name ^ ": one None, the other not") false; false

let () =
  let st = Random.State.make [| 20261119 |] in
  let fired = ref 0 and total = 500 and mutant_caught = ref false in
  let larger = ref 0 in
  for i = 1 to total do
    let phi = Formula.nnf_of (rand_fml st (rand_rests st) 2) in
    check (sprintf "#%d a floor above the count leaves it" i)
      (Option.is_none (factor ~floor:(1 lsl 40) unknowns phi));
    ignore (same_as_plain (sprintf "#%d" i) ~floor:0 phi : bool);
    match factor ~floor:0 unknowns phi with
    | None -> ()
    | Some psi ->
        incr fired;
        check (sprintf "#%d equivalent" i) (equivalent phi psi);
        check (sprintf "#%d same unknown atoms" i)
          (Set.equal (unknown_atoms psi) (unknown_atoms phi));
        let pred = Preprocessing.PvarEliminator.predicted_cnf_clauses unknowns in
        check (sprintf "#%d predicted smaller (%d -> %d)" i (pred phi) (pred psi))
          (pred psi < pred phi);
        (* the actual clausal form can be a little larger where the input's
           distributed clauses coincided (a set keeps one of each), as the
           predicted count does not see: a note, not a failure *)
        let n f = Set.length (Formula.cnf_of exi_senv f) in
        if n psi > n phi then incr larger;
        if not (equivalent phi (drop_guard_disjunction psi)) then mutant_caught := true
  done;
  check (sprintf "the rule fires on at least a quarter of the inputs (%d of %d)" !fired total)
    (!fired * 4 >= total);
  check "the mutant is told apart" !mutant_caught;
  printf "note: the actual clausal form grew on %d of the %d rewrites\n" !larger !fired;
  (* nothing to merge: distinct rests *)
  let p0 = List.nth_exn pool 0 and p1 = List.nth_exn pool 2 in
  let g = rand_guard st in
  check "distinct rests: None"
    (Option.is_none
       (factor ~floor:0 unknowns (Formula.or_of [ Formula.mk_and g p0; Formula.mk_and g p1 ])));
  (* the shape it targets: (g_i /\ P0(x0) /\ P1(x1)) k times is one disjunct *)
  let y = Formula.and_of [ p0; List.nth_exn pool 6 ] in
  let phi =
    Formula.or_of
      (List.map [ -1; 0; 1; 2 ] ~f:(fun c ->
           Formula.mk_and (Formula.eq (List.hd_exn xs) (T_int.mk_int (Z.of_int c))) y))
  in
  (match factor ~floor:0 unknowns phi with
  | None -> check "target shape fires" false
  | Some psi ->
      let n f = Set.length (Formula.cnf_of exi_senv f) in
      check (sprintf "target shape: 3 clauses (%d -> %d)" (n phi) (n psi)) (n psi = 3);
      check "target shape equivalent" (equivalent phi psi));
  (* inputs shared on many paths: the memoised walk against the definition *)
  let shared_total = 300 and shared_fired = ref 0 in
  for i = 1 to shared_total do
    let phi = rand_shared st (rand_rests st) in
    if same_as_plain (sprintf "shared #%d" i) ~floor:0 phi then incr shared_fired
  done;
  check
    (sprintf "the rule fires on at least a quarter of the shared inputs (%d of %d)"
       !shared_fired shared_total)
    (!shared_fired * 4 >= shared_total);
  (* atoms carrying formulas: the direct leaf test against the definition *)
  let carried_total = 300 and carried_fired = ref 0 in
  for i = 1 to carried_total do
    let phi = rand_with_carried st in
    if same_as_plain (sprintf "carried #%d" i) ~floor:0 phi then incr carried_fired
  done;
  check
    (sprintf "the rule fires on at least a quarter of the carried inputs (%d of %d)"
       !carried_fired carried_total)
    (!carried_fired * 4 >= carried_total);
  printf "factor_shared_rests: %d ok, %d failed (fired on %d of %d; shared inputs: fired on %d of %d; carried: fired on %d of %d)\n"
    !ok !bad !fired total !shared_fired shared_total !carried_fired carried_total;
  printf "DONE\n";
  if !bad > 0 then exit 1
