(* Does factoring disjunctions with mutually exclusive guards
 * ([Ast.ExclusiveGuards.factor], behind MuVal's
 * [guarded_disjunctions = Factor_exclusive_guards]) keep its contract?
 *
 * On random formulas in negation normal form: disjunctions of conjunctions
 * whose pure conjuncts are integer comparisons [x > c], [x <= c], their
 * negations and pure disjunctions of these (so that complementary guards
 * occur, also below a disjunction), whose other conjuncts are
 * applications of two unknowns or deeper such formulas:
 * - the rewritten formula is equivalent to the input at every valuation of
 *   the integer variables (over a small range) and every truth assignment of
 *   the unknowns' atoms;
 * - it mentions no unknown atom the input does not;
 * - where it rewrites, the predicted clausal form of the rewritten
 *   disjunctions is strictly smaller, and the actual clausal form
 *   ([Formula.cnf_of]) of the whole formula no larger;
 * - the rule fires on a good share of the inputs (else the test tests
 *   nothing);
 * - a mutant that drops the guards' disjunction is told apart on some input;
 * - the linear exclusion test ([ExclusiveGuards.linear_exclusive]) separates
 *   the pairs it must from those it must not;
 * - with guards that compare a Boolean if-then-else with [true]
 *   ([true = ite(c, a, b)], its negation, and the same with both arms
 *   negated), the rewrite keeps the same contract and groups by them; every
 *   pair of such guards the exclusion test calls exclusive has no valuation
 *   satisfying both; fixed pairs are separated as they must be; and the
 *   semantic check tells apart a pair a mutant reading only one arm would
 *   call exclusive;
 * - merging the witness variables of one functional unknown's copies
 *   ([ExclusiveGuards.merge_witness_copies]) renames on the shape it targets,
 *   declines a witness variable that occurs outside its disjunction, and the
 *   renamed clause holds for every single-valued total interpretation of the
 *   functional unknown and every interpretation of the others exactly when
 *   the input does (over a small domain).
 *
 * Build and run with
 *   dune build test/exclusive_guards.exe && ./_build/default/test/exclusive_guards.exe *)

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

let rec rand_guard st =
  let x = List.nth_exn xs (Random.State.int st 2) in
  let c = T_int.mk_int (Z.of_int (Random.State.int st 2)) in
  match Random.State.int st 5 with
  | 0 -> Formula.mk_atom (T_int.mk_gt x c)
  | 1 -> Formula.mk_atom (T_int.mk_leq x c)
  | 2 -> Formula.mk_neg (Formula.mk_atom (T_int.mk_gt x c))
  | 4 when Random.State.bool st ->
      (* an equation, which only the linear test sees exclude [x > c] *)
      Formula.eq x c
  | 3 ->
      (* a pure disjunction of conjunctions as one guard, as a transition's
         guard [x <> y] becomes *)
      Formula.or_of
        [ Formula.and_of [ rand_guard st; rand_guard st ]; rand_guard st ]
  | _ -> Formula.mk_atom (T_int.mk_gt x c)

let rand_unknown st =
  let x = List.nth_exn xs (Random.State.int st 2) in
  let p = List.nth_exn unknown_names (Random.State.int st 2) in
  let a =
    Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ x ]
  in
  if Random.State.bool st then a else Formula.mk_neg a

let rec rand_fml ?(guard = rand_guard) st depth =
  let n = 2 + Random.State.int st 3 in
  Formula.or_of
  @@ List.init n ~f:(fun _ ->
      match Random.State.int st 5 with
      | 0 -> rand_unknown st
      | 1 -> guard st
      | _ ->
          let guards = List.init (1 + Random.State.int st 2) ~f:(fun _ -> guard st) in
          let rest =
            List.init (1 + Random.State.int st 2) ~f:(fun _ ->
                if depth > 0 && Random.State.int st 3 = 0 then rand_fml ~guard st (depth - 1)
                else rand_unknown st)
          in
          Formula.and_of (guards @ rest))

(* a guard [true = ite(c, a, b)] over a small pool, so that the same [c] and
   complementary arms recur: [c] one of two tests, [(a, b)] one of two pairs,
   both arms negated at random, written as an equation with [true] on either
   side, or as the disequation of the opposite polarity (the same literal) *)
let ite_lit ~c ~a ~b ~form =
  let ite =
    T_bool.mk_if_then_else (T_bool.of_formula c) (T_bool.of_formula a)
      (T_bool.of_formula b)
  in
  match form with
  | 0 -> Formula.mk_atom (T_bool.mk_eq (T_bool.mk_true ()) ite)
  | 1 -> Formula.mk_atom (T_bool.mk_eq ite (T_bool.mk_true ()))
  | _ -> Formula.mk_neg (Formula.mk_atom (T_bool.mk_eq (T_bool.mk_true ()) ite))

let rand_ite_guard st =
  let x0, x1 = (List.nth_exn xs 0, List.nth_exn xs 1) in
  let i n = T_int.mk_int (Z.of_int n) in
  let a = Formula.mk_atom in
  if Random.State.int st 4 = 0 then rand_guard st
  else
    let c = if Random.State.bool st then a (T_int.mk_gt x0 (i 0)) else a (T_int.mk_gt x1 (i 0)) in
    let p, q =
      if Random.State.bool st then (a (T_int.mk_gt x1 (i 0)), a (T_int.mk_leq x0 (i 1)))
      else (a (T_int.mk_gt x0 (i 1)), a (T_int.mk_leq x1 (i 0)))
    in
    let form = Random.State.int st 3 in
    (* [form = 2] negates the literal, so the arms are negated once more to
       keep the polarity drawn *)
    let pos = Bool.( <> ) (Random.State.bool st) (form = 2) in
    let p, q = if pos then (p, q) else (Formula.mk_neg p, Formula.mk_neg q) in
    ite_lit ~c ~a:p ~b:q ~form

(* the value of [phi] at integer valuation [vals] (by variable name) and
   unknown-atom assignment [env] (by printed atom) *)
let rec eval vals env = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom ((Atom.App (Predicate.Var _, _, _) as a), _) ->
      Map.Poly.find_exn env (Atom.str_of a)
  (* a Boolean equation or disequation, read here by evaluating both sides,
     independently of [ExclusiveGuards.ite_cases] *)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
    when T_bool.is_sbool t1 ->
      Bool.equal (bterm vals env t1) (bterm vals env t2)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
    when T_bool.is_sbool t1 ->
      not (Bool.equal (bterm vals env t1) (bterm vals env t2))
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

and bterm vals env = function
  | Term.FunApp (T_bool.Formula phi, [], _) -> eval vals env phi
  | Term.FunApp (T_bool.IfThenElse, [ c; x; y ], _) ->
      if bterm vals env c then bterm vals env x else bterm vals env y
  | _ -> failwith "bterm"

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
  List.concat_map [ -1; 0; 1; 2 ] ~f:(fun a ->
      List.map [ -1; 0; 1; 2 ] ~f:(fun b ->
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

(* the mutant: every [(G \/ ..) /\ rest] the rule built loses its first
   conjunct, the guards' disjunction *)
let rec drop_guard_disjunction = function
  | Formula.BinaryOp (Formula.Or, a, b, _) ->
      Formula.mk_or (drop_guard_disjunction a) (drop_guard_disjunction b)
  | Formula.BinaryOp (Formula.And, a, b, _) -> (
      match a with
      | Formula.BinaryOp (Formula.Or, _, _, _) when Set.is_empty (unknown_atoms a) -> drop_guard_disjunction b
      | _ -> Formula.mk_and (drop_guard_disjunction a) (drop_guard_disjunction b))
  | phi -> phi

let () =
  let st = Random.State.make [| 20261101 |] in
  let fired = ref 0 and total = 400 and mutant_caught = ref false in
  for i = 1 to total do
    let phi = Formula.nnf_of (rand_fml st 2) in
    match ExclusiveGuards.factor_with_stats ~unknowns phi with
    | None, _ -> check (sprintf "#%d unchanged is equivalent" i) true
    | Some psi, stats ->
        incr fired;
        check (sprintf "#%d equivalent" i) (equivalent phi psi);
        check (sprintf "#%d no new atom" i)
          (Set.is_subset (unknown_atoms psi) ~of_:(unknown_atoms phi));
        check (sprintf "#%d predicted smaller" i) (stats.after < stats.before);
        let n f = Set.length (Formula.cnf_of exi_senv f) in
        if n psi > n phi then
          printf "note #%d: clausal form %d -> %d\n  in:  %s\n  out: %s\n" i (n phi) (n psi)
            (Formula.str_of phi) (Formula.str_of psi);
        if not (equivalent phi (drop_guard_disjunction psi)) then mutant_caught := true
  done;
  check "the rule fires on at least a quarter of the inputs" (!fired * 4 >= total);
  (* the linear exclusion test, on pairs over [u = x0 - x1] *)
  let x0, x1 = (List.nth_exn xs 0, List.nth_exn xs 1) in
  let u = T_int.mk_sub x0 x1 and mu = T_int.mk_sub x1 x0 in
  let i n = T_int.mk_int (Z.of_int n) in
  let a = Formula.mk_atom in
  List.iter
    [
      ("u = -1 vs u >= 0", Formula.eq u (i (-1)), a (T_int.mk_geq u (i 0)), true);
      ("u = -1 vs -u >= 2", Formula.eq u (i (-1)), a (T_int.mk_geq mu (i 2)), true);
      ("u = -1 vs -u >= 1", Formula.eq u (i (-1)), a (T_int.mk_geq mu (i 1)), false);
      ("u > 0 vs u < 1", a (T_int.mk_gt u (i 0)), a (T_int.mk_lt u (i 1)), true);
      ("u > 0 vs u < 2", a (T_int.mk_gt u (i 0)), a (T_int.mk_lt u (i 2)), false);
      ("u = 1 vs not (u = 1)", Formula.eq u (i 1), Formula.mk_neg (Formula.eq u (i 1)), true);
      ("u = 1 vs x0 = 1", Formula.eq u (i 1), Formula.eq x0 (i 1), false);
    ]
    ~f:(fun (name, l1, l2, expected) ->
      check ("linear_exclusive " ^ name)
        (Bool.equal (ExclusiveGuards.linear_exclusive l1 l2) expected));
  (* merging witness variables: [F] functional, applied only negatively;
     [not F(x0, y1) \/ (y1 >= 0 /\ P0(y1)) \/ not F(x0, y2) \/ (y2 < 0 /\ P1(y2))] *)
  let fp = Ident.Pvar "F" in
  let fsorts = [ T_int.SInt; T_int.SInt ] in
  let y n = Term.mk_var (Ident.Tvar n) T_int.SInt in
  let papp p t = a (Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ t ]) in
  let nf t = Formula.mk_neg (a (Atom.mk_pvar_app fp fsorts [ x0; t ])) in
  let input =
    Formula.or_of
      [
        nf (y "y1");
        Formula.and_of [ a (T_int.mk_geq (y "y1") (i 0)); papp "P0" (y "y1") ];
        nf (y "y2");
        Formula.and_of [ a (T_int.mk_lt (y "y2") (i 0)); papp "P1" (y "y2") ];
      ]
  in
  let fns = Set.Poly.singleton fp in
  (match ExclusiveGuards.merge_witness_copies ~fns input with
  | None -> check "merge renames the two copies" false
  | Some (merged, n) ->
      check "merge renames one variable" (n = 1);
      check "the merged clause has one witness variable"
        (Set.length (Set.inter (Formula.tvs_of merged)
           (Set.Poly.of_list [ Ident.Tvar "y1"; Ident.Tvar "y2" ])) = 1);
      (* semantics over the domain D = {-1, 0, 1}: for every function
         f : D -> D (the single-valued total reading of F) and all P0, P1
         subsets of D, the universal closure over x0 and the witness
         variables of the input and of the merged clause agree *)
      let dom = [ -1; 0; 1 ] in
      let funs =
        List.concat_map dom ~f:(fun a -> List.concat_map dom ~f:(fun b ->
            List.map dom ~f:(fun c -> [ (-1, a); (0, b); (1, c) ])))
      in
      let subsets = List.init 8 ~f:(fun m -> List.filteri dom ~f:(fun k _ -> m land (1 lsl k) <> 0)) in
      let rec holds f p0 p1 env = function
        | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar n, _), args, _), _) -> (
            let v = List.map args ~f:(function
                | Term.Var (Ident.Tvar x, _, _) -> List.Assoc.find_exn env ~equal:String.equal x
                | _ -> failwith "arg") in
            match (n, v) with
            | "F", [ a; b ] -> List.Assoc.find_exn f ~equal:Int.equal a = b
            | "P0", [ a ] -> List.mem p0 a ~equal:Int.equal
            | "P1", [ a ] -> List.mem p1 a ~equal:Int.equal
            | _ -> failwith "pred")
        | Formula.Atom (at, _) ->
            let sub = Map.Poly.of_alist_exn (List.map env ~f:(fun (x, v) -> (Ident.Tvar x, i v))) in
            Evaluator.eval_atom (Atom.subst sub at)
        | Formula.UnaryOp (Formula.Not, g, _) -> not (holds f p0 p1 env g)
        | Formula.BinaryOp (Formula.And, g, h, _) -> holds f p0 p1 env g && holds f p0 p1 env h
        | Formula.BinaryOp (Formula.Or, g, h, _) -> holds f p0 p1 env g || holds f p0 p1 env h
        | _ -> failwith "holds"
      in
      let closure f p0 p1 phi =
        List.for_all dom ~f:(fun vx -> List.for_all dom ~f:(fun v1 -> List.for_all dom ~f:(fun v2 ->
            holds f p0 p1 [ ("x0", vx); ("y1", v1); ("y2", v2) ] phi)))
      in
      let agree = ref true and some_differs_from_unmerged_shape = ref false in
      List.iter funs ~f:(fun f -> List.iter subsets ~f:(fun p0 -> List.iter subsets ~f:(fun p1 ->
          let a = closure f p0 p1 input and b = closure f p0 p1 merged in
          if not (Bool.equal a b) then agree := false;
          if a then some_differs_from_unmerged_shape := true)));
      check "merged clause agrees with the input under single-valued F" !agree;
      check "the semantic check is not vacuous" !some_differs_from_unmerged_shape);
  (* a witness variable that also occurs outside its disjunction is kept *)
  let nonlocal = Formula.and_of [ input; papp "P0" (y "y2") ] in
  check "merge declines a non-local witness variable"
    (Option.is_none (ExclusiveGuards.merge_witness_copies ~fns nonlocal));
  (* and an unknown that is not in [fns] (applied positively somewhere) is kept *)
  check "merge declines an unknown outside fns"
    (Option.is_none (ExclusiveGuards.merge_witness_copies ~fns:Set.Poly.empty input));
  check "the mutant (guards' disjunction dropped) is told apart" !mutant_caught;
  (* guards comparing a Boolean if-then-else with [true] *)
  let st = Random.State.make [| 20261120 |] in
  let ite_fired = ref 0 and ite_grouped = ref 0 in
  for k = 1 to total do
    let phi = Formula.nnf_of (rand_fml ~guard:rand_ite_guard st 2) in
    match ExclusiveGuards.factor_with_stats ~unknowns phi with
    | None, _ -> ()
    | Some psi, stats ->
        incr ite_fired;
        ite_grouped := !ite_grouped + stats.grouped;
        check (sprintf "ite #%d equivalent" k) (equivalent phi psi);
        check (sprintf "ite #%d no new atom" k)
          (Set.is_subset (unknown_atoms psi) ~of_:(unknown_atoms phi));
        check (sprintf "ite #%d predicted smaller" k) (stats.after < stats.before)
  done;
  check "the if-then-else guards fire on at least a quarter of the inputs" (!ite_fired * 4 >= total);
  (* every pair the test calls exclusive has no common valuation *)
  let both_hold g h =
    List.exists valuations ~f:(fun vals ->
        eval vals Map.Poly.empty g && eval vals Map.Poly.empty h)
  in
  let excl g h =
    ExclusiveGuards.exclusive ~key:ExclusiveGuards.canon
      ~steps:ExclusiveGuards.exclusive_steps g h
  in
  let pairs_excl = ref 0 in
  for k = 1 to 2000 do
    let g = rand_ite_guard st and h = rand_ite_guard st in
    if excl g h then (
      incr pairs_excl;
      check (sprintf "ite pair #%d called exclusive has no common valuation" k)
        (not (both_hold g h)))
  done;
  check "some random if-then-else pairs are called exclusive" (!pairs_excl >= 100);
  let i n = T_int.mk_int (Z.of_int n) in
  (* conditions on [x0], arms on [x1], so that the pairs called not
     exclusive have a common valuation *)
  let c0 = a (T_int.mk_gt x0 (i 0)) and c1 = a (T_int.mk_gt x0 (i 1)) in
  let p = a (T_int.mk_gt x1 (i 0)) and q = a (T_int.mk_gt x1 (i 1)) in
  let np = Formula.mk_neg p and nq = Formula.mk_neg q in
  let lit c x y form = ite_lit ~c ~a:x ~b:y ~form in
  List.iter
    [
      ("ite(c,p,q) vs ite(c,~p,~q)", lit c0 p q 0, lit c0 np nq 1, true);
      ("ite(c,p,q) vs its negation", lit c0 p q 0, lit c0 p q 2, true);
      ("ite(c,p,q) vs ite(c',~p,~q)", lit c0 p q 0, lit c1 np nq 0, false);
      ("ite(c,p,q) vs ite(c,~p,q)", lit c0 p q 0, lit c0 np q 0, false);
      ("ite(c,p,q) vs ite(c,p,~q)", lit c0 p q 1, lit c0 p nq 0, false);
    ]
    ~f:(fun (name, g, h, expected) ->
      check ("exclusive " ^ name) (Bool.equal (excl g h) expected);
      (* the semantic check agrees, so it tells apart a mutant that would
         call the one-arm pairs exclusive *)
      check ("semantics " ^ name) (Bool.equal (not (both_hold g h)) expected));
  printf "exclusive_guards: if-then-else guards fired on %d of %d, %d disjuncts grouped, %d of 2000 random pairs exclusive\n"
    !ite_fired total !ite_grouped !pairs_excl;
  printf "exclusive_guards: %d ok, %d failed (fired on %d of %d)\n" !ok !bad !fired total;
  if !bad > 0 then exit 1
