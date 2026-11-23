(* Does the projected region a validation counterexample is generalised into
   keep its contract?  [PCSatCommon.ProjectedRegion.example] turns a model of
   the negated, candidate-substituted clause into the example
   [forall xK. G(xK) => atoms(xK)], [xK] the variables of the atoms' arguments,
   the clause's other variables projected out of the counterexample's cell.

   On random clauses [not g(x, y) \/ P(x)] and [not g(x, y) \/ not Q(x) \/
   P(x)] over two integer positions [x] and two projected integers [y], with
   random linear candidates for [P] and [Q], for every region built:
   - (implied) Z3 proves [G(args) => exists y. g(args, y)]: every point of the
     region has a witness for the projected variables at which the clause's
     pure part fails, so the example is a consequence of the clause;
   - (refutes) Z3 proves [G(args) => atoms false under the candidate];
   - (contains the point) the model's own [x] satisfies [G];
   - (projected) [G] mentions no projected variable: its free variables are
     the example's parameters.
   Mutants that must be caught:
   - a region whose guard has lost a conjunct (the test's own checks must
     fail on some);
   - [G] rewritten before the internal check (a conjunct dropped): the
     internal validity question must refuse some;
   - the same with the internal check off: the test's checks must fail on
     some of what comes back. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let ivar n = (Ident.Tvar n, T_int.SInt)
let var (v, s) = Term.mk_var v s
let i k = T_int.mk_int (Z.of_int k)
let x1 = ivar "x1"
let x2 = ivar "x2"
let y1 = ivar "y1"
let y2 = ivar "y2"
let pv = Ident.Tvar "P"
let qv = Ident.Tvar "Q"
let ppvar = Ident.tvar_to_pvar pv
let qpvar = Ident.tvar_to_pvar qv
let lint = Logic.ExtTerm.of_old_sort T_int.SInt
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (pv, Logic.Sort.mk_fun [ lint; lint; lbool ]);
      (qv, Logic.Sort.mk_fun [ lint; lint; lbool ]);
    ]

let int2 = [ T_int.SInt; T_int.SInt ]
let p_atom args = Formula.mk_atom (Atom.mk_pvar_app ppvar int2 args)
let q_atom args = Formula.mk_atom (Atom.mk_pvar_app qpvar int2 args)

let valid phi =
  match Z3Smt.Z3interface.check_valid ~id:None (get_fenv ()) phi with
  | `Valid -> true
  | _ -> false

let rnd lo hi = lo + Random.int (hi - lo + 1)

let lin cs c ts =
  T_int.mk_sum (i c) (List.map2_exn cs ts ~f:(fun k t -> T_int.mk_mul (i k) t))

let cand (cs, c) args = Formula.mk_atom (T_int.mk_geq (lin cs c args) (i 0))
let xs = [ var x1; var x2 ]

(* a pure part relating the atom positions [x] to the projected [y] *)
let random_guard () =
  let ys = [ var y1; var y2 ] in
  let all = xs @ ys in
  let rel () =
    let t = lin (List.init 4 ~f:(fun _ -> rnd (-2) 2)) (rnd (-3) 3) all in
    match rnd 0 2 with
    | 0 -> Formula.mk_atom (T_int.mk_geq t (i 0))
    | 1 -> Formula.eq t (i 0)
    | _ -> Formula.mk_atom (T_int.mk_gt t (i 0))
  in
  let link = Formula.eq (var y1) (T_int.mk_add (var x1) (i (rnd (-2) 2))) in
  Formula.and_of (link :: List.init (rnd 1 3) ~f:(fun _ -> rel ()))

let random_cand () = ([ rnd (-2) 2; rnd (-2) 2 ], rnd (-3) 3)

(* the P atom of an example: its guard and arguments *)
let p_of (ex : ExClause.t) =
  Set.to_list ex.positive
  |> List.find_map ~f:(function
       | ExAtom.PPApp ((_, cond), ((p, _), args)) when Ident.pvar_equal p ppvar
         ->
           Some (cond, args)
       | _ -> None)

let q_args_of (ex : ExClause.t) =
  Set.to_list ex.negative
  |> List.find_map ~f:(function
       | ExAtom.PPApp (_, ((p, _), args)) when Ident.pvar_equal p qpvar ->
           Some args
       | _ -> None)

let sub_x args =
  Map.Poly.of_alist_exn
    (List.map2_exn [ x1; x2 ] args ~f:(fun (v, _) t -> (v, t)))

let implied cond args g =
  valid
    (Formula.mk_imply cond
       (Formula.exists [ y1; y2 ] (Formula.subst (sub_x args) g)))

let refutes ex cond args ~pc ~qc =
  let parts =
    Formula.mk_neg (cand pc args)
    ::
    (match (qc, q_args_of ex) with
    | Some qc, Some qargs -> [ cand qc qargs ]
    | _ -> [])
  in
  valid (Formula.mk_imply cond (Formula.and_of parts))

let contains_point cond args model =
  try
    let value v =
      List.find_map model ~f:(fun ((y, _), t) ->
          if Stdlib.(y = v) then t else None)
      |> Option.value ~default:(T_int.zero ())
    in
    let sub =
      Map.Poly.of_alist_exn
        (List.filter_map (List.zip_exn args [ x1; x2 ]) ~f:(fun (a, (v, _)) ->
             match a with
             | Term.Var (p, _, _) -> Some (p, value v)
             | _ -> None))
    in
    Evaluator.eval (Formula.subst sub cond)
  with exn when not (Common.Timer.is_async exn) -> false

let projected cond args =
  let params =
    Set.Poly.of_list
      (List.concat_map args ~f:(fun t -> Set.to_list (Term.tvs_of t)))
  in
  Set.is_subset (Formula.tvs_of cond) ~of_:params

let drop_last phi =
  match Formula.conjuncts_list_of phi with
  | [] | [ _ ] -> Formula.mk_true ()
  | l -> Formula.and_of (List.drop_last_exn l)

let () =
  Random.init 20261101;
  let built = ref 0 and refused = ref 0 and cases = ref 0 in
  let weakened_caught = ref 0 in
  let mut_refused = ref 0 and mut_unchecked_caught = ref 0 in
  for _ = 1 to 300 do
    let g = random_guard () in
    let with_q = Random.bool () in
    let pc = random_cand () in
    let qc = if with_q then Some (random_cand ()) else None in
    let clause =
      Formula.or_of
        ((if with_q then [ Formula.mk_neg (q_atom xs) ] else [])
        @ [ Formula.mk_neg g; p_atom xs ])
    in
    let refuted =
      Evaluator.simplify
      @@ Formula.or_of
           ((match qc with
            | Some qc -> [ Formula.mk_neg (cand qc xs) ]
            | None -> [])
           @ [ Formula.mk_neg g; cand pc xs ])
    in
    match
      Z3Smt.Z3interface.check_sat ~id:None (get_fenv ())
        [ Formula.mk_neg refuted ]
    with
    | `Sat model -> (
        incr cases;
        let go ?mutate ?verify () =
          PCSatCommon.ProjectedRegion.example ?mutate ?verify
            ~fenv:(get_fenv ()) ~exi_senv ~clause ~refuted model
        in
        let sound ex cond args =
          refutes ex cond args ~pc ~qc && implied cond args g
        in
        (match go () with
        | Error _ -> incr refused
        | Ok ex -> (
            incr built;
            match p_of ex with
            | None -> check "region has a guarded P atom" false
            | Some (cond, args) ->
                check "refutes" (refutes ex cond args ~pc ~qc);
                check "implied" (implied cond args g);
                check "contains the point" (contains_point cond args model);
                check "projected" (projected cond args);
                if
                  (not (Formula.is_true cond))
                  && not (sound ex (drop_last cond) args)
                then incr weakened_caught));
        (match go ~mutate:drop_last () with
        | Error _ -> incr mut_refused
        | Ok _ -> ());
        match go ~mutate:drop_last ~verify:false () with
        | Error _ -> ()
        | Ok ex -> (
            match p_of ex with
            | Some (cond, args) ->
                if not (sound ex cond args) then incr mut_unchecked_caught
            | None -> ()))
    | _ -> ()
  done;
  printf "cases %d, regions built %d, refused %d\n" !cases !built !refused;
  printf
    "mutants: weakened guard caught %d, internal check refused %d, unchecked \
     mutant caught %d\n"
    !weakened_caught !mut_refused !mut_unchecked_caught;
  check "some regions built" (!built >= 100);
  check "weakened guards caught" (!weakened_caught > 0);
  check "mutated regions refused" (!mut_refused > 0);
  check "unchecked mutants caught" (!mut_unchecked_caught > 0);
  printf "%d checks, %d failed\n" (!oks + !fails) !fails;
  if !fails > 0 then exit 1
