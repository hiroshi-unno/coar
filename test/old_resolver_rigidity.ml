(* Shared existential symbols must stay fixed when matching decided examples.
   These helpers run after a preceding resolution step has removed a trigger
   atom, so their residual clauses can still contain universal parameters. *)
open Core
open Ast
open Ast.LogicOld

module R =
  Resolution.OldResolver.Make
    (struct
      let config = Resolution.OldResolver.Config.{ verbose = false }
    end)
    (struct
      let problem = PCSP.Problem.of_clauses Set.Poly.empty
    end)

let ok = ref 0
let failed = ref 0

let check name value =
  if value then incr ok
  else (
    incr failed;
    eprintf "FAIL %s\n" name)

let c = Ident.Tvar "old_resolver_shared_c"
let x = Ident.Tvar "old_resolver_universal_x"
let p = Ident.Pvar "old_resolver_P"
let q = Ident.Pvar "old_resolver_Q"
let v name = Term.mk_var name T_int.SInt
let integer n = T_int.mk_int (Z.of_int n)
let atom args = Atom.mk_pvar_app p [ T_int.SInt; T_int.SInt ] args
let logic_atom args = Logic.ExtTerm.of_old_formula (Formula.mk_atom (atom args))

let senv =
  Map.Poly.of_alist_exn
    [
      (c, Logic.ExtTerm.of_old_sort T_int.SInt);
      ( Ident.pvar_to_tvar p,
        Logic.Sort.mk_fun
          [
            Logic.ExtTerm.of_old_sort T_int.SInt;
            Logic.ExtTerm.of_old_sort T_int.SInt;
            Logic.ExtTerm.SBool;
          ] );
      (Ident.pvar_to_tvar q, Logic.Sort.mk_fun [ Logic.ExtTerm.SBool ]);
    ]

let singleton = Set.Poly.singleton
let empty = Set.Poly.empty
let pure_false = Logic.ExtTerm.of_old_formula (Formula.mk_false ())

let example ?(params = Map.Poly.empty) args =
  if Map.is_empty params then ExAtom.mk_papp p [ T_int.SInt; T_int.SInt ] args
  else
    ExAtom.mk_ppapp
      (params, Formula.mk_true ())
      p [ T_int.SInt; T_int.SInt ] args

let run_c0x1 ?(example_params = Map.Poly.empty) ~negative args example_args =
  let a = logic_atom args in
  let ps, ns =
    if negative then (empty, singleton a) else (singleton a, empty)
  in
  let clause =
    ( Map.Poly.singleton x (Logic.ExtTerm.of_old_sort T_int.SInt),
      ps,
      ns,
      pure_false )
  in
  let ex = example ~params:example_params example_args in
  let pos, neg =
    if negative then (singleton (ExClause.mk_unit_pos ex), empty)
    else (empty, singleton (ExClause.mk_unit_neg ex))
  in
  let undecided =
    singleton
      ExClause.
        {
          positive = Set.Poly.of_list [ ex; ExAtom.mk_papp q [] [] ];
          negative = empty;
        }
  in
  R.For_test.gen_uclause_c0x1 senv undecided (singleton clause) (pos, neg)

let run_c1 ?(example_params = Map.Poly.empty) ~negative args example_args =
  let a = logic_atom args in
  let target =
    Logic.ExtTerm.of_old_formula (Formula.mk_atom (Atom.mk_pvar_app q [] []))
  in
  let ps, ns =
    if negative then (singleton a, singleton target)
    else (singleton target, singleton a)
  in
  let clause =
    ( Map.Poly.singleton x (Logic.ExtTerm.of_old_sort T_int.SInt),
      ps,
      ns,
      pure_false )
  in
  let ex = example ~params:example_params example_args in
  let pos, neg =
    if negative then (empty, singleton (ExClause.mk_unit_neg ex))
    else (singleton (ExClause.mk_unit_pos ex), empty)
  in
  let pos', neg' =
    R.For_test.gen_uclause_c1 senv empty (singleton clause) (pos, neg)
  in
  Set.length pos' + Set.length neg' > Set.length pos + Set.length neg

let run_joint_c1 ~negative ~consistent =
  let target =
    Logic.ExtTerm.of_old_formula (Formula.mk_atom (Atom.mk_pvar_app q [] []))
  in
  let lower = logic_atom [ v x; integer 0 ] in
  let upper = logic_atom [ v x; integer 1 ] in
  let ps, ns =
    if negative then (singleton lower, Set.Poly.of_list [ target; upper ])
    else (Set.Poly.of_list [ target; upper ], singleton lower)
  in
  let clause =
    ( Map.Poly.singleton x (Logic.ExtTerm.of_old_sort T_int.SInt),
      ps,
      ns,
      pure_false )
  in
  let low_ex = example [ integer 0; integer 0 ] in
  let high_ex = example [ integer (if consistent then 0 else 1); integer 1 ] in
  let pos, neg =
    if negative then
      ( singleton (ExClause.mk_unit_pos high_ex),
        singleton (ExClause.mk_unit_neg low_ex) )
    else
      ( singleton (ExClause.mk_unit_pos low_ex),
        singleton (ExClause.mk_unit_neg high_ex) )
  in
  let pos', neg' =
    R.For_test.gen_uclause_c1 senv empty (singleton clause) (pos, neg)
  in
  Set.length pos' + Set.length neg' > Set.length pos + Set.length neg

let () =
  List.iter [ false; true ] ~f:(fun negative ->
      let side = if negative then "negative" else "positive" in
      List.iter
        [
          ( "different rigid value",
            [ v x; v c ],
            [ integer 0; integer 1 ],
            false );
          ("identical rigid value", [ v x; v c ], [ integer 0; v c ], true);
          ( "universal parameter",
            [ v x; integer 1 ],
            [ integer 0; integer 1 ],
            true );
        ]
        ~f:(fun (name, args, example_args, expected) ->
          check
            ("c0x1 " ^ side ^ " " ^ name)
            (Bool.equal
               (Option.is_none (run_c0x1 ~negative args example_args))
               expected);
          check
            ("c1 " ^ side ^ " " ^ name)
            (Bool.equal (run_c1 ~negative args example_args) expected));
      let z = Ident.Tvar "old_resolver_example_z" in
      let example_params = Map.Poly.singleton z T_int.SInt in
      let args = [ v x; v c ] in
      let example_args = [ v z; integer 1 ] in
      check
        ("c0x1 " ^ side ^ " declines independent example parameters")
        (Option.is_some (run_c0x1 ~example_params ~negative args example_args));
      check
        ("c1 " ^ side ^ " declines independent example parameters")
        (not (run_c1 ~example_params ~negative args example_args));
      check
        ("c1 " ^ side ^ " rejects incompatible cross-polarity substitutions")
        (not (run_joint_c1 ~negative ~consistent:false));
      check
        ("c1 " ^ side ^ " derives with compatible cross-polarity substitutions")
        (run_joint_c1 ~negative ~consistent:true));
  printf "old_resolver_rigidity: %d ok, %d failed\n" !ok !failed;
  if !failed <> 0 then exit 1
