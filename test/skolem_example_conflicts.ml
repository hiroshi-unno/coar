(* Unknown numeric witnesses are rigid across universally quantified examples. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0

let check name value =
  if value then incr ok
  else (
    incr failed;
    eprintf "FAIL %s\n" name)

let p = Ident.Pvar "witness_example_P"
let c = Ident.Tvar "witness_example_c"
let d = Ident.Tvar "witness_example_d"
let x = Ident.Tvar "witness_example_x"
let var v = Term.mk_var v T_int.SInt

let atom t =
  if Set.mem (Term.tvs_of t) x then
    ExAtom.mk_ppapp
      (Map.Poly.singleton x T_int.SInt, Formula.mk_true ())
      p [ T_int.SInt ] [ t ]
  else ExAtom.mk_papp p [ T_int.SInt ] [ t ]

let integer n = T_int.mk_int (Z.of_int n)

let clauses constructor args =
  Set.Poly.of_list
    (List.map args ~f:(fun t ->
         let ex = constructor (atom t) in
         (ex, [ ex ])))

let conflict unknowns pos neg =
  match
    ExClauseSet.unit_propagation unknowns
      (clauses ExClause.mk_unit_pos pos)
      (clauses ExClause.mk_unit_neg neg)
      Set.Poly.empty
  with
  | `Unsat _ -> true
  | `Result _ -> false

let () =
  let rigid = Set.Poly.of_list [ c; d ] in
  check "unknown witness need not equal zero"
    (not (conflict rigid [ var c ] [ integer 0 ]));
  check "unknown witness avoids both excluded values"
    (not (conflict rigid [ var c ] [ integer 0; integer 1 ]));
  check "unknown witness stays rigid in negative direction"
    (not (conflict rigid [ integer 0 ] [ var c ]));
  check "distinct unknown witnesses can choose distinct values"
    (not (conflict rigid [ var c ] [ var d ]));
  check "same unknown witness still conflicts"
    (conflict rigid [ var c ] [ var c ]);
  check "ordinary universal parameter still instantiates"
    (conflict rigid [ var x ] [ integer 0 ]);
  check "universal parameter may instantiate to rigid witness"
    (conflict rigid [ var x ] [ var c ]);
  check "identical ground atoms conflict"
    (conflict rigid [ integer 0 ] [ integer 0 ]);
  check "different ground atoms do not conflict"
    (not (conflict rigid [ integer 0 ] [ integer 1 ]));
  check "no unknowns preserves old universal behavior"
    (conflict Set.Poly.empty [ var x ] [ integer 0 ]);
  printf "skolem_example_conflicts: %d ok, %d failed\n" !ok !failed;
  if !failed <> 0 then exit 1
