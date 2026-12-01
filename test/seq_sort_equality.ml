open Core
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label condition =
  if condition then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n%!" label)

let var name sort = Term.mk_var (Ast.Ident.Tvar name) sort

let () =
  let a = Ast.Ident.Svar "a" in
  let poly = Sort.SPoly (Set.Poly.singleton a, Sort.SVar a) in
  let poly' = Sort.SPoly (Set.add Set.Poly.empty a, Sort.SVar a) in
  let seq = T_seq.SSeq poly in
  let s = var "s" seq in
  let free = PCSatCommon.SeqPin.free_sequences (Formula.eq s s) in
  check "free Seq(SPoly) is found without following its comparator closure"
    (match free with
    | [ (x, elem) ] ->
        Ast.Ident.tvar_equal x (Ast.Ident.Tvar "s")
        && Ast.Evaluator.equal_sorts elem poly
    | _ -> false);

  let same_name_other_sort = var "s" poly in
  let mixed =
    Formula.and_of [ Formula.eq s s; Formula.eq same_name_other_sort same_name_other_sort ]
  in
  check "a name used at Seq(SPoly) and SPoly is left unpinned"
    (List.is_empty (PCSatCommon.SeqPin.free_sequences mixed));

  let x = var "x" poly' in
  let candidate =
    Formula.and_of
      [
        Formula.eq x x;
        Formula.mk_exists [ (Ast.Ident.Tvar "z", T_int.SInt) ]
          (Formula.mk_true ());
      ]
  in
  let v = var "v" poly in
  let premise =
    Formula.mk_forall [ (Ast.Ident.Tvar "v", poly) ]
      (Formula.mk_exists [ (Ast.Ident.Tvar "w", T_int.SInt) ]
         (Formula.eq v v))
  in
  let instances, _ =
    PCSatCommon.CongruenceMatch.witness_instances
      (Formula.or_of [ candidate; Formula.mk_neg premise ])
  in
  check "equal independently built SPoly sorts produce a witness instance"
    (not (List.is_empty instances));

  let int_x = var "ix" T_int.SInt in
  let int_candidate =
    Formula.and_of
      [
        Formula.eq int_x int_x;
        Formula.mk_exists [ (Ast.Ident.Tvar "iz", T_int.SInt) ]
          (Formula.mk_true ());
      ]
  in
  let unequal, _ =
    PCSatCommon.CongruenceMatch.witness_instances
      (Formula.or_of [ int_candidate; Formula.mk_neg premise ])
  in
  check "unequal sorts do not produce a witness instance" (List.is_empty unequal);
  printf "sequence sort equality: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
