open Core
open Ast
open Ast.LogicOld
module W = PCSat.WitnessChecker

let example positive n =
  let atom = ExAtom.mk_papp (Ident.Pvar "P") [T_int.SInt]
      [T_int.mk_int (Z.of_int n)] in
  let clause = if positive then ExClause.mk_unit_pos atom else ExClause.mk_unit_neg atom in
  { PCSatCommon.UnsatWitness.clause; sources = []; derivation = None; parents = [] }

let failures = ref 0

let run label poss negs answers expected =
  let pending = ref answers in
  let check ~id:_ ~timeout:_ _ _ =
    match !pending with
    | [] -> failwith "unexpected extra query"
    | x :: xs -> pending := xs; x in
  let result = W.conflicting_pair ~check ~id:None Map.Poly.empty poss negs in
  let tag = function W.Passed -> "passed" | W.Failed _ -> "failed" | W.Unchecked _ -> "unchecked" in
  printf "%s: %s\n" label (tag result);
  if not (String.equal (tag result) expected) then incr failures

let () =
  let p = example true 0 and n = example false 0 in
  run "unknown then conflict, negative list" [p] [n;n]
    [`Unknown "injected"; `Sat []] "passed";
  run "unknown then disjoint, positive list" [p;p] [n]
    [`Unknown "injected"; `Unsat] "unchecked";
  run "all disjoint" [p;p] [n] [`Unsat;`Unsat] "failed";
  run "conflict short circuits" [p;p] [n] [`Sat []] "passed";
  run "no pair" [] [n] [] "unchecked";
  run "disjoint then unknown" [p;p] [n] [`Unsat; `Unknown "injected"] "unchecked";
  run "timeout then conflict" [p] [n;n] [`Timeout; `Sat []] "passed";
  let native label pos neg expected =
    let result = W.conflicting_pair ~id:None Map.Poly.empty pos neg in
    let actual = match result with W.Passed -> "passed" | W.Failed _ -> "failed" | W.Unchecked _ -> "unchecked" in
    printf "%s: %s\n" label actual;
    if not (String.equal actual expected) then incr failures in
  native "native overlap" [p] [n] "passed";
  native "native disjoint" [p] [example false 1] "failed";
  assert (!failures = 0)
