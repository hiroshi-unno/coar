open Core
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n%!" label)

let () =
  let a = Ast.Ident.Svar "a" in
  let poly = Sort.SPoly (Set.Poly.singleton a, T_int.SInt) in
  let poly' = Sort.SPoly (Set.add Set.Poly.empty a, T_int.SInt) in
  let x = Ast.Ident.Tvar "x" in
  let p = Ast.Ident.Pvar "P" in
  let atom = Atom.pvar_app_of_senv p [ (x, poly) ] in
  let guarded = (atom, Set.Poly.singleton 1) in
  check "a guarded atom containing SPoly equals itself"
    (MuCyc.Sequent.equal_gatom guarded guarded);
  let simplified =
    MuCyc.Sequent.simplify
      {
        eqvars = Map.Poly.singleton x poly;
        left_atms = [ guarded; guarded ];
        left_phi = Formula.mk_true ();
        right_atms = [];
        right_phi = Formula.mk_false ();
      }
  in
  check "simplification deduplicates physically shared guarded atoms"
    (List.length simplified.left_atms = 1);
  let formula = Formula.mk_true () in
  let s sort =
    {
      MuCyc.Sequent.eqvars = Map.Poly.singleton x sort;
      left_atms = [ guarded ];
      left_phi = formula;
      right_atms = [];
      right_phi = Formula.mk_false ();
    }
  in
  check "light equality accepts a sequent containing SPoly"
    (MuCyc.Sequent.equal_light (s poly) (s poly));
  check "extensionally equal SPoly environments compare exactly"
    (MuCyc.Sequent.equal_light (s poly) (s poly'));
  printf "MuCyc sequent equality: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
