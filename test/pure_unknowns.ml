(* Does [Z3interface.reduce_pure_unknowns] preserve satisfiability with the
   unknowns read as uninterpreted predicates, introduce no unknown and never
   grow a formula?

   Random lists of formulas over nullary unknowns P0..P5 (negations,
   conjunctions, disjunctions, implications, equivalences, exclusive ors,
   quantifiers over an unused variable, [let] formulas), so that the
   satisfiability of a list is decided by enumerating the 64 interpretations;
   the list and its reduction are compared that way.  A mutant that replaces
   an unknown occurring at both polarities is told apart, and the reduction is
   checked to fire (to replace something) on many lists.

     dune build test/pure_unknowns.exe && ./_build/default/test/pure_unknowns.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let n = 6
let pvar i = Ident.Pvar (sprintf "P%d" i)

let rec eval env = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar p, _), _, _), _) ->
      env (Int.of_string (String.drop_prefix p 1))
  | Formula.Atom _ -> failwith "unexpected atom"
  | Formula.UnaryOp (Not, a, _) -> not (eval env a)
  | Formula.BinaryOp (And, a, b, _) -> eval env a && eval env b
  | Formula.BinaryOp (Or, a, b, _) -> eval env a || eval env b
  | Formula.BinaryOp (Imply, a, b, _) -> (not (eval env a)) || eval env b
  | Formula.BinaryOp (Iff, a, b, _) -> Bool.equal (eval env a) (eval env b)
  | Formula.BinaryOp (Xor, a, b, _) -> not (Bool.equal (eval env a) (eval env b))
  | Formula.Bind (_, _, a, _) -> eval env a
  | Formula.LetFormula (_, _, _, a, _) -> eval env a
  | Formula.LetRec _ -> failwith "unexpected letrec"

let sat phis =
  List.exists (List.init (1 lsl n) ~f:Fn.id) ~f:(fun bits ->
      let env i = bits land (1 lsl i) <> 0 in
      List.for_all phis ~f:(eval env))

let gen rng =
  let int k = Random.State.int rng k in
  let rec phi d =
    if d <= 0 then
      match int 8 with
      | 0 -> Formula.mk_true ()
      | 1 -> Formula.mk_false ()
      | _ -> Formula.mk_atom (Atom.mk_pvar_app (pvar (int n)) [] [])
    else
      match int 9 with
      | 0 | 1 -> Formula.mk_neg (phi (d - 1))
      | 2 -> Formula.mk_and (phi (d - 1)) (phi (d - 1))
      | 3 | 4 -> Formula.mk_or (phi (d - 1)) (phi (d - 1))
      | 5 -> Formula.mk_imply (phi (d - 1)) (phi (d - 1))
      | 6 -> if int 3 = 0 then Formula.mk_iff (phi 0) (phi 0) else Formula.mk_xor (phi 0) (phi 0)
      | 7 -> Formula.mk_forall [ (Ident.Tvar "x", T_int.SInt) ] (phi (d - 1))
      | _ ->
          Formula.mk_let_formula (Ident.Tvar "y") T_int.SInt (T_int.mk_int Z.one)
            (phi (d - 1))
  in
  List.init (1 + int 4) ~f:(fun _ -> phi (1 + int 3))

(* the mutant: every unknown occurring anywhere replaced by [true] *)
let mutant phis =
  List.map phis ~f:(fun phi ->
      Formula.map_atom phi ~f:(function
        | Atom.App (Predicate.Var _, _, _) -> Formula.mk_true ()
        | a -> Formula.mk_atom a))

let () =
  let rng = Random.State.make [| 5 |] in
  let fired = ref 0 and mutant_differs = ref 0 in
  for i = 1 to 20000 do
    let phis = gen rng in
    let red = Z3Smt.Z3interface.reduce_pure_unknowns phis in
    check (sprintf "case %d: satisfiability" i) (Bool.equal (sat phis) (sat red));
    let pvs l = Set.Poly.union_list (List.map l ~f:Formula.pvs_of) in
    check (sprintf "case %d: no new unknown" i) (Set.is_subset (pvs red) ~of_:(pvs phis));
    check (sprintf "case %d: no larger" i)
      (List.sum (module Int) red ~f:Formula.ast_size
       <= List.sum (module Int) phis ~f:Formula.ast_size);
    if not (List.equal Poly.equal red phis) then incr fired;
    if not (Bool.equal (sat phis) (sat (mutant phis))) then incr mutant_differs
  done;
  check "the reduction fires" (!fired > 1000);
  check "the replace-everything mutant is told apart" (!mutant_differs > 0);
  printf "fired on %d of 20000 lists; the mutant changes satisfiability on %d\n"
    !fired !mutant_differs;
  printf "pure_unknowns: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
