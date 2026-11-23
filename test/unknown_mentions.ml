(* Do the memoised tests of whether a formula mentions an unknown answer as
   their definition does?

   [PCSP.Parser.unknown_mention_tests] keeps each answer for the physical node
   it was asked of and composes a connective's answer from its children's,
   falling back on the definition ([unknown_mention_tests_def]: a free
   variable or a free predicate variable naming an unknown) at a binder or a
   [let] of an unknown's name and at every other shape.  The property held
   here: on every subformula and every atom argument of random formulas --
   predicate applications of unknowns and of ordinary predicates, variables
   named like unknowns, quantifiers and lets that bind an unknown's name or
   another one, subformulas shared physically -- asked in a random order and
   asked twice, the memoised answer is the definition's; and so is the answer of the scoped
   variant ([unknown_mention_tests_scoped], ordinary tables emptied between formulas), made once
   for all formulas and emptied before two of every three.

   Build and run with
     dune build test/unknown_mentions.exe && ./_build/default/test/unknown_mentions.exe *)

open Core
open Ast
module L = LogicOld

let checks = ref 0
let failures = ref 0
let mentioned = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" name)

let unknowns = [ "u1"; "u2" ]
let unknown_tvar (Ident.Tvar n) = List.mem unknowns n ~equal:String.equal
let names = [| "u1"; "u2"; "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))
let int_var () = L.Term.mk_var (Ident.Tvar (pick names)) L.T_int.SInt

let rec rand_term d =
  if d <= 0 || Random.bool () then
    if Random.bool () then int_var () else L.T_int.mk_int (Z.of_int (Random.int 3))
  else
    match Random.int 3 with
    | 0 -> L.T_int.mk_add (rand_term (d - 1)) (rand_term (d - 1))
    | 1 ->
        let x = Ident.Tvar (pick names) in
        L.Term.mk_let_term x L.T_int.SInt (rand_term (d - 1)) (rand_term (d - 1))
    | _ -> L.T_bool.mk_if_then_else (L.T_bool.of_formula (rand_fml (d - 1))) (rand_term (d - 1)) (rand_term (d - 1))

and rand_atom d =
  match Random.int 3 with
  | 0 ->
      let p = Ident.Pvar (if Random.bool () then pick [| "u1"; "u2" |] else "q") in
      L.Formula.mk_atom (L.Atom.mk_pvar_app p [ L.T_int.SInt ] [ rand_term (d - 1) ])
  | _ -> L.Formula.mk_atom (L.T_int.mk_leq (rand_term (d - 1)) (rand_term (d - 1)))

and rand_fml d =
  if d <= 0 then rand_atom 1
  else
    match Random.int 6 with
    | 0 -> L.Formula.mk_and (rand_fml (d - 1)) (rand_fml (d - 1))
    | 1 -> L.Formula.mk_or (rand_fml (d - 1)) (rand_fml (d - 1))
    | 2 -> L.Formula.mk_neg (rand_fml (d - 1))
    | 3 ->
        let x = Ident.Tvar (pick names) in
        (if Random.bool () then L.Formula.mk_forall else L.Formula.mk_exists)
          [ (x, L.T_int.SInt) ] (rand_fml (d - 1))
    | 4 ->
        let x = Ident.Tvar (pick names) in
        L.Formula.mk_let_formula x L.T_int.SInt (rand_term (d - 1)) (rand_fml (d - 1))
    | _ ->
        (* a subformula shared physically by both sides *)
        let s = rand_fml (d - 1) in
        L.Formula.mk_and s (L.Formula.mk_or s (rand_atom d))

let rec subformulas phi acc =
  let acc = phi :: acc in
  match phi with
  | L.Formula.UnaryOp (_, a, _) -> subformulas a acc
  | L.Formula.BinaryOp (_, a, b, _) -> subformulas a (subformulas b acc)
  | L.Formula.Bind (_, _, b, _) -> subformulas b acc
  | L.Formula.LetFormula (_, _, _, b, _) -> subformulas b acc
  | _ -> acc

let rec terms_of phi acc =
  match phi with
  | L.Formula.Atom (L.Atom.App (_, ts, _), _) -> ts @ acc
  | L.Formula.UnaryOp (_, a, _) | L.Formula.Bind (_, _, a, _) -> terms_of a acc
  | L.Formula.BinaryOp (_, a, b, _) -> terms_of a (terms_of b acc)
  | L.Formula.LetFormula (_, _, d, b, _) -> d :: terms_of b acc
  | _ -> acc

let () =
  Random.init 20261003;
  let def_f, def_t = PCSP.Parser.unknown_mention_tests_def unknown_tvar in
  (* the scoped tests ([unknown_mention_tests_scoped]) are made once and emptied between
     formulas, as the relaxation uses them; every third formula is asked without emptying, so
     answers kept from earlier formulas are read too *)
  let scoped_f, scoped_t, clear = PCSP.Parser.unknown_mention_tests_scoped unknown_tvar in
  for i = 1 to 300 do
    let phi = rand_fml (1 + Random.int 6) in
    if i mod 3 <> 0 then clear ();
    let memo_f, memo_t = PCSP.Parser.unknown_mention_tests unknown_tvar in
    let subs = List.permute (subformulas phi []) in
    List.iter (subs @ List.permute subs) ~f:(fun s ->
        let d = def_f s in
        if d then incr mentioned;
        check (sprintf "formula %d" i) (Bool.equal d (memo_f s));
        check (sprintf "formula %d, scoped" i) (Bool.equal d (scoped_f s)));
    let ts = terms_of phi [] in
    List.iter (ts @ ts) ~f:(fun t ->
        check (sprintf "term %d" i) (Bool.equal (def_t t) (memo_t t));
        check (sprintf "term %d, scoped" i) (Bool.equal (def_t t) (scoped_t t)))
  done;
  printf "unknown_mentions: %d checks, %d failures (%d answered true)\n" !checks
    !failures !mentioned;
  if !failures > 0 then exit 1
