(* Does the one-pass occurrence count argument reduction uses
   ([DimReducer.OccurCounts]) give every variable the count
   [Formula.occur_times] and [Atom.occur_times] give it?

   Argument reduction records, for each clause, how often each of its
   variables occurs.  It asked the one-variable functions once per variable,
   which costs the variables times the clause's size; the table is now built
   in one traversal.  Compared here on random first-order formulas over
   integer terms with additions, nested term and formula lets (a use of a
   let-bound variable counts the definition's variables), formulas embedded
   in terms, predicate applications, negation, both connectives and
   quantifiers, and on sets of atoms: for every variable [Formula.tvs_of]
   (or [Atom.tvs_of]) reports, the two counts must be equal.

   Build and run with
     dune build test/occur_counts.exe && ./_build/default/test/occur_counts.exe *)
open Core
open Ast
open Common.Ext
open Ast.LogicOld
module OC = Preprocessing.DimReducer.OccurCounts

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let rnd = Random.State.make [| 20261003 |]
let free = Array.init 4 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let let_count = ref 0
let pvar = Ident.Pvar "P"

let rec term lets depth =
  let pick_var () =
    let pool = Array.append free (Array.of_list lets) in
    Term.mk_var pool.(Random.State.int rnd (Array.length pool)) T_int.SInt
  in
  if depth <= 0 then
    if Random.State.int rnd 3 = 0 then
      T_int.mk_int (Z.of_int (Random.State.int rnd 5))
    else pick_var ()
  else
    match Random.State.int rnd 6 with
    | 0 | 1 -> T_int.mk_add (term lets (depth - 1)) (term lets (depth - 1))
    | 2 ->
        incr let_count;
        let v = Ident.Tvar (sprintf "l%d" !let_count) in
        let def = term lets (depth - 1) in
        Term.mk_let_term v T_int.SInt def (term (v :: lets) (depth - 1))
    | 3 ->
        T_bool.ifte
          (formula lets (depth - 1))
          (term lets (depth - 1))
          (term lets (depth - 1))
    | _ -> pick_var ()

and atom lets depth =
  match Random.State.int rnd 4 with
  | 0 -> Atom.mk_true ()
  | 1 -> T_int.mk_leq (term lets depth) (term lets depth)
  | 2 -> T_bool.mk_eq (term lets depth) (term lets depth)
  | _ ->
      Atom.mk_pvar_app pvar [ T_int.SInt; T_int.SInt ]
        [ term lets depth; term lets depth ]

and formula lets depth =
  if depth <= 0 then Formula.mk_atom (atom lets 0)
  else
    match Random.State.int rnd 7 with
    | 0 -> Formula.mk_and (formula lets (depth - 1)) (formula lets (depth - 1))
    | 1 -> Formula.mk_or (formula lets (depth - 1)) (formula lets (depth - 1))
    | 2 -> Formula.mk_neg (formula lets (depth - 1))
    | 3 ->
        Formula.mk_forall
          [ (free.(Random.State.int rnd 4), T_int.SInt) ]
          (formula lets (depth - 1))
    | 4 ->
        incr let_count;
        let v = Ident.Tvar (sprintf "l%d" !let_count) in
        let def = term lets (depth - 1) in
        Formula.mk_let_formula v T_int.SInt def
          (formula (v :: lets) (depth - 1))
    | _ -> Formula.mk_atom (atom lets (depth - 1))

let () =
  for i = 0 to 2999 do
    let phi = formula [] (1 + (i % 6)) in
    let counts = OC.of_formula phi in
    Set.iter (Formula.tvs_of phi) ~f:(fun x ->
        check
          (sprintf "formula %d, %s" i (Ident.name_of_tvar x))
          (Formula.occur_times x phi = OC.find counts x));
    let atoms =
      Set.Poly.of_list (List.init (1 + (i % 4)) ~f:(fun _ -> atom [] (i % 5)))
    in
    let counts = OC.of_atoms atoms in
    Set.iter (Set.concat_map atoms ~f:Atom.tvs_of) ~f:(fun x ->
        check
          (sprintf "atoms %d, %s" i (Ident.name_of_tvar x))
          (Set.sum (module Int) atoms ~f:(Atom.occur_times x) = OC.find counts x))
  done;
  printf "occur_counts: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
