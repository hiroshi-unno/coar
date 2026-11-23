(* Does [Formula.rm_quant_shared] return what [Formula.rm_quant] returns, and
 * keep the sharing of its input?
 *
 * The predicate eliminator removes the quantifiers of every formula of a
 * round, and [rm_quant] walks each formula as a tree, rebuilding a node shared
 * on several paths once per path; [rm_quant_shared] computes each connective's
 * result once per table (the node compared by physical identity, the polarity
 * as its context) and returns atoms as they are.
 *
 * Part 1: 3000 random sets of formulas built as graphs: a pool of nodes where
 * each new node combines earlier ones (so a node is reached on many paths, and
 * under both polarities through negations and implications), with atoms,
 * negations, conjunctions, disjunctions, implications, universal and
 * existential quantifiers and lets.  For every formula the bound variables and
 * the formula [rm_quant_shared] returns, with a table of its own and with one
 * table for the whole set (as the eliminator calls it), must equal
 * [rm_quant]'s under [Stdlib.compare] (and the variable sets under
 * [Set.equal]); no fresh name may be drawn; the results of the whole set must
 * take no more heap words than [rm_quant]'s, and fewer on some sets.
 *
 * Part 2: a mutant that keys the table on the node alone, forgetting the
 * polarity, must be told apart on some set: a node met under both polarities
 * keeps a quantifier on one side only.
 *
 *   dune build test/rm_quant_shared.exe && ./_build/default/test/rm_quant_shared.exe *)

open Core
open Ast
open Ast.LogicOld

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z"; "b0"; "b1" |]
let pick a = a.(Random.int (Array.length a))

let atom () =
  match Random.int 4 with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 4))
  | 1 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 2 ->
      Formula.mk_atom
        (Atom.mk_pvar_app (Ident.Pvar "P") [ int_s ] [ v (pick vars) ])
  | _ -> Formula.eq (v (pick vars)) (num (Random.int 3))

(* a pool built bottom-up: every node after the first few combines earlier
   nodes, so the later nodes are graphs with much sharing *)
let random_set () =
  let n = 8 + Random.int 40 in
  let pool = Array.create ~len:n (Formula.mk_true ()) in
  for i = 0 to n - 1 do
    let earlier () = if i = 0 then atom () else pool.(Random.int i) in
    pool.(i) <-
      (if i < 4 then atom ()
       else
         match Random.int 9 with
         | 0 -> atom ()
         | 1 -> Formula.mk_neg (earlier ())
         | 2 -> Formula.mk_and (earlier ()) (earlier ())
         | 3 -> Formula.mk_or (earlier ()) (earlier ())
         | 4 -> Formula.mk_imply (earlier ()) (earlier ())
         | 5 ->
             Formula.mk_forall
               [ (Ident.Tvar (Printf.sprintf "b%d" (Random.int 2)), int_s) ]
               (earlier ())
         | 6 ->
             Formula.mk_exists
               [ (Ident.Tvar (Printf.sprintf "b%d" (Random.int 2)), int_s) ]
               (earlier ())
         | 7 ->
             Formula.mk_let_formula (Ident.Tvar "l") int_s
               (num (Random.int 3))
               (earlier ())
         | _ -> Formula.mk_and (earlier ()) (Formula.mk_neg (earlier ())))
  done;
  List.init (1 + Random.int 4) ~f:(fun _ -> pool.(n - 1 - Random.int (min n 6)))

(* the mutant: the table keyed on the node alone *)
let rm_quant_mutant phi =
  let tbl = PhysMemo.create () in
  let rec go forall phi =
    match phi with
    | Formula.Atom _ -> (Set.Poly.empty, phi)
    | _ -> PhysMemo.memo tbl phi () () (fun () -> node forall phi)
  and node forall = function
    | Formula.UnaryOp (Not, phi, info) ->
        let senv, phi' = go (not forall) phi in
        (senv, Formula.mk_unop ~info Not phi')
    | BinaryOp (((And | Or) as op), phi1, phi2, info) ->
        let senv1, phi1' = go forall phi1 in
        let senv2, phi2' = go forall phi2 in
        (Set.union senv1 senv2, Formula.mk_binop ~info op phi1' phi2')
    | BinaryOp (Imply, phi1, phi2, info) ->
        let senv1, phi1' = go (not forall) phi1 in
        let senv2, phi2' = go forall phi2 in
        (Set.union senv1 senv2, Formula.mk_binop ~info Imply phi1' phi2')
    | Bind (Forall, senv, phi1, _) when forall ->
        let senv', phi' = go forall phi1 in
        (Set.union (Set.Poly.of_list senv) senv', phi')
    | Bind (Exists, senv, phi1, _) when not forall ->
        let senv', phi' = go forall phi1 in
        (Set.union (Set.Poly.of_list senv) senv', phi')
    | LetFormula (var, sort, def, body, info) ->
        let senv, body' = go forall body in
        (senv, Formula.mk_let_formula ~info var sort def body')
    | phi -> Formula.rm_quant ~forall phi
  in
  go true phi

let same (s1, p1) (s2, p2) = Set.equal s1 s2 && Stdlib.compare p1 p2 = 0

let () =
  Random.init 20261122;
  let sets = 3000 in
  let fails = ref 0 and checks = ref 0 and fewer = ref 0 and more = ref 0 in
  let mutant_caught = ref 0 in
  let words x = Stdlib.Obj.reachable_words (Stdlib.Obj.repr x) in
  for _ = 1 to sets do
    let phis = random_set () in
    let stamp = Ident.fresh_stamp () in
    let plain = List.map phis ~f:(Formula.rm_quant ~forall:true) in
    let own = List.map phis ~f:(fun phi -> Formula.rm_quant_shared phi) in
    let tbl = PhysMemo.create () in
    let one = List.map phis ~f:(Formula.rm_quant_shared ~tbl ~forall:true) in
    if Ident.fresh_stamp () <> stamp then (
      incr fails;
      Stdlib.Printf.printf "FAIL: a fresh name was drawn\n");
    List.iter2_exn plain (List.zip_exn own one) ~f:(fun p (o, s) ->
        checks := !checks + 2;
        if not (same p o) then (
          incr fails;
          Stdlib.Printf.printf "FAIL: own table differs on %s\n"
            (Formula.str_of (snd p)));
        if not (same p s) then (
          incr fails;
          Stdlib.Printf.printf "FAIL: one table differs on %s\n"
            (Formula.str_of (snd p))));
    let wp = words (List.map plain ~f:snd)
    and ws = words (List.map one ~f:snd) in
    if ws < wp then incr fewer else if ws > wp then incr more;
    if
      List.exists2_exn plain phis ~f:(fun p phi ->
          not (same p (rm_quant_mutant phi)))
    then incr mutant_caught
  done;
  if !more > 0 then (
    incr fails;
    Stdlib.Printf.printf "FAIL: %d sets took more words than rm_quant's\n" !more);
  if !fewer = 0 then (
    incr fails;
    Stdlib.Printf.printf "FAIL: no set took fewer words\n");
  if !mutant_caught = 0 then (
    incr fails;
    Stdlib.Printf.printf "FAIL: the polarity-blind mutant was not told apart\n");
  Stdlib.Printf.printf
    "rm_quant_shared: %d sets, %d checks, %d failures; fewer words on %d sets, \
     more on %d; mutant told apart on %d sets\n"
    sets !checks !fails !fewer !more !mutant_caught;
  if !fails > 0 then exit 1
