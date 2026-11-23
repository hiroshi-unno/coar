(* Does [Z3interface.seq_reads_as_arrays] (behind [z3.words.seq_as_arrays],
 * the sequence reading of the words questions) keep its contract?
 *
 *   - it is a weakening: on random conjunctions of reads, lengths and stores
 *     of two sequences, whenever the result is [unsat] the input is not
 *     [sat] (asked of Z3), and whenever the input is [sat] the result is not
 *     [unsat];
 *   - no sequence-sorted term is left in the result;
 *   - reads and lengths keep what a proof needs: [len s = 3, nth s 0 = 5,
 *     nth s 0 != 5] stays [unsat]; a read of a store at its index inside the
 *     sequence gives the stored value ([unsat] with [!= 7]), and outside it
 *     says nothing ([sat]);
 *   - a conjunct with a concatenation is dropped, and one under a binder too.
 *
 * Build and run with
 *   dune build test/words_seq_arrays.exe && ./_build/default/test/words_seq_arrays.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let fenv = Map.Poly.empty
let si = T_int.SInt
let sq = T_seq.mk_seq_sort si
let sv n = Term.mk_var (Ident.Tvar n) sq
let iv n = Term.mk_var (Ident.Tvar n) si
let i k = T_int.from_int k
let nth s j = T_seq.mk_nth si s j
let len s = T_seq.mk_len si s
let store s j e = T_seq.mk_store si s j e
let eq a b = Formula.eq a b
let neq a b = Formula.mk_atom (T_bool.mk_neq a b)
let abs = Z3Smt.Z3interface.seq_reads_as_arrays

let sat phis =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv phis with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Unknown

let no_seq phis =
  List.for_all phis ~f:(fun phi ->
      let left = ref false in
      ignore
        (Formula.map_term phi ~f:(fun t ->
             (match Term.sort_of t with
             | T_seq.SSeq _ -> left := true
             | _ | (exception _) -> ());
             t));
      not !left)

let () =
  let s = sv "s" and t = sv "t" in
  let r = abs [ eq (len s) (i 3); eq (nth s (i 0)) (i 5); neq (nth s (i 0)) (i 5) ] in
  check "reads kept: unsat" (Stdlib.( = ) (sat r) `Unsat);
  check "reads kept: no sequence left" (no_seq r);
  let base k = [ eq (len s) (i k); neq (nth (store s (i 1) (i 7)) (i 1)) (i 7) ] in
  check "store read inside: unsat" (Stdlib.( = ) (sat (abs (base 3))) `Unsat);
  check "store read outside: sat" (Stdlib.( = ) (sat (abs (base 1))) `Sat);
  let cc = abs [ eq s (T_seq.mk_concat si t t); neq (len s) (T_int.mk_add (len t) (len t)) ] in
  check "concatenation dropped: sat" (Stdlib.( = ) (sat cc) `Sat);
  check "concatenation dropped: no sequence left" (no_seq cc);
  let q =
    abs
      [ Formula.forall [ (Ident.Tvar "k", si) ] (eq (nth s (iv "k")) (i 0));
        neq (nth s (i 2)) (i 0); eq (len s) (i 4) ]
  in
  check "a quantified conjunct dropped: sat" (Stdlib.( = ) (sat q) `Sat);
  (* random conjunctions *)
  Random.init 11;
  let seqs = [| s; t |] in
  let rs () = seqs.(Random.int 2) in
  let rt () =
    match Random.int 4 with
    | 0 -> i (Random.int 3)
    | 1 -> iv (if Random.bool () then "x" else "y")
    | 2 -> len (rs ())
    | _ -> nth (rs ()) (i (Random.int 3))
  in
  let rterm () =
    if Random.int 3 = 0 then nth (store (rs ()) (rt ()) (rt ())) (rt ())
    else rt ()
  in
  let rlit () =
    let a = rterm () and b = rterm () in
    match Random.int 3 with
    | 0 -> eq a b
    | 1 -> neq a b
    | _ -> Formula.leq a b
  in
  let unsat_abs = ref 0 in
  for k = 1 to 150 do
    let phis = List.init (Int.( + ) 2 (Random.int 4)) ~f:(fun _ -> rlit ()) in
    let r = abs phis in
    let so = sat phis and sa = sat r in
    if Stdlib.( = ) sa `Unsat then incr unsat_abs;
    check (sprintf "random %d: no sequence left" k) (no_seq r);
    check
      (sprintf "random %d: a weakening" k)
      (not (Stdlib.( = ) sa `Unsat && Stdlib.( = ) so `Sat))
  done;
  check "random: some abstraction unsat" (!unsat_abs > 0);
  printf "words_seq_arrays: %d ok, %d violations (%d random abstractions unsat)\n"
    !ok !bad !unsat_abs;
  if !bad > 0 then exit 1
