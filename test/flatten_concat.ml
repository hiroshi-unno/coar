(* Does the accumulator form of flattening a chain of sequence concatenations
   ([PCSatCommon.SeqInstantiation.flatten_concat]) give the list its
   definition ([flatten_concat_def]) gives, in the same order?

   The definition appends the left operand's list at every node, which is
   quadratic on a left-nested chain; the accumulator form builds the list in
   one pass.  The property held here: on 3000 random concatenation trees over
   sequence variables, units and empty sequences (left-nested, right-nested
   and mixed), and on left- and right-nested chains of up to 3000 operands,
   the two lists are equal; and a left-nested chain of 200,000 operands is
   flattened in under a second.

   Build and run with
     dune build test/flatten_concat.exe && ./_build/default/test/flatten_concat.exe *)

open Core
open Ast
open Ast.LogicOld
module S = PCSatCommon.SeqInstantiation

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" name)

let se = T_int.SInt
let ss = T_seq.SSeq se
let var i = Term.mk_var (Ident.Tvar (sprintf "s%d" i)) ss

let leaf () =
  match Random.int 4 with
  | 0 -> T_seq.mk_empty se
  | 1 -> T_seq.mk_unit se (T_int.mk_int (Z.of_int (Random.int 5)))
  | _ -> var (Random.int 6)

let rec tree d =
  if d <= 0 || Random.int 4 = 0 then leaf ()
  else T_seq.mk_concat se (tree (d - 1)) (tree (d - 1))

let same t = Stdlib.( = ) (S.flatten_concat t) (S.flatten_concat_def t)

let () =
  Random.init 20261003;
  for i = 1 to 3000 do
    check (sprintf "random %d" i) (same (tree (1 + Random.int 7)))
  done;
  List.iter [ 1; 2; 10; 300; 3000 ] ~f:(fun n ->
      let ops = List.init n ~f:var in
      let left = List.reduce_exn ops ~f:(T_seq.mk_concat se) in
      let right = List.reduce_exn (List.rev ops) ~f:(fun a b -> T_seq.mk_concat se b a) in
      check (sprintf "left %d" n) (same left);
      check (sprintf "right %d" n) (same right));
  let big = List.reduce_exn (List.init 200_000 ~f:(fun i -> var (i % 7))) ~f:(T_seq.mk_concat se) in
  let t0 = Core_unix.gettimeofday () in
  let n = List.length (S.flatten_concat big) in
  let dt = Core_unix.gettimeofday () -. t0 in
  check "200k operands" (n = 200_000 && Float.(dt < 1.0));
  printf "flatten_concat: %d checks, %d failures (200k chain in %.3f s)\n" !checks !failures dt;
  if !failures > 0 then exit 1
