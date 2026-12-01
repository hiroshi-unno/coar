(* Does the on-demand enumeration of the functional-unknown assumptions
   ([PCSatCommon.FnAssume.candidate_tuples], [coefficient_vectors]) give
   exactly the first [max] elements of the eager definitions
   ([candidate_tuples_def], [coefficient_vectors_def]), in the same order?

   The eager definitions build every tuple before taking the first [max]:
   [2^k + k * 2^(k-1) * |guards| * 2] tuples for [k] functional unknowns,
   which with sixteen unknowns of fourteen to eighteen integer inputs passed
   6 GB.  The property held here: on 400 random sets of up to four unknowns
   with one to four inputs each and a [max] drawn below, at and above the
   number of constant tuples and the total, the lists of definitions (unknown,
   parameters, printed formula) are equal element by element; the coefficient
   vectors agree for every length up to 8; and sixteen unknowns of sixteen
   inputs yield their first 200 tuples in under a second.

   Build and run with
     dune build test/fn_assume_lazy.exe && ./_build/default/test/fn_assume_lazy.exe *)

open Core
open Ast
open Ast.LogicOld
module F = PCSatCommon.FnAssume

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" name)

let unknown name n_inputs =
  {
    F.pvar = Ident.Pvar name;
    params =
      List.init (n_inputs + 1) ~f:(fun i -> (Ident.Tvar (sprintf "x%d" i), T_int.SInt));
  }

let key_of_def (Ident.Pvar p, (params, phi)) =
  sprintf "%s(%s) := %s" p
    (String.concat ~sep:"," (List.map params ~f:(fun (Ident.Tvar v, _) -> v)))
    (Formula.str_of phi)

let key_of_tuple defs = List.map defs ~f:key_of_def

let same_tuples a b =
  List.equal (List.equal String.equal) (List.map a ~f:key_of_tuple)
    (List.map b ~f:key_of_tuple)

let random_us () =
  let k = 1 + Random.int 4 in
  List.init k ~f:(fun i -> unknown (sprintf "f%d" i) (1 + Random.int 4))

let () =
  Random.init 20261127;
  for trial = 1 to 400 do
    let us = random_us () in
    let full = F.candidate_tuples_def us in
    let total = List.length full in
    let level0 = 1 lsl List.length us in
    let maxes =
      [ 0; 1; level0 - 1; level0; level0 + 1; 1 + Random.int (total + 1); 200; total; total + 3 ]
    in
    List.iter maxes ~f:(fun max ->
        check
          (sprintf "trial %d max %d (total %d)" trial max total)
          (same_tuples (F.candidate_tuples ~max us) (List.take full max)))
  done;
  check "negative max gives []" (List.is_empty (F.candidate_tuples ~max:(-1) [ unknown "f" 2 ]));
  for n = 0 to 8 do
    check
      (sprintf "coefficient vectors n=%d" n)
      (List.equal (List.equal Int.equal)
         (Sequence.to_list (F.coefficient_vectors n))
         (F.coefficient_vectors_def n))
  done;
  let big = List.init 16 ~f:(fun i -> unknown (sprintf "g%02d" i) 16) in
  let t0 = Core_unix.gettimeofday () in
  let first = F.candidate_tuples ~max:200 big in
  let dt = Core_unix.gettimeofday () -. t0 in
  check "16 unknowns: 200 tuples" (List.length first = 200);
  check
    "16 unknowns: the first tuple is all zero"
    (List.for_all (List.hd_exn first) ~f:(fun (_, (_, phi)) ->
         String.is_suffix (Formula.str_of phi) ~suffix:"0"));
  check (sprintf "16 unknowns: %.3f s under 1 s" dt) Float.(dt < 1.0);
  printf "fn_assume_lazy: %d checks, %d failures (16 unknowns: %.3f s)\n" !checks
    !failures dt;
  if !failures > 0 then exit 1
