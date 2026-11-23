(* Does [SeqInstantiation.dedup_terms] keep exactly the first occurrence of each
   term, in order, as the [List.mem]-based fold it replaced did?

   The candidate lists of the zero-unknown verdict's sequence instantiation run to
   thousands of terms sharing long prefixes, and the fold compared each term with
   every earlier kept one; the current code asks a table hashed over the whole
   term.  The reference below is the earlier fold, copied.  Checked on 2000 random
   lists of integer, sequence and nested terms with many repetitions (including
   terms equal only below the tenth node, where the default hash would collide),
   structurally; then one list of 6000 terms is timed both ways (information).

   Build and run with
     dune build test/dedup_terms.exe && ./_build/default/test/dedup_terms.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let reference ts =
  List.rev
  @@ List.fold ts ~init:[] ~f:(fun acc t ->
      if List.mem acc t ~equal:Stdlib.( = ) then acc else t :: acc)

let se = T_int.SInt
let var i = Term.mk_var (Ident.Tvar (sprintf "s%d" i)) (T_seq.SSeq se)
let ivar i = Term.mk_var (Ident.Tvar (sprintf "i%d" i)) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

(* a concatenation chain of depth [d] ending in [last]: terms that agree on
   their first ten nodes and differ deeper *)
let rec chain d last =
  if d = 0 then last else T_seq.mk_concat se (var (d % 3)) (chain (d - 1) last)

let gen st =
  match Random.State.int st 5 with
  | 0 -> int (Random.State.int st 4)
  | 1 -> ivar (Random.State.int st 3)
  | 2 -> T_seq.mk_unit se (int (Random.State.int st 3))
  | 3 -> chain (8 + Random.State.int st 6) (var (Random.State.int st 3))
  | _ -> T_int.mk_add (ivar (Random.State.int st 3)) (int (Random.State.int st 3))

let () =
  let st = Random.State.make [| 11 |] in
  let differ = ref 0 and dropped = ref 0 in
  for _ = 1 to 2000 do
    let ts = List.init (Random.State.int st 40) ~f:(fun _ -> gen st) in
    let a = reference ts and b = PCSatCommon.SeqInstantiation.dedup_terms ts in
    dropped := !dropped + List.length ts - List.length a;
    if not (Stdlib.( = ) a b) then incr differ
  done;
  check (sprintf "random lists: %d of 2000 differ" !differ) (!differ = 0);
  check (sprintf "repetitions occur (%d dropped)" !dropped) (!dropped > 1000);
  let big = List.init 6000 ~f:(fun k -> chain (12 + (k % 7)) (int (k % 900))) in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let a, ta = time (fun () -> reference big) in
  let b, tb =
    time (fun () -> PCSatCommon.SeqInstantiation.dedup_terms big)
  in
  check "large list: same result" (Stdlib.( = ) a b);
  printf "large list (information): reference %.3f s, current %.3f s\n" ta tb;
  printf "dedup_terms: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
