(* Are the names the Z3 encoding gives an uninterpreted sort ([z3_name_of_sus])
   and a sequence sort (the key of [seq_instances]), now remembered per domain
   rather than recomputed at every conversion, exactly the names the
   recomputation gives?  Checked:
   - [hex_of_string] against the per-character [sprintf "%02x"] it replaces, on
     every byte value and on random strings;
   - [z3_name_of_sus] against the original formula (the structural key printed
     and hex-encoded) on random uninterpreted sorts with nested parameters,
     asked twice each and in a second domain, and that distinct sorts keep
     distinct names;
   - that each call still registers its name for decoding, also after
     [clear_instance_pool] has emptied the table;
   - the sequence sort's name against [Z3.Sort.to_string] of the sort made in a
     fresh context, for random element sorts, in two contexts, and that it is
     registered for decoding.
   A memo keyed on the sort's head alone (ignoring its parameters) is the
   mutant the injectivity check catches. *)
open Core
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let failures = ref 0
let checks = ref 0

let check what b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" what)

let old_hex s =
  String.concat_map s ~f:(fun c -> sprintf "%02x" (Char.to_int c))

let old_sus_name name params =
  "#sus_" ^ old_hex (Sexp.to_string (Z3i.sus_sort_key (T_dt.SUS (name, params))))

let rand_name st =
  let pool = [| "a"; "seqax!int#0"; "T"; "x y"; "\xff\x00"; "|q|"; "int" |] in
  pool.(Random.State.int st (Array.length pool))
  ^ Int.to_string (Random.State.int st 3)

let rec rand_sort st depth =
  match Random.State.int st (if depth = 0 then 3 else 5) with
  | 0 -> T_int.SInt
  | 1 -> T_bool.SBool
  | 2 -> T_real.SReal
  | 3 -> T_dt.SUS (rand_name st, rand_params st (depth - 1))
  | _ -> T_seq.SSeq (rand_sort st (depth - 1))

and rand_params st depth =
  List.init (Random.State.int st 3) ~f:(fun _ -> rand_sort st depth)

let () =
  let st = Random.State.make [| 20261023 |] in
  (* the hex encoder *)
  let all = String.init 256 ~f:Char.of_int_exn in
  check "hex of all bytes" (String.equal (Z3i.hex_of_string all) (old_hex all));
  for _ = 1 to 2000 do
    let s =
      String.init (Random.State.int st 40) ~f:(fun _ ->
          Char.of_int_exn (Random.State.int st 256))
    in
    check "hex of a random string" (String.equal (Z3i.hex_of_string s) (old_hex s))
  done;
  (* uninterpreted sort names *)
  let seen = Hashtbl.Poly.create () in
  for _ = 1 to 1500 do
    let name = rand_name st and params = rand_params st 2 in
    let expected = old_sus_name name params in
    let a = Z3i.z3_name_of_sus name params in
    let b = Z3i.z3_name_of_sus name params in
    check "sus name, first call" (String.equal a expected);
    check "sus name, second call" (String.equal b expected);
    (match Hashtbl.Poly.find seen expected with
    | Some s' ->
        check "distinct sorts, distinct names"
          (Stdlib.( = ) s' (T_dt.SUS (name, params)))
    | None -> Hashtbl.Poly.set seen ~key:expected ~data:(T_dt.SUS (name, params)));
    check "sus name registered"
      (Z3i.with_pool_lock (fun () -> Hashtbl.Poly.mem Z3i.sus_instances a))
  done;
  Z3i.clear_instance_pool ();
  let name = "after-clear" and params = [ T_int.SInt ] in
  ignore (Z3i.z3_name_of_sus name params);
  Z3i.clear_instance_pool ();
  let n = Z3i.z3_name_of_sus name params in
  check "registered again after the table was emptied"
    (Z3i.with_pool_lock (fun () -> Hashtbl.Poly.mem Z3i.sus_instances n));
  (* the same names in another domain *)
  let pairs =
    List.init 200 ~f:(fun _ -> (rand_name st, rand_params st 2))
  in
  let there =
    Stdlib.Domain.join
      (Stdlib.Domain.spawn (fun () ->
           List.map pairs ~f:(fun (n, p) -> Z3i.z3_name_of_sus n p)))
  in
  List.iter2_exn pairs there ~f:(fun (n, p) got ->
      check "sus name in a second domain" (String.equal got (old_sus_name n p)));
  (* sequence sort names *)
  let ctx1 = Z3.mk_context [] and ctx2 = Z3.mk_context [] in
  for _ = 1 to 500 do
    let se = rand_sort st 2 in
    let sort = T_seq.SSeq se in
    let fresh = Z3.mk_context [] in
    let expected = Z3.Sort.to_string (Z3i.of_sort fresh Set.Poly.empty sort) in
    List.iter [ ctx1; ctx2 ] ~f:(fun ctx ->
        let z = Z3i.of_sort ctx Set.Poly.empty sort in
        check "sequence sort prints as in a fresh context"
          (String.equal (Z3.Sort.to_string z) expected);
        check "sequence sort registered for decoding"
          (Z3i.with_pool_lock (fun () ->
               match Hashtbl.Poly.find Z3i.seq_instances expected with
               | Some s -> Stdlib.( = ) s sort
               | None -> false)));
    (* A Z3 context is released only by its finaliser, at a major collection,
       and this loop allocates too little on the OCaml heap to start one, so
       without this every fresh context (about 16 MB of Z3's memory, none of
       it seen by the collector) stays until the process ends: 500 of them
       took the process past 6 GB.  [Z3interface]'s own context maker
       collects before each context for the same reason. *)
    Gc.full_major ()
  done;
  printf "%d checks, %d failed\n" !checks !failures;
  if !failures > 0 then exit 1
