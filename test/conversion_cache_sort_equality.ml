(* A conversion-cache hit needs complete sort agreement. Unsupported sort
   extensions must cause a miss rather than escape as comparison exceptions. *)
open Core
open Ast
open Ast.Logic

type Sort.t += CacheClosure of (int -> int) | CacheSet of int Set.Poly.t

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    printf "FAILED: %s\n%!" name)

let same a b = ExtTerm.sort_opt_equal (Some a) (Some b)

let () =
  check "absent sorts agree" (ExtTerm.sort_opt_equal None None);
  check "missing sort differs"
    (not (ExtTerm.sort_opt_equal None (Some IntTerm.SInt)));
  check "present sort differs from missing"
    (not (ExtTerm.sort_opt_equal (Some IntTerm.SInt) None));
  for i = 0 to 100 do
    let a = Sort.SVar (Ident.Svar (Int.to_string i)) in
    let b = Sort.SVar (Ident.Svar (Int.to_string i)) in
    let c = Sort.SVar (Ident.Svar (Int.to_string (i + 1))) in
    check "separately allocated ordinary sorts agree" (same a b && same b a);
    check "different ordinary sorts differ" (not (same a c));
    let left = CacheClosure (fun x -> x + i) in
    let right = CacheClosure (fun x -> x + i + 1) in
    check "shared closure sort agrees" (same left left);
    check "separate closures decline reuse" (not (same left right));
    check "closure refusal is symmetric" (not (same right left));
    let nested_left = Sort.mk_arrow left IntTerm.SInt in
    let nested_right = Sort.mk_arrow right IntTerm.SInt in
    check "nested closures decline reuse" (not (same nested_left nested_right));
    let set_sort = CacheSet (Set.Poly.singleton i) in
    check "shared collection sort agrees" (same set_sort set_sort)
  done;
  printf "conversion_cache_sort_equality: %d passed, %d failed\n%!" !passed
    !failed;
  if !failed <> 0 then exit 1
