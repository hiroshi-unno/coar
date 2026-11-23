(* The bound on a MuStrat side's initial Skolem strategy
 * (init_fn_terms_product_bound, MuStrat.InitStrategy.bound_candidate_sets).
 * No solver is asked: a side is a map from key names to (params, candidate
 * set), with integers standing for terms.  Checked:
 *   - None: the full sets are kept, whatever their product;
 *   - Some n with the product at most n (equal to n included): the full sets
 *     are kept;
 *   - Some n with the product above n: every key starts from its default term
 *     alone, computed from its own params, and the keys and params are kept;
 *   - an empty side (product 1) and a huge product (no overflow) behave. *)
open Core

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n" name)

(* key i has params [i] and candidates {0, ..., size - 1}; its default term is
   [-param] so that a default is told apart from every candidate *)
let side sizes =
  Map.Poly.of_alist_exn
  @@ List.mapi sizes ~f:(fun i size ->
         (sprintf "k%d" i, (i, Set.Poly.of_list (List.init size ~f:Fn.id))))

let default p = -p - 1

let same a b =
  Map.Poly.equal (fun (p, s) (q, t) -> p = q && Set.equal s t) a b

let is_defaulted orig got =
  List.equal String.equal (Map.Poly.keys orig) (Map.Poly.keys got)
  && Map.Poly.for_alli got ~f:(fun ~key ~data:(p, s) ->
         let p0, _ = Map.Poly.find_exn orig key in
         p = p0 && Set.equal s (Set.Poly.singleton (default p)))

let run bound sizes =
  let orig = side sizes in
  let got, fired =
    MuStrat.InitStrategy.bound_candidate_sets ~bound ~default orig
  in
  (orig, got, fired)

let () =
  (* five keys of seven candidates: 7^5 = 16807 *)
  let five = [ 7; 7; 7; 7; 7 ] in
  let orig, got, fired = run None five in
  check "None keeps the full sets" (same orig got && not fired);
  let orig, got, fired = run (Some 16807) five in
  check "product equal to the bound is kept" (same orig got && not fired);
  let orig, got, fired = run (Some 10000) [ 6; 6; 6; 6; 6 ] in
  check "7776 under 10000 is kept" (same orig got && not fired);
  let orig, got, fired = run (Some 10000) five in
  check "16807 over 10000 starts every key from its default"
    (fired && is_defaulted orig got);
  let orig, got, fired = run (Some 16806) five in
  check "one over the bound fires" (fired && is_defaulted orig got);
  let orig, got, fired = run (Some 0) [] in
  check "empty side, product 1 over 0: nothing to change"
    (fired && Map.Poly.is_empty got && is_defaulted orig got);
  let orig, got, fired = run (Some 1) [] in
  check "empty side under 1 is kept" (same orig got && not fired);
  let many = List.init 200 ~f:(fun _ -> 1000) in
  let orig, got, fired = run (Some Int.max_value) many in
  check "a product past max_int fires rather than overflowing"
    (fired && is_defaulted orig got);
  let orig, got, fired = run None many in
  check "None keeps a huge side" (same orig got && not fired);
  printf "%d checks, %d failed\n" !checks !failures;
  if !failures > 0 then exit 1 else printf "ok\n"
