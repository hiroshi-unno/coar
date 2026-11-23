(* Does the hashed same-name subsumption ([Hashed] of [elim_subsume])
 * keep and drop exactly the clauses the plain one does?
 *
 * [PvarEliminator.ClauseSubsume.reduce_hashed] must return a set equal to
 * [reduce_plain]'s on every clause set.  Checked on 3000 random clause sets
 * (5 to 40 clauses each) over two unknowns and a pool of pure disjuncts, some
 * of them large, drawn so that inclusions and equal literal sets are common;
 * and that subsumption does fire on them (some clause dropped in most sets),
 * so the agreement is not vacuous.  A mutant that drops the literal-set test
 * after the hash-set test must be told apart on some set.  No solver runs.
 *
 *   dune build test/subsume_hashed.exe && ./_build/default/test/subsume_hashed.exe *)

open Core
open Ast
open Ast.LogicOld
module CS = Preprocessing.PvarEliminator.ClauseSubsume

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

let atom () =
  let p = Ident.Pvar (if Random.bool () then "P" else "Q") in
  Atom.mk_pvar_app p [ int_s ] [ v (pick vars) ]

(* a pool of pure disjuncts; every fourth is a large formula, so the plain
   version compares big structures *)
let pool =
  Array.init 12 ~f:(fun i ->
      let base = Formula.geq (v vars.(i mod 3)) (num i) in
      if i mod 4 = 0 then
        Formula.mk_neg
          (Formula.and_of
             (List.init 30 ~f:(fun j ->
                  Formula.leq (T_int.mk_add (v vars.(j mod 3)) (num j)) (num (i + j)))))
      else base)

let clause () =
  let senv = Map.Poly.of_alist_exn (List.map (Array.to_list vars) ~f:(fun n -> (Ident.Tvar n, Logic.ExtTerm.of_old_sort int_s))) in
  let ps = Set.Poly.of_list (List.init (Random.int 2) ~f:(fun _ -> atom ())) in
  let ns = Set.Poly.of_list (List.init (Random.int 3) ~f:(fun _ -> atom ())) in
  let phi = Formula.or_of (List.init (Random.int 4) ~f:(fun _ -> pick pool)) in
  (senv, ps, ns, phi)

let mutant (cls : ClauseOld.t Set.Poly.t) =
  (* the hashed version without its literal-set test: wrong under a hash
     collision only, so it is caught by forcing collisions -- every literal
     hashed to its constructor *)
  let h (l : CS.lit) = match l with CS.Pos _ -> 0 | CS.Neg _ -> 1 | CS.Pure _ -> 2 in
  let sized =
    List.stable_sort ~compare:(fun (_, a, _) (_, b, _) -> Int.compare (Set.length a) (Set.length b))
    @@ List.map (Set.to_list cls) ~f:(fun cl ->
        let ls = CS.lits_of cl in
        (cl, ls, Set.fold ls ~init:Int.Set.empty ~f:(fun s l -> Set.add s (h l))))
  in
  let kept = ref [] in
  Set.Poly.of_list
  @@ List.filter_map sized ~f:(fun (cl, _ls, hs) ->
      if List.exists !kept ~f:(fun ha -> Set.is_subset ha ~of_:hs) then None
      else (
        kept := hs :: !kept;
        Some cl))

let () =
  Random.init 20261005;
  let agree = ref 0 and fired = ref 0 and mutant_caught = ref false in
  let total = 3000 in
  for _ = 1 to total do
    let cls = Set.Poly.of_list (List.init (5 + Random.int 36) ~f:(fun _ -> clause ())) in
    let a = CS.reduce_plain cls and b = CS.reduce_hashed cls in
    if Set.equal a b then incr agree;
    if Set.length a < Set.length cls then incr fired;
    if not (Set.equal a (mutant cls)) then mutant_caught := true
  done;
  printf "agree: %d of %d\n" !agree total;
  printf "subsumption fired: %d of %d\n" !fired total;
  printf "collision mutant caught: %b\n" !mutant_caught;
  let ok = !agree = total && !fired * 2 > total && !mutant_caught in
  printf "subsume_hashed: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
