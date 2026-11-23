(* Does the interned same-name subsumption ([Interned] of [elim_subsume])
 * keep and drop exactly the clauses the plain one does?
 *
 * [PvarEliminator.ClauseSubsume.reduce_interned] must return the set
 * [reduce_plain] returns, with the same elements (checked physically, element
 * by element in order), on every clause set.  Checked on 3000 random clause
 * sets of 5 to 40 clauses and 300 of 100 to 400, over two unknowns and a pool
 * of pure disjuncts, some large, where every pure disjunct is rebuilt afresh
 * at each use (structurally equal, physically distinct, so the interning's
 * equality is what merges them) and one disjunct is shared by most clauses
 * (the shape that made every pair of clauses meet in one index entry).
 * Subsumption must fire on most sets, so the agreement is not vacuous, and a
 * mutant that looks for subsumers only under a clause's first literal must be
 * told apart on some set.  No solver runs.
 *
 *   dune build test/subsume_interned.exe && ./_build/default/test/subsume_interned.exe *)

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

(* pure disjunct [i], built afresh at every call; every fourth is large *)
let disjunct i =
  let base = Formula.geq (v vars.(i mod 3)) (num i) in
  if i mod 4 = 0 then
    Formula.mk_neg
      (Formula.and_of
         (List.init 30 ~f:(fun j ->
              Formula.leq
                (T_int.mk_add (v vars.(j mod 3)) (num j))
                (num (i + j)))))
  else base

let senv =
  Map.Poly.of_alist_exn
    (List.map (Array.to_list vars) ~f:(fun n ->
         (Ident.Tvar n, Logic.ExtTerm.of_old_sort int_s)))

let clause ~npool ~shared () =
  let ps = Set.Poly.of_list (List.init (Random.int 2) ~f:(fun _ -> atom ())) in
  let ns = Set.Poly.of_list (List.init (Random.int 3) ~f:(fun _ -> atom ())) in
  let ds = List.init (Random.int 4) ~f:(fun _ -> disjunct (Random.int npool)) in
  let ds = if shared && Random.int 10 < 8 then disjunct 0 :: ds else ds in
  (senv, ps, ns, Formula.or_of ds)

(* the interned version looking only under a clause's first literal: misses a
   subsumer keyed by another of its literals *)
let mutant (cls : ClauseOld.t Set.Poly.t) =
  let tbl = Hashtbl.create (module CS.LitKey) in
  let intern l =
    match Hashtbl.find tbl l with
    | Some i -> i
    | None ->
        let i = Hashtbl.length tbl in
        Hashtbl.add_exn tbl ~key:l ~data:i;
        i
  in
  let sized =
    List.stable_sort ~compare:(fun (_, a) (_, b) ->
        Int.compare (Array.length a) (Array.length b))
    @@ List.map (Set.to_list cls) ~f:(fun cl -> (cl, CS.lit_ids intern cl))
  in
  let kept = ref [] in
  Set.Poly.of_list
  @@ List.filter_map sized ~f:(fun (cl, l) ->
      if
        List.exists !kept ~f:(fun a ->
            Array.length a > 0
            && Array.length l > 0
            && a.(0) = l.(0)
            && CS.sorted_subset a l)
      then None
      else (
        kept := l :: !kept;
        Some cl))

let same a b =
  Set.equal a b
  && List.for_all2_exn (Set.to_list a) (Set.to_list b) ~f:phys_equal

let () =
  Random.init 20261005;
  let agree = ref 0
  and fired = ref 0
  and mutant_caught = ref false
  and total = ref 0 in
  let run ~n ~lo ~span ~npool ~shared =
    for _ = 1 to n do
      incr total;
      let cls =
        Set.Poly.of_list
          (List.init
             (lo + Random.int span)
             ~f:(fun _ -> clause ~npool ~shared ()))
      in
      let a = CS.reduce_plain cls and b = CS.reduce_interned cls in
      if same a b then incr agree
      else
        printf "disagree on a set of %d clauses: plain %d, interned %d\n"
          (Set.length cls) (Set.length a) (Set.length b);
      if Set.length a < Set.length cls then incr fired;
      if not (Set.equal a (mutant cls)) then mutant_caught := true
    done
  in
  run ~n:1500 ~lo:5 ~span:36 ~npool:12 ~shared:false;
  run ~n:1500 ~lo:5 ~span:36 ~npool:12 ~shared:true;
  run ~n:300 ~lo:100 ~span:301 ~npool:40 ~shared:true;
  (* the empty clause subsumes everything after it *)
  let empty = (senv, Set.Poly.empty, Set.Poly.empty, Formula.mk_false ()) in
  let cls =
    Set.Poly.of_list
      (empty :: List.init 20 ~f:(fun _ -> clause ~npool:12 ~shared:true ()))
  in
  incr total;
  if same (CS.reduce_plain cls) (CS.reduce_interned cls) then incr agree;
  printf "agree: %d of %d\n" !agree !total;
  printf "subsumption fired: %d of %d\n" !fired (!total - 1);
  printf "first-literal mutant caught: %b\n" !mutant_caught;
  let ok = !agree = !total && !fired * 2 > !total && !mutant_caught in
  printf "subsume_interned: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
