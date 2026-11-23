(* Is [Evaluator.simplify_in_memo], with one memo kept across a sequence of
   formulas that share subformulas physically, [Evaluator.simplify] of each --
   the same formula, with the same fresh names drawn in the same order?

   The shape is the Houdini pre-pass's: a (clause, head atom) pair's questions
   are disjunctions of the same physically shared parts and one head of their
   own.  Both runs are made inside [Ident.with_replayed_fresh_names] with one
   scope, so equal draw sequences give equal names; the results are compared
   structurally, the number of names drawn is compared, and the memo is
   checked to have remembered something (else the check is vacuous). *)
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

let x name = Term.mk_var (Ident.Tvar name) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let leq a b = Formula.mk_atom (T_int.mk_leq a b)
let scope = Ident.fresh_replay_scope ()

let run f =
  Ident.with_replayed_fresh_names ~scope (fun () ->
      let r = f () in
      (r, Option.value_map (Ident.replay_position ()) ~default:(-1) ~f:snd))

let names = [| "a"; "b"; "c"; "d" |]

let rec gen rnd depth =
  let pick () = x names.(Random.State.int rnd (Array.length names)) in
  if depth = 0 then
    match Random.State.int rnd 4 with
    | 0 -> geq (pick ()) (int (Random.State.int rnd 3))
    | 1 -> leq (pick ()) (pick ())
    | 2 -> geq (T_int.mk_add (pick ()) (int 1)) (pick ())
    | _ -> Formula.mk_atom (T_bool.mk_eq (pick ()) (pick ()))
  else
    match Random.State.int rnd 6 with
    | 0 -> Formula.mk_and (gen rnd (depth - 1)) (gen rnd (depth - 1))
    | 1 -> Formula.mk_or (gen rnd (depth - 1)) (gen rnd (depth - 1))
    | 2 -> Formula.mk_neg (gen rnd (depth - 1))
    | 3 ->
        Formula.mk_forall
          [ (Ident.Tvar names.(Random.State.int rnd 4), T_int.SInt) ]
          (gen rnd (depth - 1))
    | 4 ->
        Formula.mk_let_formula
          (Ident.Tvar names.(Random.State.int rnd 4))
          T_int.SInt
          (T_int.mk_add (pick ()) (int 2))
          (gen rnd (depth - 1))
    | _ -> Formula.mk_imply (gen rnd (depth - 1)) (gen rnd (depth - 1))

let () =
  let rnd = Random.State.make [| 20261028 |] in
  let remembered = ref 0 in
  for pair = 1 to 300 do
    (* one pair: shared parts, then one question per head *)
    let shared = List.init (1 + Random.State.int rnd 4) ~f:(fun _ -> gen rnd 3) in
    let questions =
      List.init (1 + Random.State.int rnd 6) ~f:(fun _ ->
          let head = gen rnd 2 in
          let parts =
            match shared with s :: rest -> s :: head :: rest | [] -> [ head ]
          in
          List.reduce_exn parts ~f:Formula.mk_or)
    in
    let plain, n1 = run (fun () -> List.map questions ~f:Evaluator.simplify) in
    let memo = Evaluator.simplify_memo_create () in
    let memoised, n2 =
      run (fun () -> List.map questions ~f:(Evaluator.simplify_in_memo memo))
    in
    remembered := !remembered + Evaluator.PhysFml.length memo.pos;
    List.iteri (List.zip_exn plain memoised) ~f:(fun i (p, m) ->
        check
          (sprintf "pair %d, question %d: same formula" pair i)
          (Stdlib.( = ) p m));
    check (sprintf "pair %d: same draws" pair) (n1 = n2)
  done;
  check "the memo remembered some node" (!remembered > 0);
  printf "simplify_memo_exact: %d ok, %d violations (%d nodes remembered)\n"
    !ok !bad !remembered;
  if !bad > 0 then exit 1
