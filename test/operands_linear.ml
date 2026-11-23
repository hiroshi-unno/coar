(* Do [BoolTerm.conjuncts_of] and [BoolTerm.disjuncts_of] return what the
   earlier definition returned, and in linear time?

   Both used to be [List.concat_map args ~f:disjuncts_of] at every [or] (and
   [and]) node.  [and_of] and [or_of] nest to the left, so that appended the
   left operand's whole list at every level: quadratic in the number of
   operands, which on a resolvent of tens of thousands of disjuncts was most
   of the time of the quantifier-elimination passes that start by listing
   them.  They now build the list onto an accumulator.  The reference here is
   the earlier definition, kept in this file, compared on:
   (a) random formulas over and, or, not, implication, both quantifiers, let
       and (dis)equalities, at both symbols, physically equal results being
       required element by element and the lists of the same length;
   (b) left-nested chains (what [or_of] and [and_of] build), right-nested
       chains and balanced trees of up to 3,000 operands, with nested
       operands of the other symbol;
   (c) a left-nested chain of 200,000 disjuncts, listed in under a second
       (the reference would take minutes);
   (d) the same for [LogicOld.Formula.conjuncts_list_of] and
       [disjuncts_list_of], which appended the left operand's list the same
       way, on left- and right-nested chains of up to 3,000 operands.

   Build and run with
     dune build test/operands_linear.exe && ./_build/default/test/operands_linear.exe *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let rec conjuncts_ref = function
  | App (_, _, _) as t -> (
      match Term.let_apps t with
      | Con (BoolTerm.And, _), args -> List.concat_map args ~f:conjuncts_ref
      | _, _ -> [ t ])
  | t -> [ t ]

let rec disjuncts_ref = function
  | App (_, _, _) as t -> (
      match Term.let_apps t with
      | Con (BoolTerm.Or, _), args -> List.concat_map args ~f:disjuncts_ref
      | _, _ -> [ t ])
  | t -> [ t ]

let same_list l1 l2 =
  List.length l1 = List.length l2 && List.for_all2_exn l1 l2 ~f:phys_equal

let compare_both name t =
  check (name ^ " disjuncts")
    (same_list (disjuncts_ref t) (BoolTerm.disjuncts_of t));
  check (name ^ " conjuncts")
    (same_list (conjuncts_ref t) (BoolTerm.conjuncts_of t))

let bvars = Array.init 4 ~f:(fun i -> Ident.Tvar (sprintf "b%d" i))
let ivars = Array.init 3 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let bin c a b = Term.mk_apps c [ a; b ]
let rnd = Random.State.make [| 20261003 |]
let pick a = a.(Random.State.int rnd (Array.length a))

let atom () =
  match Random.State.int rnd 4 with
  | 0 -> Term.mk_var (pick bvars)
  | 1 -> BoolTerm.mk_bool (Random.State.bool rnd)
  | 2 ->
      bin
        (BoolTerm.mk_eq IntTerm.SInt)
        (Term.mk_var (pick ivars))
        (IntTerm.mk_int (Z.of_int (Random.State.int rnd 3)))
  | _ ->
      bin
        (BoolTerm.mk_neq IntTerm.SInt)
        (Term.mk_var (pick ivars))
        (Term.mk_var (pick ivars))

let rec gen depth =
  if depth <= 0 then atom ()
  else
    let sub () = gen (depth - 1) in
    match Random.State.int rnd 9 with
    | 0 | 1 -> bin (BoolTerm.mk_and ()) (sub ()) (sub ())
    | 2 | 3 -> bin (BoolTerm.mk_or ()) (sub ()) (sub ())
    | 4 -> Term.mk_app (BoolTerm.mk_not ()) (sub ())
    | 5 -> bin (BoolTerm.mk_imply ()) (sub ()) (sub ())
    | 6 -> Term.mk_bind Forall (pick bvars) BoolTerm.SBool (sub ())
    | 7 -> Term.mk_let (pick bvars) BoolTerm.SBool (sub ()) (sub ())
    | _ -> atom ()

(* [n] operands of [c], each an atom or a small formula of the other symbol *)
let operands n =
  List.init n ~f:(fun i ->
      if i % 7 = 3 then
        bin
          (if Random.State.bool rnd then BoolTerm.mk_and ()
           else BoolTerm.mk_or ())
          (atom ()) (atom ())
      else atom ())

let rec balanced c = function
  | [] -> BoolTerm.mk_bool true
  | [ t ] -> t
  | ts ->
      let l, r = List.split_n ts (List.length ts / 2) in
      bin c (balanced c l) (balanced c r)

let () =
  (* (a) *)
  for i = 0 to 4999 do
    compare_both (sprintf "random %d" i) (gen (1 + (i % 7)))
  done;
  (* (b) *)
  List.iter [ 1; 2; 3; 10; 100; 3000 ] ~f:(fun n ->
      let ts = operands n in
      List.iter
        [ ("or", BoolTerm.mk_or); ("and", BoolTerm.mk_and) ]
        ~f:(fun (name, c) ->
          let left = List.reduce_exn ts ~f:(fun a b -> bin (c ()) a b) in
          let right =
            List.reduce_exn (List.rev ts) ~f:(fun a b -> bin (c ()) b a)
          in
          compare_both (sprintf "%s left %d" name n) left;
          compare_both (sprintf "%s right %d" name n) right;
          compare_both (sprintf "%s balanced %d" name n) (balanced (c ()) ts));
      compare_both (sprintf "or_of %d" n) (BoolTerm.or_of ts);
      compare_both (sprintf "and_of %d" n) (BoolTerm.and_of ts));
  (* (d) the first-order representation's list forms, the same change *)
  let rec conj_old_ref = function
    | LogicOld.Formula.BinaryOp (And, p1, p2, _) ->
        conj_old_ref p1 @ conj_old_ref p2
    | p -> [ p ]
  in
  let rec disj_old_ref = function
    | LogicOld.Formula.BinaryOp (Or, p1, p2, _) ->
        disj_old_ref p1 @ disj_old_ref p2
    | p -> [ p ]
  in
  List.iter [ 1; 2; 5; 100; 3000 ] ~f:(fun n ->
      let ps =
        List.init n ~f:(fun i ->
            if i % 5 = 2 then
              LogicOld.Formula.mk_and
                (LogicOld.Formula.mk_true ())
                (LogicOld.Formula.mk_or
                   (LogicOld.Formula.mk_true ())
                   (LogicOld.Formula.mk_true ()))
            else LogicOld.Formula.mk_true ())
      in
      let left_or = List.reduce_exn ps ~f:LogicOld.Formula.mk_or in
      let right_or =
        List.reduce_exn (List.rev ps) ~f:(fun a b -> LogicOld.Formula.mk_or b a)
      in
      let left_and = List.reduce_exn ps ~f:LogicOld.Formula.mk_and in
      let right_and =
        List.reduce_exn (List.rev ps) ~f:(fun a b ->
            LogicOld.Formula.mk_and b a)
      in
      List.iter
        [
          ("left or", left_or);
          ("right or", right_or);
          ("left and", left_and);
          ("right and", right_and);
        ]
        ~f:(fun (name, p) ->
          check
            (sprintf "old %s %d disjuncts" name n)
            (same_list (disj_old_ref p) (LogicOld.Formula.disjuncts_list_of p));
          check
            (sprintf "old %s %d conjuncts" name n)
            (same_list (conj_old_ref p) (LogicOld.Formula.conjuncts_list_of p))));
  (* (c) *)
  let ts =
    List.init 200_000 ~f:(fun i -> Term.mk_var (Ident.Tvar (sprintf "v%d" i)))
  in
  let t = BoolTerm.or_of ts in
  let start = Time_float.now () in
  let ds = BoolTerm.disjuncts_of t in
  let secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) start)
  in
  check "chain of 200,000 in order" (same_list ds ts);
  check
    (sprintf "chain of 200,000 within a second (%.3f s)" secs)
    Float.(secs < 1.0);
  printf "operands_linear: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
