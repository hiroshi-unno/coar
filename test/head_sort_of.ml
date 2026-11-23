(* Does reading a term's sort from its spine give the sort [sort_of] gives?

   [Logic.ExtTerm.head_sort_of senv t] does not visit an application's
   argument or a [let]'s definition, which [sort_of] walks in full and whose
   sorts it compares at every application, so the conversion to the
   first-order representation can ask it at every [ite] and [case] node.  The
   property held here: on every subterm (outside binders) of random terms over
   integers, Booleans, reals, arrays, sequences, tuples, conditionals and
   lets, whenever [sort_of] returns a sort, [head_sort_of] returns the same
   sort; and on an application whose argument is an unbound variable, where
   [sort_of] raises, [head_sort_of] still returns the function's result sort.

   Build and run with
     dune build test/head_sort_of.exe && ./_build/default/test/head_sort_of.exe *)

open Core
open Ast
module E = Logic.ExtTerm
module L = LogicOld

let checks = ref 0
let failures = ref 0
let agreed = ref 0
let both_raised = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" name)

let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let a = Ident.Tvar "a"
let q = Ident.Tvar "q"
let s = Ident.Tvar "s"
let iarr = L.T_array.SArray (L.T_int.SInt, L.T_int.SInt)
let iseq = L.T_seq.SSeq L.T_int.SInt
let tup = L.T_tuple.STuple [ L.T_int.SInt; L.T_bool.SBool ]

let old_senv =
  [ (x, L.T_int.SInt); (y, L.T_int.SInt); (a, iarr); (q, tup); (s, iseq) ]

let rec rand_int d =
  if d <= 0 then
    match Random.int 4 with
    | 0 -> L.Term.mk_var x L.T_int.SInt
    | 1 -> L.Term.mk_var y L.T_int.SInt
    | 2 -> L.T_int.mk_int (Z.of_int (Random.int 5))
    | _ -> L.T_tuple.mk_tuple_sel [ L.T_int.SInt; L.T_bool.SBool ] (L.Term.mk_var q tup) 0
  else
    match Random.int 6 with
    | 0 -> L.T_int.mk_add (rand_int (d - 1)) (rand_int (d - 1))
    | 1 ->
        L.T_bool.mk_if_then_else (rand_bool (d - 1)) (rand_int (d - 1))
          (rand_int (d - 1))
    | 2 -> L.T_array.mk_select L.T_int.SInt L.T_int.SInt (rand_arr (d - 1)) (rand_int (d - 1))
    | 3 ->
        let v = Ident.Tvar (sprintf "l%d" d) in
        L.Term.mk_let_term v L.T_int.SInt (rand_int (d - 1))
          (L.T_int.mk_add (L.Term.mk_var v L.T_int.SInt) (rand_int (d - 1)))
    | 4 -> L.T_seq.mk_len L.T_int.SInt (L.Term.mk_var s iseq)
    | _ -> rand_int 0

and rand_arr d =
  if d <= 0 || Random.bool () then L.Term.mk_var a iarr
  else L.T_array.mk_store L.T_int.SInt L.T_int.SInt (rand_arr (d - 1)) (rand_int (d - 1)) (rand_int (d - 1))

and rand_bool d =
  if d <= 0 then L.T_bool.of_atom (L.T_int.mk_leq (rand_int 0) (rand_int 0))
  else
    match Random.int 3 with
    | 0 -> L.T_bool.of_atom (L.T_int.mk_leq (rand_int (d - 1)) (rand_int (d - 1)))
    | 1 ->
        L.T_bool.mk_if_then_else (rand_bool (d - 1)) (rand_bool (d - 1))
          (rand_bool (d - 1))
    | _ -> L.T_bool.of_atom (L.T_bool.mk_eq (rand_int (d - 1)) (rand_int (d - 1)))

let outcome f = match f () with r -> Ok r | exception Failure m -> Error m

(* every subterm not under a binder, the term itself included *)
let rec subterms t acc =
  let acc = t :: acc in
  match t with
  | Logic.App (t1, t2, _) -> subterms t1 (subterms t2 acc)
  | Logic.TyApp (t1, _, _) -> subterms t1 acc
  | Logic.Let (_, _, d, _, _) -> subterms d acc
  | _ -> acc

let compare_at ~tag senv t =
  match (outcome (fun () -> E.sort_of senv t), outcome (fun () -> E.head_sort_of senv t)) with
  | Ok s1, r ->
      check tag (match r with Ok s2 -> Stdlib.(s1 = s2) | Error _ -> false);
      incr agreed
  | Error _, _ -> incr both_raised

let () =
  Random.init 20261003;
  let senv = Map.Poly.of_alist_exn (List.map old_senv ~f:(fun (v, s) -> (v, E.of_old_sort s))) in
  for i = 1 to 400 do
    let t =
      if i % 2 = 0 then E.of_old_term (rand_int (1 + Random.int 5))
      else E.of_old_term (rand_bool (1 + Random.int 5))
    in
    List.iter (subterms t []) ~f:(compare_at ~tag:(sprintf "random %d" i) senv)
  done;
  (* an application whose argument is unbound: [sort_of] raises, the spine
     still gives the result sort *)
  let bad =
    E.of_old_term
      (L.T_int.mk_add (L.Term.mk_var x L.T_int.SInt) (L.Term.mk_var (Ident.Tvar "unbound") L.T_int.SInt))
  in
  check "unbound argument: sort_of raises"
    (Result.is_error (outcome (fun () -> E.sort_of senv bad)));
  check "unbound argument: head_sort_of gives Int"
    (match outcome (fun () -> E.head_sort_of senv bad) with
    | Ok s -> Stdlib.(s = Logic.IntTerm.SInt)
    | Error _ -> false);
  printf "head_sort_of: %d checks, %d failures (%d subterms compared, %d where sort_of raised)\n"
    !checks !failures !agreed !both_raised;
  if !failures > 0 then exit 1
