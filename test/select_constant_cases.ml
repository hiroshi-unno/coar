(* Does [Logic.select_constant_cases] keep its contract?

   On random integer terms built from literals, two variables, additions,
   lets and [case] applications whose selector is an in-range literal, an
   out-of-range literal or a term, it checks that
   (a) the result evaluates to the same value as the input under random
       assignments of the variables (both raising where the input reads a
       case out of range), conversion and evaluation being those of the
       first-order term language;
   (b) no case with an in-range literal selector is left;
   (c) a term with no such case is returned physically, and a subterm of
       the input with none is shared by the result (checked on the let's
       definition);
   and that a mutant selecting the next branch instead is told apart on some
   term, so the comparison can fail. *)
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

let int = IntTerm.SInt
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let mk_case n sel branches = Term.mk_apps (IntTerm.mk_case n int) (sel :: branches)
let add a b = Term.mk_apps (IntTerm.mk_add ()) [ a; b ]
let lit k = IntTerm.mk_int (Z.of_int k)
let fresh = ref 0

let rec gen d =
  if d = 0 then
    match Random.int 3 with
    | 0 -> lit (Random.int 7 - 3)
    | 1 -> Term.mk_var x
    | _ -> Term.mk_var y
  else
    match Random.int 5 with
    | 0 -> add (gen (d - 1)) (gen (d - 1))
    | 1 ->
        incr fresh;
        let z = Ident.Tvar (sprintf "z%d" !fresh) in
        Term.mk_let z int (gen (d - 1)) (add (Term.mk_var z) (gen (d - 1)))
    | _ ->
        let n = 1 + Random.int 4 in
        let sel =
          match Random.int 4 with
          | 0 -> gen (d - 1)
          | 1 -> lit (if Random.bool () then -1 else n)
          | _ -> lit (Random.int n)
        in
        mk_case n sel (List.init n ~f:(fun _ -> gen (d - 1)))

let rec has_reducible t =
  match t with
  | Var _ | Con _ -> false
  | App _ -> (
      let h, args = Term.let_apps t in
      (match (h, args) with
      | TyApp (Con (IntTerm.Case n, _), _, _), Con (IntTerm.Int k, _) :: rest
        when List.length rest = n && Z.(leq zero k && lt k (of_int n)) ->
          true
      | _ -> false)
      || has_reducible h
      || List.exists args ~f:has_reducible)
  | Bin (_, _, _, b, _) | TyApp (b, _, _) | TyLam (_, b, _) -> has_reducible b
  | Let (_, _, a, b, _) -> has_reducible a || has_reducible b

(* the mutant: the next branch *)
let rec mutant t =
  match t with
  | App _ -> (
      let h, args = Term.let_apps t in
      match (h, args) with
      | TyApp (Con (IntTerm.Case n, _), _, _), Con (IntTerm.Int k, _) :: rest
        when List.length rest = n && Z.(leq zero k && lt k (of_int n)) ->
          mutant (List.nth_exn rest ((Z.to_int k + 1) mod n))
      | _ -> Term.mk_apps (mutant h) (List.map args ~f:mutant))
  | Let (v, s, a, b, i) -> Let (v, s, mutant a, mutant b, i)
  | t -> t

let senv = Map.Poly.of_alist_exn [ (x, int); (y, int) ]

let eval env t =
  match
    Evaluator.eval_term ~env (ExtTerm.to_old_trm Map.Poly.empty senv t)
  with
  | v -> Some v
  | exception _ -> None

let () =
  Random.init 20261012;
  let mutant_told = ref 0 and reduced = ref 0 in
  for i = 1 to 3000 do
    let t = gen (1 + (i mod 4)) in
    let r = select_constant_cases t in
    let m = mutant t in
    check (sprintf "no reducible case left %d" i) (not (has_reducible r));
    if not (has_reducible t) then
      check (sprintf "physical when nothing reduces %d" i) (phys_equal r t)
    else incr reduced;
    (match t with
    | Let (_, _, a, _, _) when not (has_reducible a) -> (
        match r with
        | Let (_, _, a', _, _) ->
            check (sprintf "let definition shared %d" i) (phys_equal a a')
        | _ -> check (sprintf "let kept %d" i) false)
    | _ -> ());
    let told = ref false in
    for _ = 1 to 5 do
      let env =
        Map.Poly.of_alist_exn
          [
            (x, Value.Int (Z.of_int (Random.int 9 - 4)));
            (y, Value.Int (Z.of_int (Random.int 9 - 4)));
          ]
      in
      let et = eval env t in
      check
        (sprintf "same value %d: %s" i (ExtTerm.str_of t))
        (Stdlib.( = ) et (eval env r));
      if Stdlib.( <> ) et (eval env m) then told := true
    done;
    if !told then incr mutant_told
  done;
  check "the mutant is told apart" (!mutant_told > 0);
  check "some terms reduce" (!reduced > 0);
  printf "reduced terms %d, mutant told apart on %d\n" !reduced !mutant_told;
  printf "select_constant_cases: %d checks, %d failures\n" (!ok + !bad) !bad;
  if !bad > 0 then exit 1
