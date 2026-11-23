(* Is [Logic.Term.fvs_within w t] the set [fvs_of t] cut down to the
   variables [w] holds of?  Random terms over eight variable names with
   applications, quantifiers, lambdas and lets whose binders reuse the names
   (so shadowing and a let's variable occurring in its own definition are
   met), and a random [w] per case.  A mutant that binds a let's variable in
   its definition too (a scoping [fvs_of] does not use: the definition is
   outside the name's scope) is told apart.

     dune build test/fvs_within.exe && ./_build/default/test/fvs_within.exe *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let int = IntTerm.SInt
let x i = Ident.Tvar (sprintf "x%d" i)

let gen rng =
  let r k = Random.State.int rng k in
  let rec t d =
    if d <= 0 then
      if r 3 = 0 then IntTerm.mk_int (Z.of_int (r 5)) else Term.mk_var (x (r 8))
    else
      match r 6 with
      | 0 | 1 -> Term.mk_apps (IntTerm.mk_add ()) [ t (d - 1); t (d - 1) ]
      | 2 -> Term.mk_bind Forall (x (r 8)) int (t (d - 1))
      | 3 -> Term.mk_bind Lambda (x (r 8)) int (t (d - 1))
      | 4 -> Term.mk_let (x (r 8)) int (t (d - 1)) (t (d - 1))
      | _ -> t 0
  in
  let w = Array.init 8 ~f:(fun _ -> r 2 = 0) in
  let within (Ident.Tvar n) =
    String.is_prefix n ~prefix:"x" && w.(Int.of_string (String.drop_prefix n 1))
  in
  (t (1 + r 6), within)

(* the mutant: a let's variable bound in its definition as well as its body *)
let mutant within t =
  let acc = ref Set.Poly.empty in
  let rec go bound = function
    | Var (v, _) ->
        if within v && not (List.mem bound v ~equal:Stdlib.( = )) then
          acc := Set.add !acc v
    | Con _ -> ()
    | App (a, b, _) ->
        go bound a;
        go bound b
    | Bin (_, v, _, a, _) -> go (v :: bound) a
    | Let (v, _, a, b, _) ->
        go (v :: bound) a;
        go (v :: bound) b
    | TyApp (a, _, _) | TyLam (_, a, _) -> go bound a
  in
  go [] t;
  !acc

let () =
  let rng = Random.State.make [| 41 |] in
  let caught = ref 0 in
  for i = 1 to 50000 do
    let t, within = gen rng in
    let expected = Set.filter (Term.fvs_of t) ~f:within in
    check (sprintf "case %d" i) (Set.equal (Term.fvs_within within t) expected);
    if not (Set.equal (mutant within t) expected) then incr caught
  done;
  check "the let-scoping mutant is told apart" (!caught > 0);
  printf "mutant told apart on %d cases\n" !caught;
  printf "fvs_within: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
