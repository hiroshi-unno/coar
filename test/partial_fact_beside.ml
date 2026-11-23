(* Does the maximally partial form of a fact counterexample drop exactly the assignments the fact's
 * premise does not need, and nothing else?
 *
 * `ExClauseSet.partial_model_beside` is what the validator's `partial_model_fact_examples` keeps
 * beside a fact clause's counterexample point.  The point is the clause instantiated at the model;
 * the partial form is the same instance with every assignment dropped that the premise does not
 * use, one at a time, each kept dropped only while the example stays unguarded.  What it must
 * guarantee:
 *   - a position the premise constrains keeps its value (it would otherwise become a guard);
 *   - a position only the head mentions becomes a parameter, and one variable occurring at two head
 *     positions stays ONE parameter at both (the shape of a borrow whose final value is the next
 *     borrow's current value, where the forward step needs the two to agree);
 *   - the result is unguarded, a unit positive, and has the model's point as an instance;
 *   - nothing droppable means `None`, so the caller adds nothing.
 * No benchmark can state this: it is a property of the value one counterexample becomes.
 *
 * Build and run with
 *   dune build test/partial_fact_beside.exe && ./_build/default/test/partial_fact_beside.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let lsort s = Logic.ExtTerm.of_old_sort s
let pv = Ident.Pvar "P"

let exi_senv arity =
  Map.Poly.singleton (Ident.Tvar "P")
    (Logic.Sort.mk_fun (List.init arity ~f:(fun _ -> lsort isrt) @ [ Logic.BoolTerm.SBool ]))

let int n = T_int.mk_int (Z.of_int n)
let var n = Term.mk_var (Ident.Tvar n) isrt
let papp ts = Formula.mk_atom (Atom.mk_pvar_app pv (List.map ts ~f:(fun _ -> isrt)) ts)
let sub l = Map.Poly.of_alist_exn (List.map l ~f:(fun (n, v) -> (Ident.Tvar n, int v)))

(* a fact clause [not premise \/ P(args)], as the validator meets it *)
let fact premise args = Formula.or_of [ Formula.mk_neg premise; papp args ]

let unguarded_unit_positive ex =
  ExClause.is_unit_positive ex
  && Set.for_all (ExClause.exatoms_of ex) ~f:(fun a ->
         let _, cond, _ = ExAtom.to_old_formula_and_cond a in
         Formula.is_true cond)

let nparams ex = Map.Poly.length (ExClause.params_of ex)
let mem_dom m n = Map.Poly.mem m (Ident.Tvar n)

let show = function
  | None -> "None"
  | Some (_, exs) -> String.concat ~sep:"; " (List.map (Set.to_list exs) ~f:ExClause.str_of)

let () =
  print_endline "=== P(x, y) under x = 10; model x = 10, y = 7";
  let senv = exi_senv 2 in
  let phi = fact (Formula.eq (var "x") (int 10)) [ var "x"; var "y" ] in
  let map = sub [ ("x", 10); ("y", 7) ] in
  let point = ExClauseSet.of_subst senv phi map in
  let r = ExClauseSet.partial_model_beside senv phi map in
  printf "     point: %s\n     partial: %s\n"
    (String.concat ~sep:"; " (List.map (Set.to_list point) ~f:ExClause.str_of))
    (show r);
  (match r with
  | None -> check "y, which only the head mentions, is dropped" false
  | Some (smaller, exs) ->
      check "the premise's variable x keeps its value" (mem_dom smaller "x");
      check "the head-only variable y is dropped" (not (mem_dom smaller "y"));
      check "one example" (Set.length exs = 1);
      check "it is an unguarded unit positive" (Set.for_all exs ~f:unguarded_unit_positive);
      check "it has exactly one parameter" (Set.for_all exs ~f:(fun ex -> nparams ex = 1));
      (* the model's point is an instance: put y back and the point comes out *)
      let back = ExClauseSet.of_subst senv phi (Map.Poly.set smaller ~key:(Ident.Tvar "y") ~data:(int 7)) in
      check "the model's point is an instance of it" (Set.equal back point);
      check "it differs from the point" (not (Set.equal exs point)));

  print_endline "\n=== P(x, u, u) under x = 10: a shared head variable stays one parameter";
  let senv3 = exi_senv 3 in
  let phi3 = fact (Formula.eq (var "x") (int 10)) [ var "x"; var "u"; var "u" ] in
  let r3 = ExClauseSet.partial_model_beside senv3 phi3 (sub [ ("x", 10); ("u", 7) ]) in
  printf "     partial: %s\n" (show r3);
  (match r3 with
  | None -> check "u is dropped" false
  | Some (_, exs) ->
      check "one parameter at both positions" (Set.for_all exs ~f:(fun ex -> nparams ex = 1));
      check "unguarded unit positive" (Set.for_all exs ~f:unguarded_unit_positive));

  print_endline "\n=== P(x, y) under x = 10 /\\ y = 7: the premise needs both, nothing is dropped";
  let phi2 =
    fact (Formula.and_of [ Formula.eq (var "x") (int 10); Formula.eq (var "y") (int 7) ]) [ var "x"; var "y" ]
  in
  let r2 = ExClauseSet.partial_model_beside senv phi2 (sub [ ("x", 10); ("y", 7) ]) in
  printf "     partial: %s\n" (show r2);
  check "None" (Option.is_none r2);

  print_endline "\n=== P(x) under x = 10 /\\ z >= 0, z only in the premise: dropping z would leave a guard";
  let senv1 = exi_senv 1 in
  let phi1 =
    fact (Formula.and_of [ Formula.eq (var "x") (int 10); Formula.geq (var "z") (int 0) ]) [ var "x" ]
  in
  let r1 = ExClauseSet.partial_model_beside senv1 phi1 (sub [ ("x", 10); ("z", 5) ]) in
  printf "     partial: %s\n" (show r1);
  check "None" (Option.is_none r1);

  print_endline "\n=== P(x) under x = 10: every variable needed";
  let phi0 = fact (Formula.eq (var "x") (int 10)) [ var "x" ] in
  check "None" (Option.is_none (ExClauseSet.partial_model_beside senv1 phi0 (sub [ ("x", 10) ])));

  printf "\n%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
