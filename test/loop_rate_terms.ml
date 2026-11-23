(* Does [loop_rate_terms] of the array template offer exactly the integer
   combinations a predicate's self-loop never decreases, with a coefficient of
   absolute value two or more, and nothing it has not proved?

   Held on a loop [P(v, i, x)] whose step makes [i' = i + 1] and puts [v'] in
   [v + 1, v + 3] (the shape of a loop calling a function whose contract is
   [x < result <= x + 3] once per iteration):
     (a) the one term is [3 * i - v] (as [-1 * v + 3 * i]): the combination
         the invariant [v <= x + 3 * i] needs, with [x] unchanged;
     (b) every term offered is non-decreasing along the clause, asked of Z3
         as the unsatisfiability of the condition with the term decreasing;
     (c) the mirrored loop ([i' = i - 1], [v'] in [v - 3, v - 1]) gives
         [v - 3 * i], also non-decreasing;
     (d) a loop with unit steps ([v' = v + 1], [i' = i + 1]) gives nothing,
         since every non-decreasing combination has coefficients in [-1, 1];
         a step with no upper bound on [v'] gives nothing; a cap of zero, a
         clause that is not a self-loop and a deadline in the past give
         nothing;
     (e) two self-loops join their intervals: [v'] in [v + 1, v + 3] in one
         and [v + 2, v + 5] in the other give [5 * i - v].
     dune build test/loop_rate_terms.exe && ./_build/default/test/loop_rate_terms.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let fenv = Map.Poly.empty
let int n = T_int.from_int n
let var x = Term.mk_var (Ident.Tvar x) T_int.SInt
let pvar = Ident.Pvar "P"
let sorts = [ T_int.SInt; T_int.SInt; T_int.SInt ]

let params =
  [
    (Ident.Tvar "v", T_int.SInt);
    (Ident.Tvar "i", T_int.SInt);
    (Ident.Tvar "x", T_int.SInt);
  ]

let app ts = Atom.mk_pvar_app pvar sorts ts

let sat phis =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv phis with
  | `Unsat -> false
  | _ -> true

(* the clause [P(v, i, x) /\ cond => P(v', i', x)], [cond] given as a
   conjunction; the pure part is its negation *)
let loop cond (v', i') =
  ( Map.Poly.empty,
    Set.Poly.singleton (app [ v'; i'; var "x" ]),
    Set.Poly.singleton (app [ var "v"; var "i"; var "x" ]),
    Formula.mk_neg (Formula.and_of cond) )

let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let leq a b = Formula.mk_atom (T_int.mk_leq a b)

let up lo hi =
  [
    geq (var "w") (T_int.mk_add (var "v") (int lo));
    leq (var "w") (T_int.mk_add (var "v") (int hi));
  ]

let terms ?(limit = 8) ?(deadline = Core_unix.gettimeofday () +. 30.) clauses =
  Template.PredicateArrays.loop_rate_terms ~limit ~bound:16 ~deadline ~check:sat
    ~pvar ~params clauses

let strs ts = List.map ts ~f:Term.str_of

(* [t] at the head's arguments is never below [t] at the body's *)
let non_decreasing (_, ps, ns, phi) t =
  let at atom =
    match atom with
    | Atom.App (_, ts, _) ->
        Term.subst
          (Map.Poly.of_alist_exn
             (List.map2_exn params ts ~f:(fun (x, _) t -> (x, t))))
          t
    | _ -> assert false
  in
  not
    (sat
       [
         Formula.mk_neg phi;
         Formula.mk_atom
           (T_int.mk_lt (at (Set.choose_exn ps)) (at (Set.choose_exn ns)));
       ])

let () =
  let step = loop (up 1 3) (var "w", T_int.mk_add (var "i") (int 1)) in
  let ts = terms [ step ] in
  check "(a) one term" (List.length ts = 1);
  check "(a) it is 3 * i - v"
    (List.equal String.equal (strs ts)
       (strs
          [
            T_int.mk_add
              (T_int.mk_mul (int (-1)) (var "v"))
              (T_int.mk_mul (int 3) (var "i"));
          ]));
  check "(b) non-decreasing" (List.for_all ts ~f:(non_decreasing step));
  let down =
    loop
      [
        geq (var "w") (T_int.mk_sub (var "v") (int 3));
        leq (var "w") (T_int.mk_sub (var "v") (int 1));
      ]
      (var "w", T_int.mk_sub (var "i") (int 1))
  in
  let td = terms [ down ] in
  check "(c) mirrored loop gives v - 3 * i"
    (List.equal String.equal (strs td)
       (strs
          [
            T_int.mk_add
              (T_int.mk_mul (int 1) (var "v"))
              (T_int.mk_mul (int (-3)) (var "i"));
          ]));
  check "(c) non-decreasing" (List.for_all td ~f:(non_decreasing down));
  let unit =
    loop [] (T_int.mk_add (var "v") (int 1), T_int.mk_add (var "i") (int 1))
  in
  check "(d) unit steps give nothing" (List.is_empty (terms [ unit ]));
  let unbounded =
    loop
      [ geq (var "w") (T_int.mk_add (var "v") (int 1)) ]
      (var "w", T_int.mk_add (var "i") (int 1))
  in
  check "(d) unbounded step gives nothing" (List.is_empty (terms [ unbounded ]));
  check "(d) cap zero gives nothing" (List.is_empty (terms ~limit:0 [ step ]));
  let senv, ps, _, phi = step in
  check "(d) a fact clause gives nothing"
    (List.is_empty (terms [ (senv, ps, Set.Poly.empty, phi) ]));
  check "(d) past deadline gives nothing"
    (List.is_empty (terms ~deadline:0. [ step ]));
  let step2 = loop (up 2 5) (var "w", T_int.mk_add (var "i") (int 1)) in
  let tj = terms [ step; step2 ] in
  check "(e) joined intervals give 5 * i - v"
    (List.equal String.equal (strs tj)
       (strs
          [
            T_int.mk_add
              (T_int.mk_mul (int (-1)) (var "v"))
              (T_int.mk_mul (int 5) (var "i"));
          ]));
  check "(e) non-decreasing on both"
    (List.for_all tj ~f:(fun t ->
         non_decreasing step t && non_decreasing step2 t));
  printf "loop_rate_terms: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
