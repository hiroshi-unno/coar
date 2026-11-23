(* Does [BoolCanon.canonical_formula] return a formula of the same boolean
 * function, the same formula for any two formulas of one function, and a
 * disjunctive form no larger than its truth table allows?
 *
 * Checked on random quantifier-free formulas over 1 to 6 boolean variables
 * (and, or, not, implication, constants, literals of both polarities):
 *   - equivalence: on every row of the truth table the result and the input
 *     evaluate alike (each row substituted and simplified);
 *   - canonicity: the input rewritten into an equivalent formula of another
 *     shape (double negation, De Morgan, operands swapped, implication
 *     unfolded) gives the identical result (printed forms compared);
 *   - size: no more cubes than true rows;
 *   - refusals: an integer variable gives [Error "sorts"], nine variables
 *     [Error "vars"], a closed formula [Error "vars"].
 * A built-in mutant drops one cube from each result of two or more cubes and
 * must be caught by the equivalence check (its count is printed).
 * No solver runs.
 *
 * Build and run with
 *   dune build test/bool_canon.exe && ./_build/default/test/bool_canon.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION %s\n%!" name)

let var i = Ident.Tvar (sprintf "b%d" i)

let rec random_formula n depth =
  let leaf () =
    match Random.int 10 with
    | 0 -> Formula.mk_true ()
    | 1 -> Formula.mk_false ()
    | k when k < 6 -> Formula.of_bool_var (var (Random.int n))
    | _ -> Formula.of_neg_bool_var (var (Random.int n))
  in
  if depth = 0 then leaf ()
  else
    let a () = random_formula n (depth - 1) in
    match Random.int 6 with
    | 0 -> leaf ()
    | 1 -> Formula.mk_neg (a ())
    | 2 | 3 -> Formula.mk_and (a ()) (a ())
    | 4 -> Formula.mk_or (a ()) (a ())
    | _ -> Formula.mk_imply (a ()) (a ())

(* an equivalent formula of another shape *)
let rec reshape phi =
  match phi with
  | Formula.BinaryOp (Formula.And, a, b, _) ->
      if Random.bool () then Formula.mk_and (reshape b) (reshape a)
      else
        Formula.mk_neg
          (Formula.mk_or
             (Formula.mk_neg (reshape a))
             (Formula.mk_neg (reshape b)))
  | Formula.BinaryOp (Formula.Or, a, b, _) ->
      if Random.bool () then Formula.mk_or (reshape b) (reshape a)
      else
        Formula.mk_neg
          (Formula.mk_and
             (Formula.mk_neg (reshape a))
             (Formula.mk_neg (reshape b)))
  | Formula.BinaryOp (Formula.Imply, a, b, _) ->
      Formula.mk_or (Formula.mk_neg (reshape a)) (reshape b)
  | Formula.UnaryOp (Formula.Not, a, _) ->
      Formula.mk_neg (Formula.mk_neg (Formula.mk_neg (reshape a)))
  | _ -> if Random.bool () then Formula.mk_neg (Formula.mk_neg phi) else phi

let eval_row vars r phi =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.mapi vars ~f:(fun i x ->
        ( x,
          if (r lsr i) land 1 = 1 then T_bool.mk_true ()
          else T_bool.mk_false () ))
  in
  let v = Evaluator.simplify @@ Formula.subst sub phi in
  if Formula.is_true v then Some true
  else if Formula.is_false v then Some false
  else None

let same_function n phi psi =
  let vars = List.init n ~f:var in
  List.for_all (List.init (1 lsl n) ~f:Fn.id) ~f:(fun r ->
      match (eval_row vars r phi, eval_row vars r psi) with
      | Some a, Some b -> Bool.equal a b
      | _ -> false)

let disjuncts phi =
  let rec go acc = function
    | Formula.BinaryOp (Formula.Or, a, b, _) -> go (go acc b) a
    | phi -> phi :: acc
  in
  go [] phi

let () =
  Random.init 20261115;
  let mutant_caught = ref 0 and mutant_tried = ref 0 in
  for _ = 1 to 3000 do
    let n = 1 + Random.int 6 in
    let phi = random_formula n (1 + Random.int 5) in
    match BoolCanon.canonical_formula phi with
    | Error "vars" ->
        (* a formula whose variables all simplified away is still read by
           its syntax; only a closed one is refused for its variables *)
        check "closed only"
          (Set.is_empty (Formula.term_sort_env_of phi))
    | Error r -> check ("unexpected refusal " ^ r) false
    | Ok psi ->
        let vars = List.init n ~f:var in
        let true_rows =
          List.count (List.init (1 lsl n) ~f:Fn.id) ~f:(fun r ->
              Option.equal Bool.equal (eval_row vars r phi) (Some true))
        in
        check "equivalent" (same_function n phi psi);
        check "no more cubes than true rows"
          (Formula.is_true psi || Formula.is_false psi
          || List.length (disjuncts psi) <= true_rows);
        (match BoolCanon.canonical_formula (reshape phi) with
        | Ok psi' ->
            (* the reshaped input reads the same variables, so the same
               function must give the same printed form *)
            if
              Set.equal
                (Formula.term_sort_env_of (reshape phi))
                (Formula.term_sort_env_of phi)
            then
              check "canonical"
                (String.equal (Formula.str_of psi) (Formula.str_of psi'))
        | Error _ -> check "reshaped refused" false);
        let ds = disjuncts psi in
        if List.length ds >= 2 then (
          incr mutant_tried;
          let mutant = Formula.or_of (List.tl_exn ds) in
          if not (same_function n phi mutant) then incr mutant_caught)
  done;
  let int_var =
    Formula.mk_and
      (Formula.of_bool_var (var 0))
      (Formula.eq (Term.mk_var (Ident.Tvar "i") T_int.SInt) (T_int.zero ()))
  in
  check "integer variable refused"
    (match BoolCanon.canonical_formula int_var with
    | Error "sorts" -> true
    | _ -> false);
  let nine =
    Formula.and_of (List.init 9 ~f:(fun i -> Formula.of_bool_var (var i)))
  in
  check "nine variables refused"
    (match BoolCanon.canonical_formula nine with
    | Error "vars" -> true
    | _ -> false);
  check "closed refused"
    (match BoolCanon.canonical_formula (Formula.mk_true ()) with
    | Error "vars" -> true
    | _ -> false);
  printf "mutant (one cube dropped): caught %d of %d\n" !mutant_caught
    !mutant_tried;
  check "mutant always caught" (!mutant_caught = !mutant_tried);
  printf "bool_canon: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
