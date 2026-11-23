(* Z3interface.simplify asks Z3, atom by atom, whether an atom is valid or
   unsatisfiable under its sibling conjuncts, and replaces it by true or false
   when one of the two is proved.  The simplification is optional work (its
   callers print a solution or tidy a formula), so a query Z3 does not decide
   -- an `unknown` or a timeout -- must leave the atom as it is.  It used to
   raise [Failure "inc_check_valid"] instead, which lost a found solution when
   the SyGuS solution printer simplified it.

   Two directions are pinned:
   - undecided: a cubic Fermat atom beside positivity facts, under a 1 ms
     timeout, whose queries Z3 cannot decide; simplify must return a formula
     that still contains the atom;
   - decided: [x > 0 /\ x >= 1] without a timeout, where [x >= 1] is valid
     under [x > 0] and must be dropped, so the undecided path did not turn
     every answer into "keep".

   A third check pins how many queries an atom costs.  The atom is decided
   from its negated query first and its plain query second; when the first
   is undecided the atom is kept without asking the second, so under a
   per-query timeout an atom costs at most one timeout.  The decision
   procedure is called with counting stubs for every combination of
   answers. *)
open Core
open Ast
open Ast.LogicOld

let var name = Term.mk_var (Ident.Tvar name) T_int.SInt
let zero = T_int.mk_int Z.zero
let one = T_int.mk_int Z.one
let cube x = T_int.mk_mul x (T_int.mk_mul x x)

let () =
  let x = var "x" and y = var "y" and z = var "z" in
  let fermat = Formula.eq (T_int.mk_add (cube x) (cube y)) (cube z) in
  let phi =
    Formula.and_of
      [ Formula.gt x zero; Formula.gt y zero; Formula.gt z zero; fermat ]
  in
  let result =
    match
      Z3Smt.Z3interface.simplify ~id:(Some 72001) ~timeout:(Some 1)
        Map.Poly.empty phi
    with
    | phi' -> Ok phi'
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        Error (Exn.to_string exn_)
  in
  match result with
  | Error msg ->
      printf "undecided: raised %s\n" msg;
      exit 1
  | Ok phi' ->
      let atoms = Formula.atoms_of phi' |> fst |> Set.length in
      let s = Formula.str_of phi' in
      printf "undecided: %s (%d atoms)\n" s atoms;
      (* the cubic atom (the only one with a product) is still there *)
      assert (String.is_substring s ~substring:"*");
      assert (not (Formula.is_true phi' || Formula.is_false phi'))

let show = function
  | Some true -> "valid"
  | Some false -> "invalid"
  | None -> "undecided"

let () =
  let module Z = Z3Smt.Z3interface in
  let answers = [ Some true; Some false; None ] in
  List.iter answers ~f:(fun neg ->
      List.iter answers ~f:(fun pos ->
          let asked = ref [] in
          let valid_neg () =
            asked := "neg" :: !asked;
            neg
          and valid_pos () =
            asked := "pos" :: !asked;
            pos
          in
          let res = Z.decide_atom_by_validity ~valid_neg ~valid_pos in
          let expected_res, expected_asked =
            match (neg, pos) with
            | Some true, _ -> (Some true, [ "neg" ])
            | None, _ -> (None, [ "neg" ])
            | Some false, Some true -> (Some false, [ "neg"; "pos" ])
            | Some false, (Some false | None) -> (None, [ "neg"; "pos" ])
          in
          let asked = List.rev !asked in
          if
            (not (Stdlib.( = ) res expected_res))
            || not (List.equal String.equal asked expected_asked)
          then (
            printf "queries: wrong for neg=%s pos=%s: asked [%s]\n" (show neg)
              (show pos)
              (String.concat ~sep:";" asked);
            exit 1)));
  print_endline
    "queries: an undecided first query keeps the atom without a second (9 \
     combinations)"

let () =
  let x = var "x" in
  let phi = Formula.and_of [ Formula.gt x zero; Formula.geq x one ] in
  let phi' = Z3Smt.Z3interface.simplify ~id:(Some 72002) Map.Poly.empty phi in
  let n = Set.length @@ fst @@ Formula.atoms_of phi' in
  printf "decided: %s (%d atom%s)\n" (Formula.str_of phi') n
    (if n = 1 then "" else "s");
  assert (n = 1);
  print_endline "DONE"
