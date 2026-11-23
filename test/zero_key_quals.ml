(* Is a hole's template instantiated at a model the same term whether or not
   the qualifiers whose parameter the model sets to 0 are built into it?

   The solution template turns a model of the synthesis query into a
   candidate by building each hole's template from its qualifiers
   ([Templ.gen_from_qualifiers]: [(k > 0 => q) /\ (k < 0 => not q)] per
   qualifier), substituting the model's parameter values and simplifying.
   [Templ.drop_zero_key_quals] leaves out, before building, the qualifiers
   whose parameter the model gives the literal 0.  This test builds random
   holes (qualifiers over integer and Boolean parameters: comparisons,
   equalities, disjunctions, divisibility, a qualifier repeated, a qualifier
   that simplifies to [true] or [false]) and random parameter values (0, 1,
   -1, 2 and no value), and checks per case that
   (1) the two instantiated templates print identically (the same term, not
       merely an equivalent one);
   (2) the kept qualifiers are a sub-list of the input in the same order,
       holding every qualifier whose parameter is not the literal 0;
   (3) the two are equivalent (asked of Z3) on a sample of cases;
   and that a mutant which also drops a qualifier whose parameter is 1 is
   caught by (1) on some case. *)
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

let () = Random.init 20261010
let tv s = Ident.Tvar s
let params = [ (tv "x", T_int.SInt); (tv "y", T_int.SInt); (tv "b", T_bool.SBool) ]
let qparams = [ (tv "u", T_int.SInt); (tv "v", T_int.SInt); (tv "c", T_bool.SBool) ]
let iv s = Term.mk_var (tv s) T_int.SInt
let n k = T_int.mk_int (Z.of_int k)

let rand_int_term () =
  match Random.int 4 with
  | 0 -> iv "u"
  | 1 -> iv "v"
  | 2 -> T_int.mk_add (iv "u") (n (Random.int 5 - 2))
  | _ -> T_int.mk_sub (iv "u") (iv "v")

let rec rand_qual depth =
  match Random.int (if depth > 0 then 9 else 7) with
  | 0 -> Formula.geq (rand_int_term ()) (n (Random.int 5 - 2))
  | 1 -> Formula.gt (rand_int_term ()) (rand_int_term ())
  | 2 -> Formula.eq (rand_int_term ()) (n (Random.int 3))
  | 3 -> Formula.of_bool_var (tv "c")
  | 4 -> Formula.mk_true ()
  | 5 -> Formula.geq (iv "u") (iv "u")
  | 6 ->
      Formula.mk_atom (T_int.mk_pdiv (n 2) (rand_int_term ()))
  | 7 -> Formula.or_of [ rand_qual (depth - 1); rand_qual (depth - 1) ]
  | _ -> Formula.mk_neg (rand_qual (depth - 1))

let rand_value () =
  match Random.int 6 with
  | 0 | 1 -> Some (Logic.IntTerm.mk_int Z.zero)
  | 2 -> Some (Logic.IntTerm.mk_int Z.one)
  | 3 -> Some (Logic.IntTerm.mk_int Z.minus_one)
  | 4 -> Some (Logic.IntTerm.mk_int (Z.of_int 2))
  | _ -> None

let instantiate sub quals =
  let senv = Logic.of_old_sort_env_list params in
  Templ.gen_from_qualifiers (senv, quals)
  |> Logic.ExtTerm.subst sub
  |> Logic.ExtTerm.simplify_formula Map.Poly.empty (Map.Poly.of_alist_exn senv)

(* the simplifier gives the lambda's binders fresh names on every call, so
   the two terms are compared with their binders renamed by position *)
let canon t =
  let senv, body = Logic.ExtTerm.let_lam t in
  let senv' =
    List.mapi senv ~f:(fun i (_, s) -> (tv (sprintf "p%d" (i + 1)), s))
  in
  let ren =
    Map.Poly.of_alist_exn (List.map2_exn senv senv' ~f:(fun (x, _) (y, _) -> (x, y)))
  in
  (senv', Logic.ExtTerm.rename ren body)

let str_canon t =
  let senv, body = canon t in
  String.concat ~sep:","
    (List.map senv ~f:(fun (x, s) ->
         Ident.name_of_tvar x ^ ":" ^ Logic.ExtTerm.str_of_sort s))
  ^ ". " ^ Logic.ExtTerm.str_of body

let mutant_caught = ref false

let () =
  for case = 1 to 400 do
    let nq = 1 + Random.int 12 in
    let quals =
      let base =
        List.init nq ~f:(fun i ->
            (tv (sprintf "k%d" i), (i, qparams, rand_qual 2)))
      in
      (* a qualifier repeated under a second parameter *)
      if nq > 2 && Random.bool () then
        let _, (_, ps, q) = List.hd_exn base in
        base @ [ (tv "kdup", (nq, ps, q)) ]
      else base
    in
    let values =
      List.filter_map quals ~f:(fun (k, _) ->
          Option.map (rand_value ()) ~f:(fun v -> (k, v)))
    in
    let sub = Map.Poly.of_alist_exn values in
    (* a parameter without a value takes the dummy value, as the solution
       template's [remove_dontcare_elem] gives it *)
    let sub_full =
      List.fold quals ~init:sub ~f:(fun acc (k, _) ->
          if Map.Poly.mem acc k then acc
          else Map.Poly.set acc ~key:k ~data:(Logic.ExtTerm.mk_dummy Logic.IntTerm.SInt))
    in
    let kept = Templ.drop_zero_key_quals ~value_of:(Map.Poly.find sub_full) quals in
    let full = instantiate sub_full quals in
    let dropped = instantiate sub_full kept in
    let s1 = str_canon full and s2 = str_canon dropped in
    check (sprintf "case %d: same term\n  %s\n  %s" case s1 s2) (String.equal s1 s2);
    let names = List.map ~f:fst in
    check (sprintf "case %d: order kept" case)
      (List.equal Ident.tvar_equal (names kept)
         (List.filter (names quals) ~f:(List.mem (names kept) ~equal:Ident.tvar_equal)));
    check (sprintf "case %d: nonzero kept" case)
      (List.for_all quals ~f:(fun (k, _) ->
           match Map.Poly.find sub_full k with
           | Some (Logic.Con (Logic.IntTerm.Int z, _)) when Z.equal z Z.zero -> true
           | _ -> List.mem (names kept) k ~equal:Ident.tvar_equal));
    if case mod 20 = 0 then (
      let body t =
        let senv, phi = canon t in
        Logic.ExtTerm.to_old_fml Map.Poly.empty (Map.Poly.of_alist_exn senv) phi
      in
      check (sprintf "case %d: equivalent" case)
        (Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
           (Formula.mk_iff (body full) (body dropped))));
    (* the mutant: a qualifier whose parameter is 1 dropped as well *)
    let mutant =
      List.filter kept ~f:(fun (k, _) ->
          match Map.Poly.find sub_full k with
          | Some (Logic.Con (Logic.IntTerm.Int z, _)) -> not (Z.equal z Z.one)
          | _ -> true)
    in
    if not (String.equal s1 (str_canon (instantiate sub_full mutant)))
    then mutant_caught := true
  done;
  check "mutant dropping parameter 1 caught" !mutant_caught;
  printf "zero_key_quals: ok %d, violations %d\n" !ok !bad;
  if !bad > 0 then exit 1
