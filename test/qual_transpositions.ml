(* Property test: [Qual.add_arg_transpositions] (which skips swaps of
   parameters a binder-free qualifier does not mention) returns the same set
   as [Qual.add_arg_transpositions_reference] (every swap substituted), and so
   [Qual.add_arg_permutations] is unchanged.  Random qualifiers over
   parameters of three sorts (two integer classes share [Int]), with and
   without a quantifier binding one of the parameter names (a case with a
   binder is compared by size: the reference's own fresh names differ run to
   run).  Prints
   "qual_transpositions: N ok" or fails. *)
open Core
open Ast
open LogicOld

let check_sort_identity () =
  let x = Ident.Tvar "sort_x" and y = Ident.Tvar "sort_y" in
  let check name left right expect_swap =
    let dt =
      Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt
      |> fun dt -> Datatype.add_cons dt (Datatype.mk_cons "empty")
      |> fun dt ->
      Datatype.add_cons dt
        (Datatype.mk_cons "wrap" ~sels:[ Datatype.mk_sel "value" left ])
    in
    let phi =
      Formula.eq (T_dt.mk_cons dt "wrap" [ Term.mk_var x left ])
        (T_dt.mk_cons dt "empty" [])
    in
    if Option.is_some (ill_sorted_cons_in_formula phi) then
      failwithf "qual_transpositions: %s input is ill sorted" name ();
    let right_box =
      Formula.eq (T_dt.mk_cons dt "wrap" [ Term.mk_var y right ])
        (T_dt.mk_cons dt "empty" [])
    in
    let rejected = Option.is_some (ill_sorted_cons_in_formula right_box) in
    if Bool.(rejected = expect_swap) then
      failwithf "qual_transpositions: %s constructor guard rejected=%b" name
        rejected ();
    let expected_key = Datatype.structural_sort_key left in
    let quals = Set.Poly.singleton ([ (x, left); (y, right) ], phi) in
    List.iter
      [ ("reference", Qual.add_arg_transpositions_reference);
        ("optimized", fun qs -> Qual.add_arg_transpositions qs) ]
      ~f:(fun (implementation, transpose) ->
        let result = transpose quals in
        Set.iter result ~f:(fun (_, generated) ->
            Set.iter (Formula.filtered_terms_of generated ~f:(function
                | Term.FunApp (T_dt.DTCons _, _, _) -> true
                | _ -> false)) ~f:(function
                | Term.FunApp (_, [ argument ], _) ->
                    if not (Sexp.equal expected_key
                              (Datatype.structural_sort_key (Term.sort_of argument))) then
                      failwithf "qual_transpositions: %s %s changed constructor argument sort"
                        name implementation ()
                | _ -> ());
            match ill_sorted_cons_in_formula generated with
            | None -> ()
            | Some message ->
                failwithf "qual_transpositions: %s %s generated %s" name
                  implementation message ());
        let swapped =
          Set.exists result ~f:(fun (_, generated) ->
              Set.mem (Formula.tvs_of generated) y)
        in
        if Bool.(swapped <> expect_swap) then
          failwithf "qual_transpositions: %s %s swap=%b expected=%b" name
            implementation swapped expect_swap ())
  in
  let integer = T_int.SInt and named_int = T_dt.SUS ("int", []) in
  if not (String.equal (Term.str_of_sort integer) (Term.str_of_sort named_int)) then
    failwith "qual_transpositions: scalar collision fixture no longer collides";
  check "ScalarSortIdentity" integer named_int false;
  check "SequenceSortIdentity" (T_seq.SSeq integer) (T_seq.SSeq named_int) false;
  check "EqualSortIdentity" integer integer true;
  printf "qual_transpositions: 3 independent sort controls ok\n"

let () =
  check_sort_identity ();
  Random.init 20261028;
  let seq_int = T_seq.SSeq T_int.SInt in
  let params =
    [
      (Ident.Tvar "a", T_int.SInt);
      (Ident.Tvar "b", T_int.SInt);
      (Ident.Tvar "c", T_bool.SBool);
      (Ident.Tvar "d", T_int.SInt);
      (Ident.Tvar "s", seq_int);
      (Ident.Tvar "t", seq_int);
      (Ident.Tvar "e", T_bool.SBool);
    ]
  in
  let ints = List.filter params ~f:(fun (_, s) -> Stdlib.(s = T_int.SInt)) in
  let seqs = List.filter params ~f:(fun (_, s) -> Stdlib.(s = seq_int)) in
  let pick l = List.nth_exn l (Random.int (List.length l)) in
  let int_term () =
    if Random.int 5 = 0 then
      let x, _ = pick seqs in
      T_seq.mk_len T_int.SInt (Term.mk_var x seq_int)
    else
      let x, s = pick ints in
      if Random.bool () then Term.mk_var x s
      else T_int.mk_add (Term.mk_var x s) (T_int.from_int (Random.int 3))
  in
  let atom () =
    match Random.int 3 with
    | 0 -> Formula.geq (int_term ()) (int_term ())
    | 1 -> Formula.eq (int_term ()) (int_term ())
    | _ ->
        let x, _ = pick seqs and y, _ = pick seqs in
        Formula.eq (Term.mk_var x seq_int) (Term.mk_var y seq_int)
  in
  let rec formula d =
    if d = 0 then atom ()
    else
      match Random.int 4 with
      | 0 -> Formula.mk_and (formula (d - 1)) (formula (d - 1))
      | 1 -> Formula.mk_or (formula (d - 1)) (formula (d - 1))
      | 2 -> Formula.mk_neg (formula (d - 1))
      | _ ->
          (* a binder reusing a parameter's name: the reference may rename it *)
          let x, s = pick ints in
          Formula.mk_forall [ (x, s) ] (formula (d - 1))
  in
  let n = 3000 in
  let exact = ref 0 in
  for i = 1 to n do
    let k = 1 + Random.int 6 in
    let quals =
      Set.Poly.of_list
      @@ List.init k ~f:(fun _ -> (params, formula (Random.int 3)))
    in
    (* the one-variable orbits the swaps group: a qualifier whose only free
       variable is an integer parameter, often beside its copy at another
       integer parameter *)
    let quals =
      Set.fold quals ~init:quals ~f:(fun acc (ps, phi) ->
          match Set.to_list (Formula.tvs_of phi) with
          | [ x ] when Formula.is_quantifier_free phi && Random.bool () ->
              let y, sy = pick ints in
              if Ident.tvar_equal x y then acc
              else
                Set.add acc
                  (ps, Formula.subst (Map.Poly.singleton x (Term.mk_var y sy)) phi)
          | _ -> acc)
    in
    let r = Qual.add_arg_transpositions_reference quals in
    let f = Qual.add_arg_transpositions quals in
    let binders =
      Set.exists quals ~f:(fun (_, phi) -> not (Formula.is_quantifier_free phi))
    in
    (* a swap under a binder that clashes draws a fresh bound name, so two
       runs of the reference itself differ in those names: such cases are
       compared by size, the binder-free ones exactly *)

    if (binders && Set.length r <> Set.length f)
       || ((not binders) && not (Set.equal r f))
    then (
      Set.iter (Set.diff r f) ~f:(fun (_, phi) ->
          printf "ref only: %s\n" (Formula.str_of phi));
      Set.iter (Set.diff f r) ~f:(fun (_, phi) ->
          printf "new only: %s\n" (Formula.str_of phi));
      Set.iter quals ~f:(fun (_, phi) ->
          printf "input: %s\n" (Formula.str_of phi));
      failwithf "qual_transpositions: case %d differs (%d vs %d)" i
        (Set.length r) (Set.length f) ());
    if not binders then incr exact;
    (* the closure swaps only what the previous round added (and every
       qualifier with a binder): the same set as the plain closure over the
       optimized swaps, exactly without binders and in size with them *)
    (let rec grow_plain prev =
       let next = Qual.add_arg_transpositions prev in
       if Set.length next <= Set.length prev || Set.length next > 256 then next
       else grow_plain next
     in
     let plain = grow_plain quals and semi = Qual.add_arg_permutations quals in
     if
       (binders && Set.length plain <> Set.length semi)
       || ((not binders) && not (Set.equal plain semi))
     then
       failwithf "qual_transpositions: semi-naive closure of case %d differs \
                  (%d vs %d)" i (Set.length plain) (Set.length semi) ());
    if i mod 10 = 0 && not binders then
      let rec grow_ref prev =
        let next = Qual.add_arg_transpositions_reference prev in
        if Set.length next <= Set.length prev || Set.length next > 256 then next
        else grow_ref next
      in
      if not (Set.equal (grow_ref quals) (Qual.add_arg_permutations quals)) then
        failwithf "qual_transpositions: permutations of case %d differ" i ()
  done;
  printf "qual_transpositions: %d ok (%d exact)\n" n !exact
