(* Do the Farkas leaves of binary interpolation stay sound, and over the
   rationals complete, on queries with [ite] terms and Boolean variables?

   The leaves rewrite each side into a Boolean skeleton (every [ite] term
   case-split into the propositional structure, Boolean variables kept as
   literals) and answer a pair of cubes by a complementary literal on a
   shared Boolean variable or by a Farkas certificate of its rows.  This
   test asks:

   - [skeleton] is an equivalence: on random formulas with [ite] terms,
     Boolean [ite]s, Boolean equations and Boolean variables, Z3 proves
     [phi <=> skeleton phi] valid.
   - Random pairs [A], [B] over shared numeric [x, y] and Boolean [p], local
     numeric [a] (A only) and [b] (B only) and local Boolean [q] (A) and [r]
     (B), each a disjunction of one or two cubes of random atoms (linear
     comparisons whose terms may hold [ite]s, Boolean literals, Boolean
     equations with a comparison, Boolean [ite] atoms), kept when Z3 finds
     [A /\ B] unsatisfiable.  The leaf's unchecked candidate
     ([farkas_candidate], so the construction is tested and not the leaf's
     own Z3 check) is checked here for every answer: quantifier-free, free
     variables among the shared arguments, [A => I] valid and [I /\ B]
     unsatisfiable.  Over the reals every pair must be answered (the
     relative completeness claim: the shared arguments are the whole shared
     vocabulary and no shape bound is reached); over the integers a pair may
     be declined (integer-only infeasibility).
   - The checked leaf ([Interpolant.binary] with [Farkas_lra]) answers the
     same real pairs.
   - Hand cases: an absolute value by [ite]; a conflict on a shared Boolean;
     a conflict on a Boolean outside the arguments (declined); an [ite] tower
     past the shape bound (declined, without building the cubes).
   - Two mutants of the construction ([Conflict_polarity]: a Boolean
     conflict answered by the B side's literal; [Ite_unnegated]: the
     else-branch of a case split guarded by the condition, not its negation) each produce an answer these checks refute,
     so the checks can fail.

   Build and run from the repository root with
     dune build test/farkas_ite_bool.exe && ./_build/default/test/farkas_ite_bool.exe *)

open Core
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let valid phi =
  Z3Smt.Z3interface.is_valid ~timeout:(Some 10000) ~id:None (get_fenv ()) phi

let fvs phi = Set.Poly.map (Formula.term_sort_env_of phi) ~f:fst

let shared a b =
  Set.to_list
    (Set.inter (Formula.term_sort_env_of a) (Formula.term_sort_env_of b))

(* [None] when [itp] is an interpolant of [a] and [b] over [args] *)
let refute_interpolant args a b itp =
  if not (Formula.is_quantifier_free itp) then Some "quantified"
  else if
    not (Set.is_subset (fvs itp) ~of_:(Set.Poly.of_list (List.map args ~f:fst)))
  then Some "vocabulary"
  else if not (valid (Formula.mk_imply a itp)) then Some "A does not imply I"
  else if not (valid (Formula.mk_neg (Formula.and_of [ itp; b ]))) then
    Some "I /\\ B satisfiable"
  else None

let bvar n = Term.mk_var (Ident.Tvar n) T_bool.SBool

(* the random formulas, over numeric variables of sort [s] *)
let gen rng s =
  let int n = Random.State.int rng n in
  let k n =
    if Term.is_real_sort s then T_real.mk_real (Q.of_int n)
    else T_int.mk_int (Z.of_int n)
  in
  let add a b =
    if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b
  in
  let mul c t =
    if Term.is_real_sort s then T_real.mk_rmul (k c) t else T_int.mk_mul (k c) t
  in
  let v n = Term.mk_var (Ident.Tvar n) s in
  let linear nums =
    List.fold nums
      ~init:(k (int 7 - 3))
      ~f:(fun acc x ->
        if int 3 = 0 then acc else add acc (mul (int 5 - 2) (v x)))
  in
  let cmp t c =
    match int 4 with
    | 0 -> Formula.leq t (k c)
    | 1 -> Formula.lt t (k c)
    | 2 -> Formula.geq t (k c)
    | _ -> Formula.eq t (k c)
  in
  let rec term depth nums bools =
    if depth > 0 && int 3 = 0 then
      T_bool.ifte (cond nums bools)
        (term (depth - 1) nums bools)
        (term (depth - 1) nums bools)
    else linear nums
  and cond nums bools =
    if int 2 = 0 then
      Formula.of_bool_var
        (Ident.Tvar (List.random_element_exn ~random_state:rng bools))
    else cmp (linear nums) (int 5 - 2)
  in
  let atom nums bools =
    match int 6 with
    | 0 | 1 | 2 -> cmp (term 2 nums bools) (int 5 - 2)
    | 3 ->
        let b = Ident.Tvar (List.random_element_exn ~random_state:rng bools) in
        if int 2 = 0 then Formula.of_bool_var b else Formula.of_neg_bool_var b
    | 4 ->
        (* a Boolean variable equated with a comparison *)
        Formula.eq
          (bvar (List.random_element_exn ~random_state:rng bools))
          (T_bool.of_formula (cond nums bools))
    | _ ->
        (* a Boolean ite atom *)
        Formula.of_bool_term
          (T_bool.ifte (cond nums bools)
             (bvar (List.random_element_exn ~random_state:rng bools))
             (T_bool.of_formula (cond nums bools)))
  in
  fun nums bools ->
    Formula.or_of
      (List.init
         (1 + int 2)
         ~f:(fun _ ->
           Formula.and_of (List.init (1 + int 3) ~f:(fun _ -> atom nums bools))))

(* [skeleton] is an equivalence *)
let () =
  let rng = Random.State.make [| 1031 |] in
  let n = ref 0 in
  List.iter [ T_real.SReal; T_int.SInt ] ~f:(fun s ->
      let g = gen rng s in
      for trial = 1 to 100 do
        let phi = g [ "x"; "y"; "a" ] [ "p"; "q" ] in
        match I.skeleton ~max_atoms:4096 phi with
        | None -> check (sprintf "skeleton %d: built" trial) false
        | Some psi ->
            incr n;
            check
              (sprintf "skeleton %d: equivalent: %s" trial (Formula.str_of phi))
              (valid (Formula.mk_iff phi psi))
      done);
  printf "skeleton: %d formulas compared\n%!" !n

(* random pairs; returns the number of pairs a mutant got wrong *)
let random_pairs ~mutant ~sort ~trials ~seed ~report =
  let rng = Random.State.make [| seed |] in
  let g = gen rng sort in
  let asked = ref 0 and answered = ref 0 and wrong = ref 0 in
  let leaf_answered = ref 0 in
  let reasons = Hashtbl.create (module String) in
  for trial = 1 to trials do
    let a = g [ "x"; "y"; "a" ] [ "p"; "q" ]
    and b = g [ "x"; "y"; "b" ] [ "p"; "r" ] in
    if valid (Formula.mk_neg (Formula.and_of [ a; b ])) then (
      incr asked;
      let args = shared a b in
      let tag =
        sprintf "%s %d: %s | %s"
          (if Term.is_real_sort sort then "real" else "int")
          trial (Formula.str_of a) (Formula.str_of b)
      in
      (match
         I.farkas_candidate ~mutant ~integer:false args a (Formula.mk_neg b)
       with
      | Ok itp -> (
          incr answered;
          match refute_interpolant args a b itp with
          | None -> ()
          | Some why ->
              incr wrong;
              if report then
                check
                  (sprintf "%s: %s (I = %s)" tag why (Formula.str_of itp))
                  false)
      | Error reason ->
          Hashtbl.incr reasons reason;
          if report && Term.is_real_sort sort then
            check (sprintf "%s: answered over the reals (%s)" tag reason) false);
      if report && Term.is_real_sort sort then
        match
          I.binary ~leaves:[ I.Farkas_lra ]
            ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
            ~qelim:Fn.id args a (Formula.mk_neg b)
        with
        | I.Interpolant _ -> incr leaf_answered
        | _ -> check (tag ^ ": the checked leaf answers") false)
  done;
  if report then (
    printf "%s pairs: %d unsatisfiable asked, %d answered, %d refuted%s\n%!"
      (if Term.is_real_sort sort then "real" else "integer")
      !asked !answered !wrong
      (if Term.is_real_sort sort then
         sprintf ", checked leaf answered %d" !leaf_answered
       else "");
    Hashtbl.iteri reasons ~f:(fun ~key ~data ->
        printf "  declined %d: %s\n" data key));
  check "some pairs asked" (!asked > 20);
  !wrong

let () =
  List.iter [ T_real.SReal; T_int.SInt ] ~f:(fun sort ->
      let wrong =
        random_pairs ~mutant:I.No_mutant ~sort ~trials:1000 ~seed:1031
          ~report:true
      in
      check "no answer refuted" (wrong = 0))

(* hand cases *)
let () =
  let r n = Term.mk_var (Ident.Tvar n) T_real.SReal in
  let k n = T_real.mk_real (Q.of_int n) in
  let ask args a b =
    I.farkas_candidate ~integer:false args a (Formula.mk_neg b)
  in
  (* y = |a| against y < 0 *)
  let a =
    Formula.eq (r "y")
      (T_bool.ifte
         (Formula.geq (r "a") (k 0))
         (r "a")
         (T_real.mk_rmul (k (-1)) (r "a")))
  and b = Formula.lt (r "y") (k 0) in
  (match ask (shared a b) a b with
  | Ok itp ->
      check "abs: an interpolant"
        (Option.is_none (refute_interpolant (shared a b) a b itp))
  | Error e -> check ("abs: answered: " ^ e) false);
  (* a conflict on a shared Boolean *)
  let p = Ident.Tvar "p" in
  let a = Formula.and_of [ Formula.of_bool_var p; Formula.geq (r "x") (k 0) ]
  and b =
    Formula.and_of [ Formula.of_neg_bool_var p; Formula.geq (r "x") (k 0) ]
  in
  (match ask (shared a b) a b with
  | Ok itp ->
      check "shared Boolean: the literal p"
        (Option.is_none (refute_interpolant (shared a b) a b itp)
        && Set.equal (fvs itp) (Set.Poly.singleton p))
  | Error e -> check ("shared Boolean: answered: " ^ e) false);
  (* the same conflict with p outside the arguments: declined *)
  check "Boolean outside args: declined"
    (match ask [ (Ident.Tvar "x", T_real.SReal) ] a b with
    | Error _ -> true
    | Ok _ -> false);
  (* thirteen ite terms in one comparison: 2^13 copies, past the bound *)
  let tower =
    List.fold (List.init 13 ~f:Fn.id) ~init:(k 0) ~f:(fun acc i ->
        T_real.mk_radd acc
          (T_bool.ifte (Formula.geq (r (sprintf "c%d" i)) (k 0)) (k 1) (k 0)))
  in
  let a = Formula.geq tower (k 1) and b = Formula.lt (r "c0") (k (-5)) in
  check "ite tower: declined by the shape bound"
    (match ask (shared a b) a b with
    | Error e -> String.is_substring e ~substring:"max_atoms"
    | Ok _ -> false)

(* the mutants are caught *)
let () =
  List.iter
    [
      (I.Conflict_polarity, "Conflict_polarity");
      (I.Ite_unnegated, "Ite_unnegated");
    ]
    ~f:(fun (mutant, name) ->
      let wrong =
        List.sum
          (module Int)
          [ T_real.SReal; T_int.SInt ]
          ~f:(fun sort ->
            random_pairs ~mutant ~sort ~trials:1000 ~seed:1031 ~report:false)
      in
      printf "mutant %s: %d answers refuted\n%!" name wrong;
      check (sprintf "mutant %s caught" name) (wrong > 0))

let () =
  printf "farkas_ite_bool: %d checks passed, %d failed\n" !oks !fails;
  if !fails > 0 then exit 1
