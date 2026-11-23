(* Does the condensation of a clause that applies no unknown keep its contract?
 *
 * [Preprocessing.PvarEliminator.UnknownFreeCondense.disjuncts ~unknowns phi] reads [phi] as the
 * disjunction of a clause's universal closure and rewrites it by four equivalences of that
 * closure: sequence equations cancelled ([a ++ x = a ++ y] to [x = y]), an equation between two
 * variables of one sort applied as a renaming ([ClauseOld.merge_var_equations]), the bound
 * variables of each quantified disjunct renamed canonically, and the disjuncts that a renaming of
 * variables occurring nowhere else maps onto kept disjuncts dropped.  The result must
 *   - have a universal closure valid exactly when [phi]'s is (the sorts here are Int and
 *     sequences of Int, whose structures the theory fixes, so a closed formula's truth is one
 *     value and equivalence of the closures is agreement of their validity, asked of Z3);
 *   - mention no free variable [phi] does not;
 *   - be [phi] itself (physically) when nothing applies, and in particular when no equation
 *     between two variables of a sort other than Int ties two copies (the pass's gate);
 *   - never rename a variable of [unknowns], nor read an equation that sits under a conjunction.
 * The hand cases include the shape the rewrite is for: two copies of a loop invariant's
 * existential fact, each skolemized to a witness of its own and tied by [p ++ e = p ++ c], of
 * which one copy must go.  A randomised part builds disjunctions over sequence and integer
 * variables with planted equations and renamed copies, and checks the validity agreement, with a
 * mutant (an equation disjunct dropped without the renaming) that the same check must catch.
 *
 * Build and run with
 *   dune build test/condense_unknown_free.exe && ./_build/default/test/condense_unknown_free.exe *)

open Core
open Ast
open Ast.LogicOld
module UFC = Preprocessing.PvarEliminator.UnknownFreeCondense

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int_s = T_int.SInt
let seq_s = T_seq.mk_seq_sort int_s
let tv s = Ident.Tvar s
let iv s = Term.mk_var (tv s) int_s
let sv s = Term.mk_var (tv s) seq_s
let num n = T_int.mk_int (Z.of_int n)
let len s = T_seq.mk_len int_s s
let nth s i = T_seq.mk_nth int_s s i
let cat a b = T_seq.mk_concat int_s a b
let unit_ t = T_seq.mk_unit int_s t
let atom a = Formula.mk_atom a
let neq a b = atom (T_bool.mk_neq a b)
let eq a b = atom (T_bool.mk_eq a b)
let lt a b = atom (T_int.mk_lt a b)
let geq a b = atom (T_int.mk_geq a b)

(* forall k. k < 0 \/ k >= len s \/ nth s k = k + c: every item of [s] is
   its index shifted by [c]; [k] a binder named per call *)
let shifted k s c =
  Formula.mk_forall
    [ (tv k, int_s) ]
    (Formula.or_of
       [
         lt (iv k) (num 0);
         geq (iv k) (len s);
         eq (nth s (iv k)) (T_int.mk_add (iv k) c);
       ])

let no_unknowns = Set.Poly.empty
let run ?(unknowns = no_unknowns) phi = UFC.disjuncts ~unknowns phi
let ndisj phi = List.length (Formula.disjuncts_list_of phi)

let closure phi =
  let fvs = Set.to_list (Formula.term_sort_env_of phi) in
  if List.is_empty fvs then phi else Formula.mk_forall fvs phi

(* `Valid, `Invalid or `Unknown for the closure of [phi] (its negation
   asked of Z3 in a context of its own under a budget) *)
let validity phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 4000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Unknown
  | exception e when not (Common.Timer.is_async e) -> `Unknown

let fvs_within phi phi' =
  Set.is_subset (Formula.tvs_of phi') ~of_:(Formula.tvs_of phi)

(* Independent FVar heads retain their identity under scalar equation merging. *)
let head_scope_tests () =
  let x = tv "__merge_head_x" and y = tv "__merge_head_y" in
  let farg = tv "__merge_head_arg" in
  let saved_fenv = get_fenv () in
  let was_x = Hash_set.mem defined_fvars x and was_y = Hash_set.mem defined_fvars y in
  Exn.protect
    ~finally:(fun () ->
      set_fenv saved_fenv;
      if not was_x then Hash_set.remove defined_fvars x;
      if not was_y then Hash_set.remove defined_fvars y)
    ~f:(fun () ->
      let defs = Map.Poly.of_alist_exn
        [x,([farg,int_s],T_bool.SBool,T_bool.mk_true (),true,Formula.mk_true ());
         y,([farg,int_s],T_bool.SBool,T_bool.mk_false (),true,Formula.mk_true ())] in
      update_fenv defs;
      let call_y = Formula.of_bool_term
        (Term.mk_fvar_app y [int_s] T_bool.SBool [num 0]) in
      let closed sort phi = Formula.mk_forall [x,sort;y,sort] phi in
      let invalid sort phi =
        match Z3Smt.Z3interface.check_valid ~timeout:(Some 1000)
            ~fresh_solver:true ~id:None defs (closed sort phi) with
        | `Invalid _ -> true | _ -> false in
      let mk sort = Formula.mk_or
        (neq (Term.mk_var x sort) (Term.mk_var y sort)) call_y in
      let int_phi = mk int_s in
      let _,_,int_after = ClauseOld.merge_int_var_equations ~unknowns:no_unknowns
        (Set.Poly.empty,Set.Poly.empty,int_phi) in
      check "integer equation substitution preserves independent unary FVar head"
        (invalid int_s int_phi && invalid int_s int_after);
      let bool_phi = mk T_bool.SBool in
      let _,_,bool_after = ClauseOld.merge_var_equations ~unknowns:no_unknowns
        (Set.Poly.empty,Set.Poly.empty,bool_phi) in
      check "Boolean equation substitution preserves independent unary FVar head"
        (invalid T_bool.SBool bool_phi && invalid T_bool.SBool bool_after);
      check "unknown-free condensation preserves independent unary FVar head"
        (invalid T_bool.SBool bool_phi && invalid T_bool.SBool (run bool_phi));
      let raw_x = Term.mk_var x T_bool.SBool and raw_y = Term.mk_var y T_bool.SBool in
      let safe = Formula.mk_or (neq raw_x raw_y) (eq raw_x raw_y) in
      let _,_,safe_after = ClauseOld.merge_var_equations ~unknowns:no_unknowns
        (Set.Poly.empty,Set.Poly.empty,safe) in
      check "ordinary same-sort variable equation remains usable"
        (List.length (Formula.disjuncts_list_of safe_after) = 1
         && (match Z3Smt.Z3interface.check_valid ~timeout:(Some 1000)
              ~fresh_solver:true ~id:None defs (closed T_bool.SBool safe_after) with
             | `Valid -> true | _ -> false)))


let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--head-scope-only") then (
    head_scope_tests ();
    printf "%d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  ignore closure;
  (* the motivating shape: a clause premising one existential fact twice,
     skolemized to witnesses [c] (with its item sequence [d]) and [e] (with
     [f]), tied by [p ++ e = p ++ c]; read as a disjunction, each premise is
     negated *)
  let copy s fs i =
    [
      neq (len s) (iv "n");
      Formula.mk_neg (shifted ("k_" ^ fs) s (iv i));
      neq (len (sv fs)) (T_int.mk_add (len s) (num 1));
    ]
  in
  let p = sv "p" in
  let goal = geq (iv "n") (num 0) in
  let phi =
    Formula.or_of
      (copy (sv "c") "d" "i0"
      @ [ neq (cat p (sv "e")) (cat p (sv "c")) ]
      @ copy (sv "e") "f" "i0"
      @ [ goal ])
  in
  let phi' = run phi in
  check "two skolemized copies of one fact: one copy dropped"
    (ndisj phi' = 4);
  let has x = Set.mem (Formula.tvs_of phi') (tv x) in
  check "two skolemized copies: one witness and one item sequence are left"
    (Bool.( <> ) (has "c") (has "e") && Bool.( <> ) (has "d") (has "f"));
  check "two skolemized copies: free variables are a subset" (fvs_within phi phi');
  (match (validity phi, validity phi') with
  | `Valid, `Valid -> check "two skolemized copies: both closures valid" true
  | a, b ->
      check
        (sprintf "two skolemized copies: closures agree (%s)"
           (match (a, b) with
           | `Invalid, `Invalid -> "both invalid"
           | _ -> "undecided or disagreeing"))
        Stdlib.(a = b && a <> `Unknown));

  (* both copies' variables are read elsewhere: no renaming of private
     variables maps one onto the other, so both are kept *)
  let phi =
    Formula.or_of
      (copy (sv "c") "d" "i0"
      @ copy (sv "e") "f" "i1"
      @ [ geq (len (sv "f")) (len (sv "d")); lt (iv "i0") (iv "i1"); goal ])
  in
  let phi' = run phi in
  check "copies tied by other disjuncts are both kept" (ndisj phi' = ndisj phi);
  (* the same copies with nothing else reading the first: a renaming of its
     private variables maps it onto the second, but no equation between
     two non-integer variables ties them, so the pass does not act *)
  let phi =
    Formula.or_of
      (copy (sv "c") "d" "i0"
      @ copy (sv "e") "f" "i1"
      @ [ geq (len (sv "f")) (num 2); goal ])
  in
  check "no non-integer variable equation: the input is returned physically"
    (phys_equal (run phi) phi);
  (* with such an equation elsewhere in the clause, the private copy goes *)
  let phi =
    Formula.or_of
      (copy (sv "c") "d" "i0"
      @ copy (sv "e") "f" "i1"
      @ [ neq (cat p (sv "g")) (cat p (sv "h")); geq (len (sv "f")) (len (sv "h")); goal ])
  in
  let phi' = run phi in
  check "a copy over private variables only is dropped" (ndisj phi' = ndisj phi - 4);
  check "a copy over private variables: closures agree"
    (match (validity phi, validity phi') with
    | `Unknown, _ | _, `Unknown -> false
    | a, b -> Stdlib.(a = b));

  (* an unknown is never renamed *)
  let phi = Formula.or_of [ neq (sv "x") (sv "y"); geq (len (sv "x")) (len (sv "y")) ] in
  let phi' = run ~unknowns:(Set.Poly.singleton (tv "y")) phi in
  check "an unknown is not renamed: the equation stays"
    (Set.mem (Formula.tvs_of phi') (tv "y") && Set.mem (Formula.tvs_of phi') (tv "x"));
  let phi' = run phi in
  check "a sequence equation between variables renames one into the other"
    (Bool.( <> )
       (Set.mem (Formula.tvs_of phi') (tv "x"))
       (Set.mem (Formula.tvs_of phi') (tv "y")));

  (* an equation under a conjunction is not a premise *)
  let phi =
    Formula.or_of
      [
        Formula.and_of [ neq (sv "x") (sv "y"); lt (iv "i") (num 0) ];
        geq (len (sv "y")) (num 0);
      ]
  in
  check "an equation under a conjunction is left alone" (phys_equal (run phi) phi);

  (* nothing to do: returned physically *)
  let phi = Formula.or_of [ lt (iv "i") (num 0); geq (len (sv "x")) (iv "i") ] in
  check "nothing applies: the input is returned physically" (phys_equal (run phi) phi);

  (* randomised: disjunctions over sequences x y z and integers i j, with
     planted equations and renamed copies over a private w *)
  let rng = Random.State.make [| 20261022 |] in
  let seqs = [| "x"; "y"; "z" |] and ints = [| "i"; "j" |] in
  let pick a = a.(Random.State.int rng (Array.length a)) in
  let kcount = ref 0 in
  let lit s =
    let i = iv (pick ints) in
    match Random.State.int rng 8 with
    | 0 -> neq (len (sv s)) i
    | 1 -> eq (len (sv s)) i
    | 2 -> neq (nth (sv s) (num 0)) i
    | 3 -> lt (len (sv s)) (num 2)
    | 4 ->
        incr kcount;
        shifted (sprintf "k%d" !kcount) (sv s) i
    | 5 ->
        incr kcount;
        Formula.mk_neg (shifted (sprintf "k%d" !kcount) (sv s) i)
    | 6 -> neq (cat (unit_ i) (sv s)) (cat (unit_ i) (sv (pick seqs)))
    | _ -> neq (sv s) (sv (pick seqs))
  in
  let rename_x_to_w phi =
    Formula.subst (Map.Poly.singleton (tv "x") (sv "w")) phi
  in
  let changed = ref 0 and agreed = ref 0 and decided = ref 0 in
  let disagree = ref 0 and outside = ref 0 and mutant_caught = ref 0 in
  for _ = 1 to 150 do
    let base = List.init (2 + Random.State.int rng 4) ~f:(fun _ -> lit (pick seqs)) in
    let copies =
      if Random.State.bool rng then
        List.filter_map base ~f:(fun d ->
            let names = Set.Poly.map (Formula.tvs_of d) ~f:Ident.name_of_tvar in
            if Set.mem names "x" && not (Set.mem names "y") then
              Some (rename_x_to_w d)
            else None)
      else []
    in
    let eqs =
      match Random.State.int rng 3 with
      | 0 -> [ neq (sv "x") (sv "y") ]
      | 1 -> [ neq (cat (sv "z") (sv "x")) (cat (sv "z") (sv "y")) ]
      | _ -> []
    in
    let phi = Formula.or_of (base @ copies @ eqs) in
    let phi' = run phi in
    if not (phys_equal phi phi') then incr changed;
    if not (fvs_within phi phi') then incr outside;
    (match (validity phi, validity phi') with
    | `Unknown, _ | _, `Unknown -> ()
    | a, b ->
        incr decided;
        if Stdlib.(a = b) then incr agreed else incr disagree);
    (* the mutant: an equation disjunct dropped without the renaming *)
    match eqs with
    | [ e ] -> (
        let mutant =
          Formula.or_of
            (List.filter (Formula.disjuncts_list_of phi) ~f:(fun d ->
                 not (Stdlib.( == ) d e)))
        in
        match (validity phi, validity mutant) with
        | `Valid, `Invalid | `Invalid, `Valid -> incr mutant_caught
        | _ -> ())
    | _ -> ()
  done;
  printf "random: %d changed, %d decided, %d agreed, %d disagreed, %d mutants caught\n"
    !changed !decided !agreed !disagree !mutant_caught;
  check "random: the rewrite acted on some clauses" (!changed >= 20);
  check "random: most clauses decided both ways" (!decided >= 75);
  check "random: no disagreement in validity" (!disagree = 0);
  check "random: no new free variable" (!outside = 0);
  check "random: the check catches the mutant" (!mutant_caught >= 1);
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
