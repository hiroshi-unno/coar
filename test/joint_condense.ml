(* Does the joint condensation drop exactly what it may?
 *
 * [ClauseOld.condense_pure ~joint:true] drops a set S of atoms together with the disjuncts T of
 * the pure part that mention the variables it binds, when one substitution of variables for
 * variables (none bound in its own range, no unknown bound) maps every atom of S onto a kept atom
 * of the same polarity and every disjunct of T onto a kept disjunct, and no kept atom mentions a
 * bound variable.  The clause is then equivalent to what is left: it implies its instance under
 * the substitution, which is what is left.  The shape it is for is a premise copy whose private
 * variables are also constrained by the pure part: [condense] refuses the atom (its variables
 * occur in the pure part) and the pure-part search refuses the disjuncts (their variables occur
 * in an atom).  Cases:
 *   - a copy of one premise with its constraint is dropped, and nothing is dropped without
 *     [joint];
 *   - a copy of two premises sharing a private variable, with constraints over both, is dropped;
 *   - a copy with a premise linking it to its original (its image is [false]) is dropped;
 *   - a copy atom tied to the copy only through the pure part is dropped with it;
 *   - a copy whose constraint is not an image (a different bound) is kept;
 *   - a variable a kept atom reads is never bound (only the other copy can go);
 *   - an unknown is never bound;
 *   - a head atom is never dropped against a premise;
 *   - a copy of a closed quantified constraint with binders of its own is still an image.
 * Every result is checked equivalent to its input by Z3, each predicate read as an array of
 * Booleans (an arbitrary relation): the universal closures are asked to be equivalent for every
 * interpretation.  A randomised part plants renamed copies of random subsets of random clauses
 * and checks that something is dropped and that the result is equivalent, and checks
 * equivalence on random clauses without a planted copy.
 *
 * Build and run with
 *   dune build test/joint_condense.exe && ./_build/default/test/joint_condense.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let int_s = T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) int_s
let num n = T_int.mk_int (Z.of_int n)

let app p args =
  Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args

let set = Set.Poly.of_list

(* a predicate [p] of arity [n] read as an array variable [arr_p] *)
let encode_atom = function
  | Atom.App (Predicate.Var (Ident.Pvar p, sargs), args, _) ->
      let sort =
        List.fold_right sargs ~init:T_bool.SBool ~f:(fun s acc ->
            T_array.mk_array_sort s acc)
      in
      let arr = Term.mk_var (Ident.Tvar ("arr_" ^ p)) sort in
      Formula.eq (T_array.mk_select_app arr args) (T_bool.mk_true ())
  | a -> Formula.mk_atom a

let closure (ps, ns, phi) =
  let body =
    Formula.or_of
      (List.map (Set.to_list ps) ~f:encode_atom
      @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (encode_atom a))
      @ [ phi ])
  in
  let fv =
    Set.to_list (Formula.term_sort_env_of body)
    |> List.filter ~f:(fun (x, _) ->
           not (String.is_prefix (Ident.name_of_tvar x) ~prefix:"arr_"))
  in
  Formula.forall fv body

(* [`Eq] when Z3 proves the closures equivalent, [`Neq] when it refutes it *)
let equivalent c c' =
  let query = Formula.mk_neg (Formula.mk_iff (closure c) (closure c')) in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ query ]
  with
  | `Unsat -> `Eq
  | `Sat _ -> `Neq
  | _ -> `Unknown

let incl_order_cases = ref 0
let incl_order_diffs = ref 0
let incl_order_searched = ref 0
let prune_cases = ref 0
let prune_diffs = ref 0
let prune_fewer = ref 0

let run ?(unknowns = Set.Poly.empty) ?(joint = true) (ps, ns, lits) =
  let c = (set ps, set ns, Formula.or_of lits) in
  let dropped = ref 0 in
  let c' = ClauseOld.condense_pure ~unknowns ~joint ~joint_dropped:dropped c in
  (* with the inclusion filter on (the preprocessor's setting), the filter computed only for
     a seed that reaches the search gives what computing it for every seed before its refusal
     test gave: the same clause, the same atoms dropped, the same normalisations and search
     calls *)
  (if joint then
     let go early =
       let d = ref 0 and ch = ref 0 and nd = ref 0 in
       let ps', ns', phi' =
         ClauseOld.condense_pure ~unknowns ~joint ~joint_dropped:d ~checks_used:ch
           ~nodes_used:nd ~inclusion_candidates:true ~memo_failures:true
           ~joint_incl_before_refusal:early c
       in
       let atoms s = List.map (Set.to_list s) ~f:Atom.str_of in
       (atoms ps', atoms ns', Formula.str_of phi', !d, !ch, !nd)
     in
     incr incl_order_cases;
     let go_prune prune =
       let d = ref 0 in
       let ps', ns', phi' =
         ClauseOld.condense_pure ~unknowns ~joint ~joint_dropped:d ~inclusion_candidates:true
           ~memo_failures:true ~joint_prune_doomed:prune c
       in
       let atoms s = List.map (Set.to_list s) ~f:Atom.str_of in
       (atoms ps', atoms ns', Formula.str_of phi', !d)
     in
     ClauseOld.condense_profile_reset ();
     let unpruned = go_prune false in
     let enumerated = ClauseOld.condense_profile.seeds in
     ClauseOld.condense_profile_reset ();
     let pruned = go_prune true in
     if ClauseOld.condense_profile.seeds < enumerated then incr prune_fewer;
     incr prune_cases;
     if Stdlib.(unpruned <> pruned) then incr prune_diffs;
     let old_order = go true in
     ClauseOld.condense_profile_reset ();
     let new_order = go false in
     if ClauseOld.condense_profile.seeds_searched > 0 then incr incl_order_searched;
     if Stdlib.(old_order <> new_order) then incr incl_order_diffs);
  (c, c', !dropped)

let natoms (ps, ns, _) = Set.length ps + Set.length ns
let ndisj (_, _, phi) = List.length (Formula.disjuncts_list_of phi)

let case ?unknowns ?joint name input ~atoms ~disj =
  let c, c', _ = run ?unknowns ?joint input in
  check
    (sprintf "%s (atoms %d -> %d, expected %d; disjuncts %d -> %d, expected %d)" name
       (natoms c) (natoms c') atoms (ndisj c) (ndisj c') disj)
    (natoms c' = atoms && ndisj c' = disj);
  match equivalent c c' with
  | `Eq -> check (name ^ ": equivalent") true
  | `Neq -> check (name ^ ": equivalent (Z3 found a difference)") false
  | `Unknown ->
      incr undecided;
      check (name ^ ": equivalent (Z3 undecided)") false

let () =
  let x = v "x" and a = v "a" and a2 = v "a2" and b = v "b" and b2 = v "b2"
  and y = v "y" in
  (* forall x a a2. P(x, a) /\ a > 0 /\ P(x, a2) /\ a2 > 0 => Q(x) *)
  let input =
    ( [ app "Q" [ x ] ],
      [ app "P" [ x; a ]; app "P" [ x; a2 ] ],
      [ Formula.leq a (num 0); Formula.leq a2 (num 0) ] )
  in
  case "a premise copy with its constraint is dropped" input ~atoms:2 ~disj:1;
  case ~joint:false "nothing is dropped without joint" input ~atoms:3 ~disj:2;
  case "a copy of two premises sharing a private variable is dropped"
    ( [ app "Q" [ x ] ],
      [ app "P" [ x; a ]; app "R" [ a; b ]; app "P" [ x; a2 ]; app "R" [ a2; b2 ] ],
      [ Formula.leq a (num 0); Formula.leq b a; Formula.leq a2 (num 0); Formula.leq b2 a2 ] )
    ~atoms:3 ~disj:2;
  case "a copy whose constraint is not an image is kept"
    ( [ app "Q" [ x ] ],
      [ app "P" [ x; a ]; app "P" [ x; a2 ] ],
      [ Formula.leq a (num 0); Formula.leq a2 (num 5) ] )
    ~atoms:3 ~disj:2;
  (* the copy's linking premise [a + 1 = a2 + 1] becomes [false] under [a2 -> a] *)
  case "a copy with a premise linking it to its original is dropped, the link with it"
    ( [ app "Q" [ x ] ],
      [ app "P" [ x; a ]; app "P" [ x; a2 ] ],
      [ Formula.leq a (num 0); Formula.leq a2 (num 0);
        Formula.neq (T_int.mk_add a (num 1)) (T_int.mk_add a2 (num 1)) ] )
    ~atoms:2 ~disj:1;
  (* a copy whose callee precondition [R(b2)] mentions no variable the seed binds, only one a
     linking constraint ties to them: it goes with the rest of the copy *)
  (let b = v "b" and c = v "c" and b2' = v "b2" and c2 = v "c2" and k = v "k" in
   case "a copy atom tied to the copy by a pure constraint only is dropped with it"
     ( [ app "Q" [ k ] ],
       [ app "R" [ b ]; app "R" [ c ]; app "S" [ c; k ]; app "R" [ b2' ]; app "R" [ c2 ];
         app "S" [ c2; k ] ],
       [ Formula.neq (T_int.mk_add b (num 1)) (T_int.mk_mul (num 2) c);
         Formula.neq (T_int.mk_add b2' (num 1)) (T_int.mk_mul (num 2) c2);
         Formula.neq (T_int.mk_add c2 (num 3)) (T_int.mk_add c (num 3)) ] )
     ~atoms:4 ~disj:1);
  (* the head reads [a], so only the copy over [a2] can go *)
  let input_a =
    ( [ app "Q" [ x; a ] ],
      [ app "P" [ x; a ]; app "P" [ x; a2 ] ],
      [ Formula.leq a (num 0); Formula.leq a2 (num 0) ] )
  in
  case "a variable a kept atom reads is never bound" input_a ~atoms:2 ~disj:1;
  (let _, (_, ns, _), _ = run input_a in
   check "the premise left is the one over the variable the head reads"
     (Set.equal ns (set [ app "P" [ x; a ] ])));
  case
    ~unknowns:(Set.Poly.singleton (Ident.Tvar "a2"))
    "an unknown is never bound" input_a ~atoms:3 ~disj:2;
  case "a head atom is not dropped against a premise"
    ( [ app "P" [ x; a2 ] ],
      [ app "P" [ x; a ] ],
      [ Formula.leq a (num 0); Formula.leq a2 (num 0) ] )
    ~atoms:2 ~disj:2;
  (* a closed law, once with binder z and once with binder w, beside each copy *)
  let law bound =
    let z = Term.mk_var (Ident.Tvar bound) int_s in
    Formula.forall
      [ (Ident.Tvar bound, int_s) ]
      (Formula.or_of [ Formula.leq z a; Formula.geq z (num 0) ])
  in
  let law2 bound =
    let z = Term.mk_var (Ident.Tvar bound) int_s in
    Formula.forall
      [ (Ident.Tvar bound, int_s) ]
      (Formula.or_of [ Formula.leq z a2; Formula.geq z (num 0) ])
  in
  case "a copy of a quantified constraint with binders of its own is an image"
    ( [ app "Q" [ x ] ],
      [ app "P" [ x; a ]; app "P" [ x; a2 ] ],
      [ Formula.mk_neg (law "z"); Formula.mk_neg (law2 "w") ] )
    ~atoms:2 ~disj:1;
  ignore y

(* random clauses over P/2, R/2, Q/1 and linear comparisons *)
let () =
  Random.init 2026;
  let names = [| "x"; "y"; "u"; "w"; "t" |] in
  let preds = [| ("P", 2); ("R", 2) |] in
  let rand_var () = v names.(Random.int (Array.length names)) in
  let rand_cmp vars =
    let pick () = List.nth_exn vars (Random.int (List.length vars)) in
    match Random.int 3 with
    | 0 -> Formula.leq (pick ()) (num (Random.int 4))
    | 1 -> Formula.lt (pick ()) (pick ())
    | _ -> Formula.geq (T_int.mk_add (pick ()) (num (Random.int 3))) (pick ())
  in
  let planted = ref 0 and planted_dropped = ref 0 and random_dropped = ref 0 in
  for trial = 0 to 59 do
    let na = 1 + Random.int 2 in
    let atoms =
      List.init na ~f:(fun _ ->
          let p, n = preds.(Random.int (Array.length preds)) in
          app p (List.init n ~f:(fun _ -> rand_var ())))
    in
    let vars =
      List.dedup_and_sort ~compare:Stdlib.compare
        (List.concat_map atoms ~f:(fun a -> Set.to_list (Atom.tvs_of a)))
      |> List.map ~f:(fun x -> Term.mk_var x int_s)
    in
    let lits = List.init (1 + Random.int 3) ~f:(fun _ -> rand_cmp vars) in
    (* every fourth trial: one or two pure-only variables, each compared with an atom's
       variable, so that a joint seed's search has to bind them through its candidates (the
       inclusion filter) rather than having them fixed by the atoms' matching *)
    let lits =
      if trial mod 4 <> 0 || List.is_empty vars then lits
      else
        lits
        @ List.init (1 + Random.int 2) ~f:(fun k ->
              let w = Term.mk_var (Ident.Tvar (sprintf "w%d" k)) int_s in
              let v = List.nth_exn vars (Random.int (List.length vars)) in
              if Random.bool () then Formula.leq v w
              else Formula.geq (T_int.mk_add w (num (k + 1))) v)
    in
    let head = [ app "Q" [ rand_var () ] ] in
    let plant = trial mod 2 = 0 in
    let atoms, lits =
      if not plant then (atoms, lits)
      else (
        incr planted;
        (* a renamed copy of the atoms and of the disjuncts over the renamed variables; the
           variables the head reads are kept *)
        let head_vars = Set.Poly.union_list (List.map head ~f:Atom.tvs_of) in
        let pure_vars =
          List.filter_map (List.dedup_and_sort ~compare:Stdlib.compare
                             (List.concat_map lits ~f:(fun l -> Set.to_list (Formula.tvs_of l))))
            ~f:(fun x ->
              if List.exists vars ~f:(function Term.Var (y, _, _) -> Stdlib.(x = y) | _ -> false)
              then None
              else Some (Term.mk_var x int_s))
        in
        let ren =
          List.filter_map (vars @ pure_vars) ~f:(function
            | Term.Var (x, s, _) when not (Set.mem head_vars x) ->
                Some (x, Term.mk_var (Ident.Tvar (Ident.name_of_tvar x ^ "_c")) s)
            | _ -> None)
          |> Map.Poly.of_alist_exn
        in
        ( atoms @ List.map atoms ~f:(Atom.subst ren),
          lits @ List.map lits ~f:(Formula.subst ren) ))
    in
    let c, c', d = run (head, atoms, lits) in
    if plant && d > 0 then incr planted_dropped;
    if (not plant) && d > 0 then incr random_dropped;
    let name = sprintf "random %d%s (dropped %d atoms)" trial (if plant then " planted" else "") d in
    if natoms c' < natoms c || ndisj c' < ndisj c then
      match equivalent c c' with
      | `Eq -> check (name ^ ": equivalent") true
      | `Neq -> check (name ^ ": equivalent (Z3 found a difference)") false
      | `Unknown -> incr undecided
  done;
  printf "planted copies dropped: %d of %d; joint drops without a planted copy: %d\n"
    !planted_dropped !planted !random_dropped;
  check "most planted copies are dropped" (!planted_dropped * 2 >= !planted)

let () =
  printf
    "inclusion filter only for searched seeds: %d of %d calls differ from the old order (%d calls \
     with a joint seed searched)\n"
    !incl_order_diffs !incl_order_cases !incl_order_searched;
  check "the inclusion filter computed only for searched seeds changes no result"
    (!incl_order_searched > 0 && !incl_order_diffs = 0)

let () =
  printf
    "doomed partial closures pruned: %d of %d calls differ from no pruning; %d calls hand over \
     fewer seeds\n"
    !prune_diffs !prune_cases !prune_fewer;
  check "pruning doomed partial closures gives the unpruned result on these clauses" (!prune_cases > 0 && !prune_diffs = 0)

let () =
  printf "joint_condense: %d ok, %d failed, %d undecided by Z3\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
