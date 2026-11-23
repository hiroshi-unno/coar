(* Does [Evaluator.elim_onepoint_and_split_binders] preserve meaning, and does
 * it remove the binders it is meant to remove -- and only those?
 *
 * The pass rewrites the quantifiers of a formula's spine by three exact rules:
 * the one-point rule ([exists x. x = t /\ phi] is [phi[t/x]], dually for a
 * universal), the split of a variable of a single-constructor datatype into its
 * fields (with selector folding), and the split of a sequence whose length a
 * literal fixes into that many units.  Each case below is checked twice:
 *   - Z3 is asked whether [input <=> output] is VALID; an [Invalid] answer is a
 *     violation, an undecided one is reported apart and is not a pass;
 *   - the output's binders are inspected: a variable the rules should have
 *     eliminated must be gone, and one they must NOT touch must still be there.
 * The side conditions are what the second half pins: a variable occurring in
 * its own defining term, a datatype with two constructors, an equality under a
 * universal (which defines nothing there), and a quantifier inside a TERM (an
 * embedded formula), which the pass must leave alone.
 *
 * No benchmark can state this: the formulas the pass sees are the residual
 * constraints of a problem whose every unknown preprocessing eliminated, which
 * nothing prints, so the formulas are built here.
 *
 * Build and run with
 *   dune build test/onepoint_split.exe && ./_build/default/test/onepoint_split.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let rewrite = Evaluator.elim_onepoint_and_split_binders

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ())
      phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

(* [exists xs. body] as its body with [xs] free, which is what an implication
   out of it may be checked with: [(exists xs. a) => b] is valid exactly when
   [a => b] is, [xs] not free in [b] (the names here are fresh or local to one
   side).  Asked this way Z3 decides equivalences it leaves undecided as one
   [iff] between two existentials over a datatype. *)
let open_exists = function
  | Formula.Bind (Formula.Exists, _, body, _) -> body
  | phi -> phi

let bound_of_top = function
  | Formula.Bind (Formula.Exists, senv, _, _) -> senv
  | _ -> []

(* The direction from the output back to an existential over a datatype asks
   Z3 to BUILD a value of that datatype, which is the very thing it does not do
   (and the reason the pass exists).  A case may supply the witness: a term for
   each variable of the input's top existential, over the output's top
   existential variables.  [(exists ys. b) => a[xs := w]] valid implies
   [(exists ys. b) => exists xs. a].  A witness that does not fit only fails to
   decide; it is never counted as a violation. *)
let equivalence ?witness phi phi' =
  match valid (Formula.mk_iff phi phi') with
  | (`Valid | `Invalid) as r -> r
  | `Undecided -> (
      let back =
        match valid (Formula.mk_imply (open_exists phi') phi) with
        | `Undecided -> (
            match witness with
            | None -> `Undecided
            | Some w -> (
                let sub = Map.Poly.of_alist_exn (w (bound_of_top phi')) in
                match
                  valid
                    (Formula.mk_imply (open_exists phi')
                       (Formula.subst sub (open_exists phi)))
                with
                | `Valid -> `Valid
                | _ -> `Undecided))
        | r -> r
      in
      match (valid (Formula.mk_imply (open_exists phi) phi'), back) with
      | `Valid, `Valid -> `Valid
      | `Invalid, _ | _, `Invalid -> `Invalid
      | _ -> `Undecided)

let equivalent ?witness name phi phi' =
  match equivalence ?witness phi phi' with
  | `Valid ->
      incr ok;
      printf "ok   %s: equivalent\n" name
  | `Invalid ->
      incr bad;
      printf "FAIL %s: NOT equivalent\n  in:  %s\n  out: %s\n" name
        (Formula.str_of phi) (Formula.str_of phi')
  | _ ->
      incr undecided;
      printf "UNDECIDED %s: Z3 did not decide the equivalence\n  out: %s\n" name
        (Formula.str_of phi')

(* every variable bound by a quantifier of the formula's spine or of a formula
   embedded in one of its terms, with its sort *)
let rec bound_of_formula phi =
  match phi with
  | Formula.Atom (atom, _) -> (
      match atom with
      | Atom.App (_, ts, _) -> List.concat_map ts ~f:bound_of_term
      | _ -> [])
  | Formula.UnaryOp (_, p, _) -> bound_of_formula p
  | Formula.BinaryOp (_, p1, p2, _) -> bound_of_formula p1 @ bound_of_formula p2
  | Formula.Bind (_, senv, p, _) -> senv @ bound_of_formula p
  | Formula.LetRec (_, p, _) -> bound_of_formula p
  | Formula.LetFormula (_, _, def, p, _) -> bound_of_term def @ bound_of_formula p

and bound_of_term t =
  match t with
  | Term.Var _ -> []
  | Term.FunApp (T_bool.Formula phi, [], _) -> bound_of_formula phi
  | Term.FunApp (_, ts, _) -> List.concat_map ts ~f:bound_of_term
  | Term.LetTerm (_, _, def, body, _) -> bound_of_term def @ bound_of_term body

let binds_var phi x =
  List.exists (bound_of_formula phi) ~f:(fun (y, _) -> Ident.tvar_equal x y)

let binds_sort phi pred = List.exists (bound_of_formula phi) ~f:(fun (_, s) -> pred s)
let is_dt name = function
  | T_dt.SDT dt -> String.(Datatype.name_of dt = name)
  | _ -> false

let is_seq = function T_seq.SSeq _ -> true | _ -> false
let iv name = Ident.Tvar name
let int_var name = Term.mk_var (iv name) T_int.SInt
let int n = T_int.from_int n

(* datatypes, built by hand: a pair of integers, a pair of a pair and an
   integer, a pair of an integer array and an integer (the tuple a Rust slice
   becomes), a pair of an integer sequence and an integer, and a two-constructor
   type *)
let mk_single name cons sels =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons cons
       ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt)))

let pair_dt = mk_single "P2" "p2" [ ("p2.0", T_int.SInt); ("p2.1", T_int.SInt) ]
let pair_sort = T_dt.SDT pair_dt

let nest_dt =
  mk_single "N2" "n2" [ ("n2.0", pair_sort); ("n2.1", T_int.SInt) ]

let nest_sort = T_dt.SDT nest_dt
let arr_ii = T_array.mk_array_sort T_int.SInt T_int.SInt

let slice_dt =
  mk_single "Sl" "sl" [ ("sl.0", arr_ii); ("sl.1", T_int.SInt) ]

let slice_sort = T_dt.SDT slice_dt
let seq_i = T_seq.SSeq T_int.SInt

let sp_dt = mk_single "Sp" "sp" [ ("sp.0", seq_i); ("sp.1", T_int.SInt) ]
let sp_sort = T_dt.SDT sp_dt

let result_dt =
  let dt = Datatype.make "Res" [ Datatype.mk_dt "Res" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc =
    Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ]
  in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let result_sort = T_dt.SDT result_dt
let sel dt name t = T_dt.mk_sel dt name t
let select a i = T_array.mk_select T_int.SInt T_int.SInt a i
let bvar name sort = Term.mk_var (iv name) sort

let field_scope_checks () =
  let scope = "#single_field_collision_" in
  let occupied = iv (scope ^ "0") in
  let scalar = Term.mk_var occupied T_int.SInt in
  let d = iv "scope_single_datatype" in
  let dt = mk_single "ScopeField" "scope_field" ["scope_field.value", T_int.SInt] in
  let sort = T_dt.SDT dt in
  let value = Term.mk_var d sort in
  let body = Formula.neq (T_dt.mk_sel dt "scope_field.value" value) scalar in
  let split senv body =
    Ident.with_replayed_fresh_names ~scope (fun () ->
      Evaluator.split_single_cons_binders (ref false) senv body 0)
  in
  let senv, repaired = split [d, sort; occupied, T_int.SInt] body in
  let witness = Map.Poly.of_alist_exn
      [d, T_dt.mk_cons dt "scope_field" [int 1]; occupied, int 0] in
  check "datatype field: original has an independent witness"
    (Poly.equal (valid (Formula.subst witness body)) `Valid);
  check "datatype field: captured mutation is false"
    (Poly.equal
       (valid (Formula.mk_neg (Formula.exists [occupied, T_int.SInt]
          (Formula.neq scalar scalar)))) `Valid);
  check "datatype field: repaired existential stays true"
    (Poly.equal (valid (Formula.exists senv repaired)) `Valid);
  check "datatype field: generated and retained names are distinct"
    (Int.equal (Set.length (Set.Poly.of_list (List.map senv ~f:fst)))
       (List.length senv));
  check "datatype field: original scalar remains independent"
    (Set.mem (Formula.fvs_of repaired) occupied);
  let other = iv "scope_single_independent" in
  let clean_body = Formula.subst
      (Map.Poly.singleton occupied (Term.mk_var other T_int.SInt)) body in
  let clean_senv, clean = split [d, sort; other, T_int.SInt] clean_body in
  check "datatype field: ordinary first draw retained"
    (List.exists clean_senv ~f:(fun (x, _) -> Ident.tvar_equal x occupied));
  check "datatype field: ordinary split stays true"
    (Poly.equal (valid (Formula.exists clean_senv clean)) `Valid)

let array_scope_checks () =
  let scope = "#pointwise_index_collision_" in
  let free = iv (scope ^ "0") in
  let value = Term.mk_var free T_int.SInt in
  let arr_name = iv "scope_pointwise_array" in
  let arr = Term.mk_var arr_name arr_ii in
  let index = iv "scope_pointwise_index" in
  let it = Term.mk_var index T_int.SInt in
  let literal v =
    Formula.mk_forall [index, T_int.SInt]
      (Formula.or_of [Formula.neq it (int 0); Formula.eq (select arr it) v])
  in
  let witness v =
    Ident.with_replayed_fresh_names ~scope (fun () ->
      Evaluator.array_pointwise_of_literal ~outer:Set.Poly.empty arr_name arr_ii
        (literal v))
  in
  let at_zero term = Evaluator.simplify_term (select term (int 0)) in
  (match witness value with
  | None -> check "pointwise index: rule admits finite definition" false
  | Some (_, term) ->
      check "pointwise index: free value is not captured"
        (Poly.equal (valid (Formula.eq (at_zero term) value)) `Valid);
      check "pointwise index: explicit value one is preserved"
        (Poly.equal (valid (Formula.subst (Map.Poly.singleton free (int 1))
           (Formula.eq (at_zero term) (int 1)))) `Valid);
      check "pointwise index: fresh binder skips occupied first draw"
        (match term with
        | Term.FunApp (T_array.ALambda ((j, _), _), _, _) ->
            not (Ident.tvar_equal j free)
        | _ -> false));
  let mutant = T_array.mk_lambda (free, T_int.SInt) T_int.SInt
      (T_bool.ifte (Formula.eq value (int 0)) value (select arr value)) in
  check "pointwise index: captured mutant changes the value"
    (Poly.equal (valid (Formula.eq (at_zero mutant) value)) `Invalid);
  (match witness (int 7) with
  | None -> check "pointwise index: ordinary definition admitted" false
  | Some (_, term) ->
      check "pointwise index: ordinary first draw retained"
        (match term with
        | Term.FunApp (T_array.ALambda ((j, _), _), _, _) -> Ident.tvar_equal j free
        | _ -> false);
      check "pointwise index: ordinary value preserved"
        (Poly.equal (valid (Formula.eq (at_zero term) (int 7))) `Valid))

(* [Evaluator.rejoin_single_cons_fields_in]: a group of free variables that
   occurs only as [c(y1 .. yn)], [c] the one constructor of its datatype, is
   folded into one fresh variable [z] of the datatype.  Equivalence under the
   universal (and existential) closure is checked by two quantifier-free
   validities, which Z3 decides: [phi <=> phi'[z := c(ys)]] (every [z] is some
   [c(ys)]) and [phi' <=> phi[yi := sel_i z]] ([c] is injective and
   [c(sel_1 z .. sel_n z) = z]).  Together they say the two closures agree.
   The side conditions are pinned by inputs the fold must leave physically
   untouched. *)
let rejoin_checks () =
  let fold phi =
    let senv = Map.Poly.of_alist_reduce ~f:(fun s _ -> s)
        (Set.to_list (Formula.term_sort_env_of phi)) in
    let senv', phi', n = Evaluator.rejoin_single_cons_fields_in senv phi in
    let added = Map.Poly.filter_keys senv' ~f:(fun x -> not (Map.Poly.mem senv x)) in
    (senv, senv', phi', n, Map.Poly.to_alist added)
  in
  let a = int_var "ra" and b = int_var "rb" and c = int_var "rc" in
  let w = bvar "rw" pair_sort and u = bvar "ru" nest_sort in
  let pab = T_dt.mk_cons pair_dt "p2" [ a; b ] in
  let fires name ~ys ~dt ~cons ~sels phi =
    let _, senv', phi', n, added = fold phi in
    check (name ^ ": folds one group") (n = 1);
    match added with
    | [ (z, srt) ] ->
        check (name ^ ": fresh variable has the datatype sort")
          (String.equal (Term.str_of_sort srt) (Term.str_of_sort (T_dt.SDT dt)));
        check (name ^ ": the fields leave the formula and its environment")
          (List.for_all ys ~f:(fun y ->
               (not (Set.mem (Formula.tvs_of phi') y))
               && not (Map.Poly.mem senv' y)));
        let zt = Term.mk_var z srt in
        let back =
          Formula.subst
            (Map.Poly.singleton z
               (T_dt.mk_cons dt cons (List.map ys ~f:(fun y -> Term.mk_var y T_int.SInt))))
            phi'
        in
        let forth =
          Formula.subst
            (Map.Poly.of_alist_exn
               (List.zip_exn ys (List.map sels ~f:(fun s -> sel dt s zt))))
            phi
        in
        equivalent (name ^ ": phi <=> folded[z := c(ys)]") phi back;
        equivalent (name ^ ": folded <=> phi[ys := sel z]") phi' forth
    | _ -> check (name ^ ": exactly one fresh variable") false
  in
  let untouched name phi =
    let senv, senv', phi', n, _ = fold phi in
    check (name ^ ": left untouched")
      (n = 0 && phys_equal phi phi' && phys_equal senv senv')
  in
  (* the shape left by predicate elimination: an equation against a bound
     tuple, plus a selector read of the tuple *)
  fires "rejoin, equation" ~ys:[ iv "ra"; iv "rb" ] ~dt:pair_dt ~cons:"p2"
    ~sels:[ "p2.0"; "p2.1" ]
    (Formula.or_of
       [ Formula.neq w pab; Formula.gt (sel pair_dt "p2.0" w) (int 0);
         Formula.gt c (int 0) ]);
  (* the same group twice: one fresh variable for both *)
  fires "rejoin, repeated group" ~ys:[ iv "ra"; iv "rb" ] ~dt:pair_dt
    ~cons:"p2" ~sels:[ "p2.0"; "p2.1" ]
    (Formula.or_of
       [ Formula.neq w pab;
         Formula.eq (sel pair_dt "p2.1" pab) (sel pair_dt "p2.0" w) ]);
  (* nested: the inner group folds, the outer application is not a group *)
  fires "rejoin, nested" ~ys:[ iv "ra"; iv "rb" ] ~dt:pair_dt ~cons:"p2"
    ~sels:[ "p2.0"; "p2.1" ]
    (Formula.or_of
       [ Formula.neq u (T_dt.mk_cons nest_dt "n2" [ pab; c ]);
         Formula.geq (sel nest_dt "n2.1" u) (int 0) ]);
  (* a binder that shadows a field name is renamed apart, not folded *)
  fires "rejoin, shadowing binder" ~ys:[ iv "ra"; iv "rb" ] ~dt:pair_dt
    ~cons:"p2" ~sels:[ "p2.0"; "p2.1" ]
    (Formula.or_of
       [ Formula.neq w pab;
         Formula.mk_exists [ (iv "ra", T_int.SInt) ]
           (Formula.and_of [ Formula.gt a c; Formula.lt a (int 5) ]) ]);
  untouched "rejoin, a field also occurs alone"
    (Formula.or_of [ Formula.neq w pab; Formula.gt a (int 0) ]);
  untouched "rejoin, repeated field"
    (Formula.neq w (T_dt.mk_cons pair_dt "p2" [ a; a ]));
  untouched "rejoin, non-variable argument"
    (Formula.neq w (T_dt.mk_cons pair_dt "p2" [ a; int 1 ]));
  untouched "rejoin, two-constructor datatype"
    (Formula.neq (bvar "rr" result_sort) (T_dt.mk_cons result_dt "Ok" [ a ]));
  untouched "rejoin, bound fields"
    (Formula.mk_forall [ (iv "ra", T_int.SInt); (iv "rb", T_int.SInt) ]
       (Formula.neq w pab))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--field-scope-only") then (
    field_scope_checks ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--rejoin-only") then (
    rejoin_checks ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad = 0 then 0 else 1));
  array_scope_checks ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--array-scope-only") then (
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad = 0 then 0 else 1));
  field_scope_checks ();
  rejoin_checks ();
  let y = int_var "y" in
  let x = int_var "x" in

  (* 1: one-point under an existential, equation written x = t *)
  let phi =
    Formula.mk_exists
      [ (iv "x", T_int.SInt) ]
      (Formula.and_of [ Formula.eq x (T_int.mk_add y (int 1)); Formula.gt x (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "exists, x = t" phi phi';
  check "exists, x = t: x eliminated" (not (binds_var phi' (iv "x")));

  (* 2: one-point under a universal, written not (x = t) *)
  let phi =
    Formula.mk_forall
      [ (iv "x", T_int.SInt) ]
      (Formula.or_of
         [ Formula.mk_neg (Formula.eq x y); Formula.gt x (int 3) ])
  in
  let phi' = rewrite phi in
  equivalent "forall, not (x = t)" phi phi';
  check "forall, not (x = t): x eliminated" (not (binds_var phi' (iv "x")));

  (* 3: equation on the right, t = x, and a disequality under a universal *)
  let phi =
    Formula.mk_exists
      [ (iv "x", T_int.SInt) ]
      (Formula.and_of [ Formula.eq y x; Formula.gt x (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "exists, t = x" phi phi';
  check "exists, t = x: x eliminated" (not (binds_var phi' (iv "x")));
  let phi =
    Formula.mk_forall
      [ (iv "x", T_int.SInt) ]
      (Formula.or_of [ Formula.neq y x; Formula.gt x (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "forall, t <> x" phi phi';
  check "forall, t <> x: x eliminated" (not (binds_var phi' (iv "x")));

  (* 4: a linear equation solved for x (0 = 1 - x), and the premise of an
     implication under a universal *)
  let phi =
    Formula.mk_exists
      [ (iv "x", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq (int 0) (T_int.mk_sub (int 1) x); Formula.gt x y ])
  in
  let phi' = rewrite phi in
  equivalent "exists, 0 = 1 - x" phi phi';
  check "exists, 0 = 1 - x: x eliminated" (not (binds_var phi' (iv "x")));
  let phi =
    Formula.mk_forall
      [ (iv "x", T_int.SInt) ]
      (Formula.mk_imply
         (Formula.and_of [ Formula.eq x y; Formula.gt y (int 0) ])
         (Formula.gt x (int 0)))
  in
  let phi' = rewrite phi in
  equivalent "forall, implication premise" phi phi';
  check "forall, implication premise: x eliminated"
    (not (binds_var phi' (iv "x")));

  (* 5: x occurs in its defining term -- must NOT fire *)
  let phi =
    Formula.mk_exists
      [ (iv "x", T_int.SInt) ]
      (Formula.and_of [ Formula.eq x (T_int.mk_add x y); Formula.gt x (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "occurs check" phi phi';
  check "occurs check: x kept" (binds_var phi' (iv "x"));

  (* 6: an equality under a universal defines nothing -- must NOT fire *)
  let phi =
    Formula.mk_forall
      [ (iv "x", T_int.SInt) ]
      (Formula.or_of [ Formula.eq x y; Formula.gt x (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "forall, x = t is not a definition" phi phi';
  check "forall, x = t is not a definition: x kept" (binds_var phi' (iv "x"));

  (* 7: a tuple split followed by projection folding and a one-point step *)
  let p = bvar "p" pair_sort in
  let phi =
    Formula.mk_exists
      [ (iv "p", pair_sort) ]
      (Formula.and_of
         [
           Formula.eq (int 0) (sel pair_dt "p2.1" p);
           Formula.gt (sel pair_dt "p2.0" p) y;
         ])
  in
  let phi' = rewrite phi in
  let var (v, srt) = Term.mk_var v srt in
  equivalent "tuple split" phi phi' ~witness:(function
    | [ a ] -> [ (iv "p", T_dt.mk_cons pair_dt "p2" [ var a; int 0 ]) ]
    | _ -> []);
  check "tuple split: no pair binder left" (not (binds_sort phi' (is_dt "P2")));
  check "tuple split: one integer binder left"
    (List.length (bound_of_formula phi') = 1);

  (* 8: a nested tuple *)
  let q = bvar "q" nest_sort in
  let phi =
    Formula.mk_exists
      [ (iv "q", nest_sort) ]
      (Formula.and_of
         [
           Formula.eq (sel pair_dt "p2.1" (sel nest_dt "n2.0" q)) (int 3);
           Formula.gt (sel nest_dt "n2.1" q) (sel pair_dt "p2.0" (sel nest_dt "n2.0" q));
           Formula.gt y (sel nest_dt "n2.1" q);
         ])
  in
  let phi' = rewrite phi in
  equivalent "nested tuple" phi phi' ~witness:(function
    | [ u; w ] ->
        [
          ( iv "q",
            T_dt.mk_cons nest_dt "n2"
              [ T_dt.mk_cons pair_dt "p2" [ var u; int 3 ]; var w ] );
        ]
    | _ -> []);
  check "nested tuple: no tuple binder left"
    (not (binds_sort phi' (fun s -> is_dt "N2" s || is_dt "P2" s)));

  (* 9: a two-constructor datatype must NOT be split *)
  let r = bvar "r" result_sort in
  let phi =
    Formula.mk_exists
      [ (iv "r", result_sort) ]
      (Formula.and_of
         [
           Formula.mk_atom (T_dt.mk_is_cons result_dt "Ok" r);
           Formula.gt (sel result_dt "Ok.0" r) y;
         ])
  in
  let phi' = rewrite phi in
  equivalent "two constructors" phi phi';
  check "two constructors: binder kept" (binds_sort phi' (is_dt "Res"));

  (* 10: a quantifier inside an embedded formula is left alone, while the
     spine quantifier around it still fires *)
  let z = int_var "z" in
  let inner =
    Formula.mk_exists
      [ (iv "x", T_int.SInt) ]
      (Formula.and_of [ Formula.eq x z; Formula.gt x (int 0) ])
  in
  let embedded = Formula.eq (T_bool.of_formula inner) (T_bool.mk_true ()) in
  let phi' = rewrite embedded in
  check "embedded formula alone: untouched" (phys_equal phi' embedded);
  let phi =
    Formula.mk_forall
      [ (iv "z", T_int.SInt) ]
      (Formula.or_of [ Formula.neq z (int 3); embedded ])
  in
  let phi' = rewrite phi in
  equivalent "embedded formula under a spine binder" phi phi';
  check "embedded formula under a spine binder: z eliminated"
    (not (binds_var phi' (iv "z")));
  check "embedded formula under a spine binder: inner x kept"
    (binds_var phi' (iv "x"));

  (* 11: the residual-constraint shape of a Creusot slice query: a tuple of an
     array and an integer, read only through its projections, one of them
     fixed by [0 = 1 - proj1 t], the other defining a one-point variable *)
  let arr name = bvar name arr_ii in
  let arrb name =
    bvar name (T_array.mk_array_sort T_int.SInt T_bool.SBool)
  in
  let d = arrb "D" and b = arrb "B" and c = arrb "C" in
  let a3 =
    bvar "A"
      (T_array.mk_array_sort T_int.SInt
         (T_array.mk_array_sort slice_sort
            (T_array.mk_array_sort T_int.SInt T_bool.SBool)))
  in
  let e = int_var "E" and g = int_var "G" and h = int_var "H" in
  let selb a i = T_array.mk_select T_int.SInt T_bool.SBool a i in
  let a_at t j =
    selb
      (T_array.mk_select slice_sort
         (T_array.mk_array_sort T_int.SInt T_bool.SBool)
         (T_array.mk_select T_int.SInt
            (T_array.mk_array_sort slice_sort
               (T_array.mk_array_sort T_int.SInt T_bool.SBool))
            a3 g)
         t)
      j
  in
  let is_true t = Formula.eq t (T_bool.mk_true ()) in
  let is_false t = Formula.eq t (T_bool.mk_false ()) in
  let t1 = bvar "t1" slice_sort and t2 = bvar "t2" slice_sort in
  let t3 = bvar "t3" slice_sort in
  let y1 = int_var "y1" and x1 = int_var "x1" and z1 = int_var "z1" in
  let _ = arr in
  let c1 =
    Formula.or_of
      [
        is_false (selb d e);
        is_false (selb d g);
        is_true (selb b h);
        Formula.mk_exists
          [ (iv "y1", T_int.SInt); (iv "x1", T_int.SInt); (iv "t1", slice_sort) ]
          (Formula.and_of
             [
               is_false (selb c y1);
               is_true (a_at t1 x1);
               Formula.eq y1 (select (sel slice_dt "sl.0" t1) (int 0));
               Formula.eq (int 0) (T_int.mk_sub (int 1) (sel slice_dt "sl.1" t1));
             ]);
        Formula.mk_exists
          [ (iv "t2", slice_sort) ]
          (Formula.and_of
             [
               Formula.eq (int 0) (sel slice_dt "sl.1" t2);
               is_false (a_at t2 g);
             ]);
        Formula.mk_exists
          [ (iv "z1", T_int.SInt); (iv "t3", slice_sort) ]
          (Formula.and_of
             [
               Formula.eq (int 0) (T_int.mk_sub (int 1) (sel slice_dt "sl.1" t3));
               is_false (a_at t3 e);
               Formula.eq z1 (select (sel slice_dt "sl.0" t3) (int 0));
               Formula.eq h z1;
             ]);
      ]
  in
  let c1' = rewrite c1 in
  equivalent "slice constraint" c1 c1';
  check "slice constraint: no tuple binder left"
    (not (binds_sort c1' (is_dt "Sl")));
  check "slice constraint: one-point variables gone"
    (not
       (List.exists [ "y1"; "z1" ] ~f:(fun n -> binds_var c1' (iv n))));
  check "slice constraint: only array and index binders left"
    (List.for_all (bound_of_formula c1') ~f:(fun (_, s) ->
         Stdlib.(s = arr_ii || s = T_int.SInt)));
  ignore (t1, t2, t3, x1);

  (* 12: a sequence-sorted one-point variable *)
  let s = bvar "s" seq_i in
  let phi =
    Formula.mk_exists
      [ (iv "s", seq_i) ]
      (Formula.and_of
         [
           Formula.eq s (T_seq.mk_unit T_int.SInt y);
           Formula.gt (T_seq.mk_len T_int.SInt s) (int 0);
         ])
  in
  let phi' = rewrite phi in
  equivalent "sequence one-point" phi phi';
  check "sequence one-point: s eliminated" (not (binds_var phi' (iv "s")));

  (* 13: a tuple containing a sequence, whose length is then fixed *)
  let sp = bvar "sp" sp_sort in
  let phi =
    Formula.mk_exists
      [ (iv "sp", sp_sort) ]
      (Formula.and_of
         [
           Formula.eq (T_seq.mk_len T_int.SInt (sel sp_dt "sp.0" sp)) (int 1);
           Formula.eq (sel sp_dt "sp.1" sp)
             (T_seq.mk_nth T_int.SInt (sel sp_dt "sp.0" sp) (int 0));
           Formula.gt (sel sp_dt "sp.1" sp) y;
         ])
  in
  let phi' = rewrite phi in
  equivalent "tuple with a sequence" phi phi' ~witness:(function
    | [ e ] ->
        [
          ( iv "sp",
            T_dt.mk_cons sp_dt "sp"
              [ T_seq.mk_unit T_int.SInt (var e); var e ] );
        ]
    | _ -> []);
  check "tuple with a sequence: no tuple or sequence binder left"
    (not (binds_sort phi' (fun srt -> is_dt "Sp" srt || is_seq srt)));

  (* 14: a sequence of fixed length two, and one of a symbolic length that must
     NOT be split *)
  let phi =
    Formula.mk_exists
      [ (iv "s", seq_i) ]
      (Formula.and_of
         [
           Formula.eq (int 0) (T_int.mk_sub (int 2) (T_seq.mk_len T_int.SInt s));
           Formula.gt
             (T_seq.mk_nth T_int.SInt s (int 0))
             (T_seq.mk_nth T_int.SInt s (int 1));
         ])
  in
  let phi' = rewrite phi in
  equivalent "sequence of length two" phi phi';
  check "sequence of length two: no sequence binder left"
    (not (binds_sort phi' is_seq));
  let phi =
    Formula.mk_exists
      [ (iv "s", seq_i) ]
      (Formula.and_of
         [
           Formula.eq (T_seq.mk_len T_int.SInt s) y;
           Formula.gt (T_seq.mk_nth T_int.SInt s (int 0)) (int 0);
         ])
  in
  let phi' = rewrite phi in
  equivalent "sequence of symbolic length" phi phi';
  check "sequence of symbolic length: s kept" (binds_var phi' (iv "s"));

  (* the array-read rules, switched on by [onepoint_array_reads]: a read of a
     bound array fixed by a literal, and a range of reads fixed pointwise *)
  Evaluator.onepoint_array_reads := true;
  let s = bvar "s" arr_ii and s1 = bvar "s1" arr_ii and s2 = bvar "s2" arr_ii in
  let n = int_var "n" and i = bvar "i" T_int.SInt in
  let binds_forall phi =
    let rec go = function
      | Formula.Bind (Formula.Forall, _, _, _) -> true
      | Formula.Bind (_, _, p, _) | Formula.UnaryOp (_, p, _) -> go p
      | Formula.BinaryOp (_, p, q, _) -> go p || go q
      | _ -> false
    in
    go phi
  in
  let mentions_eq_read phi a k =
    Set.exists (Formula.atoms_of phi |> fst) ~f:(function
      | Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _) ->
          Stdlib.(t1 = select a k || t2 = select a k)
      | _ -> false)
  in
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.and_of
         [ Formula.eq y (select s (int 0)); Formula.gt (select s (int 1)) y ])
  in
  let phi' = rewrite phi in
  equivalent "array read fixed" phi phi';
  check "array read fixed: the literal is gone"
    (not (mentions_eq_read phi' s (int 0)));
  check "array read fixed: s kept" (binds_var phi' (iv "s"));
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.and_of
         [ Formula.eq (select s y) (select s (int 0)); Formula.gt y (int 0) ])
  in
  let phi' = rewrite phi in
  check "array read against a read of itself: left alone"
    (Stdlib.( = ) phi phi');
  (* [s1] is [s2] shifted by one with [y] in front, over [0, n): the
     prepend a sequence law's witness states *)
  let range =
    Formula.or_of [ Formula.lt i (int 0); Formula.geq i n ]
  in
  let phi =
    Formula.mk_exists
      [ (iv "s1", arr_ii); (iv "s2", arr_ii) ]
      (Formula.and_of
         [
           Formula.eq y (select s1 (int 0));
           Formula.mk_forall
             [ (iv "i", T_int.SInt) ]
             (Formula.or_of
                [ range; Formula.eq (select s1 (T_int.mk_add i (int 1))) (select s2 i) ]);
           Formula.gt (select s1 (int 3)) (select s2 (int 2));
         ])
  in
  let phi' = rewrite phi in
  printf "     prepend in:  %s\n     prepend out: %s\n" (Formula.str_of phi)
    (Formula.str_of phi');
  equivalent "prepend under an existential" phi phi';
  check "prepend under an existential: pointwise literal gone"
    (not (binds_forall phi'));
  check "prepend under an existential: the shifted array is the one defined"
    (not (mentions_eq_read phi' s1 (int 0)));
  let phi =
    Formula.mk_forall
      [ (iv "s1", arr_ii); (iv "s2", arr_ii) ]
      (Formula.mk_imply
         (Formula.and_of
            [
              Formula.eq y (select s1 (int 0));
              Formula.mk_forall
                [ (iv "i", T_int.SInt) ]
                (Formula.or_of
                   [ range; Formula.eq (select s1 (T_int.mk_add i (int 1))) (select s2 i) ]);
            ])
         (Formula.gt (select s1 (int 3)) (select s2 (int 2))))
  in
  let phi' = rewrite phi in
  printf "     dual in:  %s\n     dual out: %s\n" (Formula.str_of phi)
    (Formula.str_of phi');
  equivalent "prepend under a universal" phi phi';
  check "prepend under a universal: pointwise premise gone"
    (not (binds_forall (match phi' with Formula.Bind (_, _, b, _) -> b | p -> p)));
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "i", T_int.SInt) ]
         (Formula.or_of
            [ range; Formula.eq (select s (T_int.mk_add i (int 1))) (select s i) ]))
  in
  let phi' = rewrite phi in
  check "pointwise over itself: left alone" (Stdlib.( = ) phi phi');
  (* an unbounded pointwise definition is left alone: the axioms of the array
     theory also have models whose arrays differ from a constant function at
     finitely many indices only, and there no array reads [i] at every [i],
     so [exists s. forall i. s[i] = i] is false while the rewrite would make
     it [true] (the equivalence check below asks over the full function
     space only, where both are true, so it cannot see this) *)
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "i", T_int.SInt) ]
         (Formula.eq (select s i) i))
  in
  let phi' = rewrite phi in
  check "identity array, unbounded: left alone" (Stdlib.( = ) phi phi');
  (* bounded below only: still infinitely many indices defined *)
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "i", T_int.SInt) ]
         (Formula.or_of [ Formula.lt i (int 0); Formula.eq (select s i) i ]))
  in
  let phi' = rewrite phi in
  check "pointwise bounded on one side: left alone" (Stdlib.( = ) phi phi');
  (* bounded on both sides, by a symbolic end: still rewritten *)
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.and_of
         [
           Formula.mk_forall
             [ (iv "i", T_int.SInt) ]
             (Formula.or_of [ range; Formula.eq (select s i) (T_int.mk_add i y) ]);
           Formula.gt (select s (int 2)) y;
         ])
  in
  let phi' = rewrite phi in
  equivalent "pointwise over a bounded range" phi phi';
  check "pointwise over a bounded range: pointwise literal gone"
    (not (binds_forall phi'));
  Evaluator.onepoint_array_reads := false;

  (* the contextual [ite] rule, switched on by [contextual_ite]: an [ite]
     whose guard the surrounding formula entails (or refutes) is replaced by
     the branch it selects, and a binder left without an occurrence is
     dropped *)
  Evaluator.contextual_ite := true;
  let k = bvar "k" T_int.SInt and n = int_var "n" and z = int_var "z" in
  let has_ite phi = Evaluator.ctx_formula_has_ite phi in
  let ite g a b = T_bool.ifte g a b in
  let in_range = Formula.and_of [ Formula.geq k (int 0); Formula.lt k n ] in
  let outside = [ Formula.lt k (int 0); Formula.geq k n ] in
  (* the shape the array-read one-point rule leaves: a Bool [ite] read *)
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "k", T_int.SInt) ]
         (Formula.or_of
            (outside
            @ [
                Formula.eq (T_bool.mk_true ())
                  (ite in_range
                     (T_bool.of_formula (Formula.eq (select (bvar "a" arr_ii) k) (T_int.mk_add x k)))
                     (T_bool.of_formula (Formula.eq (select (bvar "a" arr_ii) k) (select s k))));
              ])))
  in
  let phi' = rewrite phi in
  printf "     ctx ite in:  %s\n     ctx ite out: %s\n" (Formula.str_of phi)
    (Formula.str_of phi');
  equivalent "contextual ite, Bool branches" phi phi';
  check "contextual ite, Bool branches: s dropped" (not (binds_var phi' (iv "s")));
  check "contextual ite, Bool branches: no ite left" (not (has_ite phi'));
  (* the guard written with strict comparisons the context states as
     non-strict ones, and an integer [ite] *)
  let phi =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "k", T_int.SInt) ]
         (Formula.or_of
            [
              Formula.leq (int 0) (T_int.mk_sub (int (-1)) k);
              Formula.leq (int 0) (T_int.mk_sub k n);
              Formula.eq (select (bvar "a" arr_ii) k)
                (ite
                   (Formula.and_of
                      [ Formula.gt (int 0) (T_int.mk_sub (int (-1)) k);
                        Formula.gt (int 0) (T_int.mk_sub k n) ])
                   (T_int.mk_add x k) (select s k));
            ]))
  in
  let phi' = rewrite phi in
  equivalent "contextual ite, integer branches" phi phi';
  check "contextual ite, integer branches: s dropped"
    (not (binds_var phi' (iv "s")));
  (* only one side of the range is excluded: the ite and s must stay *)
  let phi_keep =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "k", T_int.SInt) ]
         (Formula.or_of
            [
              Formula.lt k (int 0);
              Formula.eq (select (bvar "a" arr_ii) k)
                (ite in_range (T_int.mk_add x k) (select s k));
            ]))
  in
  let phi' = rewrite phi_keep in
  equivalent "contextual ite, guard not entailed" phi_keep phi';
  check "contextual ite, guard not entailed: s kept" (binds_var phi' (iv "s"));
  check "contextual ite, guard not entailed: ite kept" (has_ite phi');
  (* a sibling conjunct refuting the guard selects the else branch *)
  let phi =
    Formula.and_of
      [ Formula.leq x (int 0); Formula.eq y (ite (Formula.gt x (int 0)) (int 1) z) ]
  in
  let phi' = rewrite phi in
  equivalent "contextual ite, conjunct refutes guard" phi phi';
  check "contextual ite, conjunct refutes guard: no ite left" (not (has_ite phi'));
  (* an equation and a disequation of one form: [x <= n /\ x != n] gives
     [x < n] *)
  let phi =
    Formula.and_of
      [
        Formula.leq x n;
        Formula.mk_neg (Formula.eq x n);
        Formula.eq y (ite (Formula.lt x n) (int 1) z);
      ]
  in
  let phi' = rewrite phi in
  equivalent "contextual ite, inequation and disequation" phi phi';
  check "contextual ite, inequation and disequation: no ite left"
    (not (has_ite phi'));
  (* nested: the else branch of [ite (x = 0) ..] decides [ite (x != 0) ..];
     an implication's premise decides its conclusion's ite *)
  let phi =
    Formula.mk_imply (Formula.geq x (int 1))
      (Formula.eq y
         (ite (Formula.eq x (int 0)) (int 5)
            (ite (Formula.mk_neg (Formula.eq x (int 0))) (int 6) z)))
  in
  let phi' = rewrite phi in
  equivalent "contextual ite, nested and under an implication" phi phi';
  check "contextual ite, nested and under an implication: no ite left"
    (not (has_ite phi'));
  (* a context literal about a variable a binder rebinds says nothing inside *)
  let phi_shadow =
    Formula.and_of
      [
        Formula.geq x (int 1);
        Formula.mk_exists
          [ (iv "x", T_int.SInt) ]
          (Formula.eq y (ite (Formula.gt x (int 0)) (int 1) (int 2)));
      ]
  in
  let phi' = rewrite phi_shadow in
  equivalent "contextual ite, shadowed context" phi_shadow phi';
  check "contextual ite, shadowed context: ite kept" (has_ite phi');
  (* two conjuncts that both carry an ite do not justify each other *)
  let phi =
    Formula.and_of
      [
        Formula.eq y (ite (Formula.gt x (int 0)) (int 1) (int 2));
        Formula.eq z (ite (Formula.eq y (int 1)) (int 3) (int 4));
      ]
  in
  let phi' = rewrite phi in
  equivalent "contextual ite, two ite conjuncts" phi phi';
  check "contextual ite, two ite conjuncts: left alone" (Stdlib.( = ) phi phi');
  (* mutation check: a rewrite that takes the then branch without the
     context's licence must be reported NOT equivalent, so the checks above
     can fail *)
  let wrong =
    Formula.mk_exists
      [ (iv "s", arr_ii) ]
      (Formula.mk_forall
         [ (iv "k", T_int.SInt) ]
         (Formula.or_of
            [
              Formula.lt k (int 0);
              Formula.eq (select (bvar "a" arr_ii) k) (T_int.mk_add x k);
            ]))
  in
  check "contextual ite, mutation detected"
    (match equivalence phi_keep wrong with `Invalid -> true | _ -> false);
  Evaluator.contextual_ite := false;
  let phi' = rewrite phi_keep in
  check "contextual ite off: left alone"
    (binds_var phi' (iv "s") && has_ite phi');

  (* surjective pairing, switched on by [surjective_pairing]: an equation of
     a term that is no constructor application with a constructor
     application of a single-constructor type is split into its fields, and
     the one-point rule then removes the bound fields *)
  Evaluator.surjective_pairing := true;
  let q = bvar "q" pair_sort and nn = bvar "nn" nest_sort in
  let v1 = int_var "v1" and v2 = int_var "v2" in
  let p2 a b = T_dt.mk_cons pair_dt "p2" [ a; b ] in
  let fields_of u =
    [ (iv "v1", sel pair_dt "p2.0" u); (iv "v2", sel pair_dt "p2.1" u) ]
  in
  let phi =
    Formula.mk_exists
      [ (iv "v1", T_int.SInt); (iv "v2", T_int.SInt) ]
      (Formula.and_of [ Formula.eq q (p2 v1 v2); Formula.gt v1 v2 ])
  in
  let phi' = rewrite phi in
  printf "     pairing in:  %s\n     pairing out: %s\n" (Formula.str_of phi)
    (Formula.str_of phi');
  equivalent "pairing, free variable" phi phi' ~witness:(fun _ -> fields_of q);
  check "pairing, free variable: v1, v2 eliminated"
    (not (binds_var phi' (iv "v1") || binds_var phi' (iv "v2")));
  (* the projection the Thrust piece has: a field of a nested pair *)
  let u = sel nest_dt "n2.0" nn in
  let phi =
    Formula.mk_exists
      [ (iv "v1", T_int.SInt); (iv "v2", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq u (p2 v1 v2); Formula.eq (T_int.mk_add v1 v2) y ])
  in
  let phi' = rewrite phi in
  equivalent "pairing, projection" phi phi' ~witness:(fun _ -> fields_of u);
  check "pairing, projection: v1, v2 eliminated"
    (not (binds_var phi' (iv "v1") || binds_var phi' (iv "v2")));
  (* one field bound, the other a term: the term's field stays an equation *)
  let phi =
    Formula.mk_exists
      [ (iv "v1", T_int.SInt) ]
      (Formula.and_of [ Formula.eq (p2 v1 (int 3)) q; Formula.gt v1 y ])
  in
  let phi' = rewrite phi in
  equivalent "pairing, one field bound" phi phi' ~witness:(fun _ ->
      [ (iv "v1", sel pair_dt "p2.0" q) ]);
  check "pairing, one field bound: v1 eliminated" (not (binds_var phi' (iv "v1")));
  (* under a universal, as a negated premise *)
  let phi =
    Formula.mk_forall
      [ (iv "v1", T_int.SInt); (iv "v2", T_int.SInt) ]
      (Formula.mk_imply (Formula.eq q (p2 v1 v2)) (Formula.gt v1 (int 0)))
  in
  let phi' = rewrite phi in
  equivalent "pairing under a universal" phi phi';
  check "pairing under a universal: v1, v2 eliminated"
    (not (binds_var phi' (iv "v1") || binds_var phi' (iv "v2")));
  (* two constructors: [r = Ok(v)] also says [r] is an [Ok], so it must stay *)
  let r = bvar "r" result_sort and v = int_var "v" in
  let phi_multi =
    Formula.mk_exists
      [ (iv "v", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq r (T_dt.mk_cons result_dt "Ok" [ v ]); Formula.gt v (int 0) ])
  in
  let phi' = rewrite phi_multi in
  check "pairing, two constructors: left alone" (binds_var phi' (iv "v"));
  (* the variable occurring on the other side is not eliminated either *)
  let phi_occ =
    Formula.mk_exists
      [ (iv "v1", T_int.SInt) ]
      (Formula.and_of [ Formula.eq (p2 v1 v1) (p2 (int 1) v1) ])
  in
  let phi' = rewrite phi_occ in
  equivalent "pairing, constructor on both sides" phi_occ phi';
  (* mutation check: the substitution done for the two-constructor type is
     not equivalent, so the checks above can fail *)
  let wrong =
    Formula.gt (sel result_dt "Ok.0" r) (int 0)
  in
  check "pairing, mutation detected"
    (match equivalence phi_multi wrong with `Invalid -> true | _ -> false);
  Evaluator.surjective_pairing := false;
  let phi =
    Formula.mk_exists
      [ (iv "v1", T_int.SInt); (iv "v2", T_int.SInt) ]
      (Formula.and_of [ Formula.eq q (p2 v1 v2); Formula.gt v1 v2 ])
  in
  check "pairing off: left alone" (binds_var (rewrite phi) (iv "v1"));

  (* A Boolean alias in a defining value is a genuine self occurrence. *)
  let open Poly in
  let b = Ident.Tvar "scope_bool_point" in
  let bv = Term.mk_var b T_bool.SBool in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let not_alias = Term.mk_fsym_app (T_bool.Formula (Formula.mk_neg alias)) [] in
  let ex = Formula.mk_exists [ (b, T_bool.SBool) ] (Formula.eq bv not_alias) in
  let un = Formula.mk_forall [ (b, T_bool.SBool) ] (Formula.neq bv not_alias) in
  check "Boolean self alias: existential is false" (valid (Formula.mk_neg ex) = `Valid);
  check "Boolean self alias: universal is true" (valid un = `Valid);
  equivalent "Boolean self alias: existential onepoint" ex (rewrite ex);
  equivalent "Boolean self alias: universal onepoint" un (rewrite un);
  let shadow = Formula.mk_forall [ (b, T_bool.SBool) ]
      (Formula.mk_imply alias
         (Formula.mk_forall [ (b, T_bool.SBool) ]
            (Formula.eq (T_bool.ifte alias (int 1) (int 0)) (int 1)))) in
  check "contextual Boolean shadow: original is false"
    (valid (Formula.mk_neg shadow) = `Valid);
  equivalent "contextual Boolean shadow: context is masked" shadow
    (Evaluator.decide_contextual_ites shadow);
  let sibling = Formula.mk_binop Formula.Or alias
      (Formula.mk_binop Formula.And
         (Formula.mk_binop Formula.Or
            (Formula.neq bv (T_bool.mk_true ())) (Formula.mk_false ()))
         (Formula.eq (int 0) (int 0))) in
  check "definition sibling: original validity oracle" (valid sibling = `Valid);
  equivalent "definition sibling: Boolean alias prevents local elimination"
    sibling (Evaluator.subst_var_definitions sibling);
  check "definition sibling: old mutant is invalid" (valid alias = `Invalid);

  let scope = "#onepoint_seq_collision_" in
  let elem = Ident.Tvar (scope ^ "0") and sq = iv "scope_sequence" in
  let seqsort = T_seq.SSeq T_int.SInt in
  let sv = Term.mk_var sq seqsort in
  let body = Formula.and_of
      [ Formula.eq (T_seq.mk_len T_int.SInt sv) (int 1);
        Formula.neq (T_seq.mk_nth T_int.SInt sv (int 0))
          (Term.mk_var elem T_int.SInt) ] in
  let phi = Formula.mk_exists [ (sq, seqsort); (elem, T_int.SInt) ] body in
  let repaired = Ident.with_replayed_fresh_names ~scope (fun () -> rewrite phi) in
  equivalent "sequence split: fresh element avoids sibling binder" phi repaired;
  check "sequence split: original has explicit independent witness"
    (valid (Formula.subst
       (Map.Poly.of_alist_exn
          [sq, T_seq.mk_unit T_int.SInt (int 1); elem, int 0]) body) = `Valid);
  check "sequence split: old shared-value mutant is false"
    (valid (Formula.mk_neg
       (Formula.mk_exists [ (elem, T_int.SInt) ]
          (Formula.neq (Term.mk_var elem T_int.SInt)
             (Term.mk_var elem T_int.SInt)))) = `Valid);
  let clean_elem = iv "scope_sequence_independent" in
  let clean = Formula.mk_exists [ (sq, seqsort); (clean_elem, T_int.SInt) ]
      (Formula.subst (Map.Poly.singleton elem (Term.mk_var clean_elem T_int.SInt)) body) in
  let clean_output = Ident.with_replayed_fresh_names ~scope (fun () -> rewrite clean) in
  equivalent "sequence split: ordinary independent element" clean clean_output;
  check "sequence split: ordinary first draw retained"
    (Set.mem (Formula.names_spelled_in clean_output) elem);

  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
