(* Does model-guided term selection keep its contract?

   The strategy-improvement solver reads a quantified formula as a game between
   two players and improves candidate strategies until one wins, so that an SMT
   solver is only ever asked about the ground fragment.  Its theory-specific
   step is the selection function: given a ground formula [F], a model [M] of
   [F] and a variable [x], return a term [t] such that

     (1) [x] does not occur in [t], and
     (2) [M |= F[x := t]].

   Both halves matter and they fail differently.  Without (1) the variable is
   not eliminated at all and the caller loops; without (2) the strategy is built
   on a step the model does not justify, and the answer it produces is not
   supported by anything -- the failure is a wrong verdict rather than a slow
   one.

   Nothing else checks this.  The implementation is reached only through one
   solver's quantified-SMT entry point, has no test of its own, and its two
   theories differ in ways that suggest one of them is less finished than the
   other -- the real arm tries an equality first and the integer arm does not,
   and the integer arm always prefers an upper bound where the real arm takes the
   bound nearer the model, stepped into the interval when the bound fails.  A
   contract test is what makes those differences safe to work on: they are
   tuning, and tuning without a property to hold the code to is how a change
   that breaks a rarely-run path goes unnoticed.

   The MuCyc bridge's older copy also converts model terms to values here.  An
   ordinary unreadable value may be omitted, but a process timeout must escape
   to the timed caller rather than becoming a missing binding.

   The same contract is held for [select_bounds], which returns the two ends
   of the admissible interval instead of [select]'s choice: for each end, and
   the ends' values at the model in the order the function promises (the end
   nearer the model's value first).  Over the reals the bounds come from
   strict atoms, so an end is the bound only where the formula holds there;
   an open end must come back strictly inside, and the cases with a strict
   bound are what would catch an end returned at the bound.

   The formulas are built here rather than taken from a benchmark because the
   entry point accepts only linear arithmetic and every quantified-SMT file in
   this tree declares a logic it refuses, so no shipped input reaches the
   function at all.

   WHAT THIS DOES NOT PIN, and it matters for anyone about to tune the function.
   The contract above is satisfied by the trivial answer: returning the model's
   own value for [x] is a term free of [x], and substituting it leaves the model
   satisfying the formula by construction.  So the property is about
   CORRECTNESS and says nothing about QUALITY -- it cannot distinguish a
   selection that generalises, returning a term over the other variables, from
   one that hands back a constant and generalises nothing.  What makes the real
   implementation useful is the part the contract does not mention.  A change
   aimed at making the selection better therefore needs a second measure beside
   this test; what this test is for is that such a change cannot silently break
   the part that must hold. *)

open Core
open Ast
open Ast.LogicOld
open Ast.StratSynth

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

(* [M |= F] for the integer representation, written here rather than borrowed:
   the property being checked is that the model satisfies a formula, so reusing
   the module's own answer to that question would make the test agree with the
   code by construction. *)
let rec lia_holds model = function
  | PreFormula.Atom (LIA.Gt0 a) -> Z.Compare.(LIA.eval_affine model a > Z.zero)
  | PreFormula.Atom (LIA.Div (d, a)) ->
      Z.Compare.(d <> Z.zero)
      && Z.Compare.(Z.erem (LIA.eval_affine model a) d = Z.zero)
  | PreFormula.And l -> List.for_all l ~f:(lia_holds model)
  | PreFormula.Or l -> List.exists l ~f:(lia_holds model)
  | PreFormula.Bind _ -> failwith "the contract is about a ground formula"

let rec lra_holds model = function
  | PreFormula.Atom (LRA.Gt0 a) -> Q.(LRA.eval_term model a > zero)
  | PreFormula.Atom (LRA.Eq0 a) -> Q.(LRA.eval_term model a = zero)
  | PreFormula.And l -> List.for_all l ~f:(lra_holds model)
  | PreFormula.Or l -> List.exists l ~f:(lra_holds model)
  | PreFormula.Bind _ -> failwith "the contract is about a ground formula"

let rec subst_lia x t = function
  | PreFormula.Atom a -> LIA.subst_atom x t a
  | PreFormula.And l -> PreFormula.And (List.map l ~f:(subst_lia x t))
  | PreFormula.Or l -> PreFormula.Or (List.map l ~f:(subst_lia x t))
  | PreFormula.Bind _ -> failwith "the contract is about a ground formula"

let rec subst_lra x t = function
  | PreFormula.Atom a -> LRA.subst_atom x t a
  | PreFormula.And l -> PreFormula.And (List.map l ~f:(subst_lra x t))
  | PreFormula.Or l -> PreFormula.Or (List.map l ~f:(subst_lra x t))
  | PreFormula.Bind _ -> failwith "the contract is about a ground formula"

(* the formula as the solver's own bridge produces it, so that a case exercises
   the same path a run does *)
let lia_of phi =
  match LIA.formula_of_term @@ Logic.ExtTerm.of_old_formula phi with
  | Some f -> f
  | None -> failwith ("not linear integer arithmetic: " ^ Formula.str_of phi)

let lra_of phi =
  match LRA.formula_of_term @@ Logic.ExtTerm.of_old_formula phi with
  | Some f -> f
  | None -> failwith ("not linear real arithmetic: " ^ Formula.str_of phi)

let model_of_lia = Map.Poly.of_alist_exn
let model_of_lra = Map.Poly.of_alist_exn

let check_lia name phi model x =
  let f = lia_of phi in
  let x = Ident.Tvar x in
  if not (lia_holds model f) then
    fail (name ^ ": the case is wrong, the model does not satisfy the formula")
  else
    let t = LIA.select model x f in
    let affine, _, _ = t in
    let occurs = Option.is_some (Affine.get_coeff_of x affine) in
    let sat_after = lia_holds model (subst_lia x t f) in
    match (occurs, sat_after) with
    | false, true -> pass (name ^ "  -> " ^ LIA.term_to_string t)
    | true, _ ->
        fail
          (name ^ ": the selected term still mentions " ^ Ident.name_of_tvar x
         ^ " (" ^ LIA.term_to_string t ^ ")")
    | _, false ->
        fail
          (name ^ ": the model does not satisfy the formula after substituting "
         ^ LIA.term_to_string t)

let check_lra name phi model x =
  let f = lra_of phi in
  let x = Ident.Tvar x in
  if not (lra_holds model f) then
    fail (name ^ ": the case is wrong, the model does not satisfy the formula")
  else
    let t = LRA.select model x f in
    let sat_after = lra_holds model (subst_lra x t f) in
    let occurs = Map.Poly.mem t (Some x) in
    match (occurs, sat_after) with
    | false, true -> pass (name ^ "  -> " ^ LRA.term_to_string t)
    | true, _ ->
        fail
          (name ^ ": the selected term still mentions " ^ Ident.name_of_tvar x)
    | _, false ->
        fail
          (name ^ ": the model does not satisfy the formula after substituting")

(* The game's real selection, [LRAVS.select], may return a virtual term
   [b + e] or [b - e] ([e] a positive infinitesimal).  Its contract reads the
   substitution by [LRAVS.subst_atom]'s rules, whose meaning is checked here
   against the definition rather than taken from the module: the substituted
   formula must hold at [M] exactly when [F] holds at [M[x := b(M) + d]] for
   every small enough [d > 0], tested at three small [d] (each case's other
   values are integers or halves, so [d <= 1/1000] is small enough).  Beside
   it, the concrete term the game checks and exports ([LRAVS.instantiate])
   must satisfy [F] at [M] too, both must be free of [x], and [instantiate]
   must be the term's only reading: idempotent, with [eval_term] agreeing on
   [t] and [instantiate t].  That last part is the soundness condition: a
   verdict or an exported strategy read through the virtual reading instead
   would be justified by no concrete strategy. *)
let rec subst_lravs x t = function
  | PreFormula.Atom a -> LRAVS.subst_atom x t a
  | PreFormula.And l -> PreFormula.And (List.map l ~f:(subst_lravs x t))
  | PreFormula.Or l -> PreFormula.Or (List.map l ~f:(subst_lravs x t))
  | PreFormula.Bind _ -> failwith "the contract is about a ground formula"

let small_steps = List.map [ "1/1000"; "1/100000"; "1/10000000" ] ~f:Q.of_string

(* [F] at [x = b(M) + eps * d] for each small [d]: [Some v] when they agree *)
let at_small_steps model x f (t : LRAVS.term) =
  let bv = LRA.eval_term model t.base in
  let vs =
    List.map small_steps ~f:(fun d ->
        lra_holds
          (Map.Poly.set model ~key:x ~data:Q.(bv + (of_int t.eps * d)))
          f)
  in
  match vs with
  | v :: rest when List.for_all rest ~f:(Bool.equal v) -> Some v
  | _ -> None

let check_lravs name phi model x ~expect_eps =
  let f = lra_of phi in
  let x = Ident.Tvar x in
  if not (lra_holds model f) then
    fail (name ^ ": the case is wrong, the model does not satisfy the formula")
  else
    let t = LRAVS.select model x f in
    let c = (LRAVS.instantiate t).base in
    let free =
      (not (Map.Poly.mem t.base (Some x))) && not (Map.Poly.mem c (Some x))
    in
    let vs_holds = lra_holds model (subst_lravs x t f) in
    let reference = at_small_steps model x f t in
    let concrete_holds = lra_holds model (subst_lra x c f) in
    (* the readers the verdict and the export go through see one concrete
       term: [instantiate] is idempotent, and [eval_term] agrees on [t] and
       on [instantiate t] *)
    let one_reading =
      RTerm.((LRAVS.instantiate (LRAVS.instantiate t)).base = c)
      && Q.equal (LRAVS.eval_term model t)
           (LRAVS.eval_term model (LRAVS.instantiate t))
    in
    let shown =
      sprintf "%s (concrete %s)" (LRAVS.term_to_string t) (RTerm.to_string c)
    in
    if not free then fail (name ^ ": the term mentions the variable: " ^ shown)
    else if not (Int.equal t.eps expect_eps) then
      fail (sprintf "%s: expected eps %d: %s" name expect_eps shown)
    else if not vs_holds then
      fail (name ^ ": the model does not satisfy F[x := t]: " ^ shown)
    else if not (Option.equal Bool.equal reference (Some vs_holds)) then
      fail (name ^ ": the substitution disagrees with x = b + d: " ^ shown)
    else if not concrete_holds then
      fail (name ^ ": the concrete term does not satisfy F: " ^ shown)
    else if not one_reading then
      fail (name ^ ": instantiate is not the term's one reading: " ^ shown)
    else pass (name ^ "  -> " ^ shown)

(* the substitution rules alone, on one atom per sign of the coefficient and
   of [e]: [s[x := b + k e]] at [M] against [s] at [x = b(M) + k d] *)
let check_vs_rule name phi model x ~eps ~base =
  let f = lra_of phi in
  let x = Ident.Tvar x in
  let t = { LRAVS.base; eps; toward = None } in
  let got = lra_holds model (subst_lravs x t f) in
  match at_small_steps model x f t with
  | Some v when Bool.equal v got -> pass (sprintf "%s  -> %b" name got)
  | _ -> fail (sprintf "%s: the rules give %b" name got)

(* [select_bounds] returns two terms, the ends of the admissible interval, and
   each must keep the same contract as [select]; beside it the ends must be
   distinct at the model where the interval is not a point, and the first
   must be the one nearer the model's value -- the order is what a caller
   preferring the model's side relies on.  [expect] is the pair's values at
   the model in that order, when the case fixes them. *)
let check_lia_bounds name phi model x ~expect =
  let f = lia_of phi in
  let x = Ident.Tvar x in
  match LIA.select_bounds model x f with
  | None -> (
      match expect with
      | None -> pass (name ^ "  -> no pair, as expected")
      | Some _ -> fail (name ^ ": no pair where both bounds hold"))
  | Some (t1, t2) ->
      let one t =
        let affine, _, _ = t in
        (not (Option.is_some (Affine.get_coeff_of x affine)))
        && lia_holds model (subst_lia x t f)
      in
      let v1 = LIA.eval_term model t1 and v2 = LIA.eval_term model t2 in
      if not (one t1 && one t2) then
        fail (name ^ ": an end breaks the selection's contract")
      else (
        match expect with
        | Some (e1, e2) when Z.Compare.(v1 = Z.of_int e1 && v2 = Z.of_int e2) ->
            pass
              (sprintf "%s  -> %s, %s" name (LIA.term_to_string t1)
                 (LIA.term_to_string t2))
        | Some (e1, e2) ->
            fail
              (sprintf "%s: ends %s, %s at the model, expected %d, %d" name
                 (Z.to_string v1) (Z.to_string v2) e1 e2)
        | None -> fail (name ^ ": a pair where none was expected"))

let check_lra_bounds name phi model x ~expect =
  let f = lra_of phi in
  let x = Ident.Tvar x in
  match LRA.select_bounds model x f with
  | None -> (
      match expect with
      | None -> pass (name ^ "  -> no pair, as expected")
      | Some _ -> fail (name ^ ": no pair where both bounds hold"))
  | Some (t1, t2) ->
      let one t =
        (not (Map.Poly.mem t (Some x))) && lra_holds model (subst_lra x t f)
      in
      let v1 = LRA.eval_term model t1 and v2 = LRA.eval_term model t2 in
      if not (one t1 && one t2) then
        fail (name ^ ": an end breaks the selection's contract")
      else (
        match expect with
        | Some (e1, e2)
          when Q.(v1 = of_string e1) && Q.(v2 = of_string e2) ->
            pass
              (sprintf "%s  -> %s, %s" name (LRA.term_to_string t1)
                 (LRA.term_to_string t2))
        | Some (e1, e2) ->
            fail
              (sprintf "%s: ends %s, %s at the model, expected %s, %s" name
                 (Q.to_string v1) (Q.to_string v2) e1 e2)
        | None -> fail (name ^ ": a pair where none was expected"))

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt
let vr n = Term.mk_var (Ident.Tvar n) T_real.SReal
let i n = T_int.mk_int (Z.of_int n)
let r n = T_real.mk_real (Q.of_int n)

let () =
  (* An upper bound only: the selected term must be below it at the model. *)
  check_lia "lia: x < y, model x=0 y=5"
    (Formula.lt (vi "x") (vi "y"))
    (model_of_lia [ (Ident.Tvar "x", Z.zero); (Ident.Tvar "y", Z.of_int 5) ])
    "x";
  (* A lower bound only. *)
  check_lia "lia: y < x, model x=5 y=0"
    (Formula.lt (vi "y") (vi "x"))
    (model_of_lia [ (Ident.Tvar "x", Z.of_int 5); (Ident.Tvar "y", Z.zero) ])
    "x";
  (* Both sides, with room between them -- the case where the real arm takes a
     bound or steps into the interval and the integer arm must not step outside it. *)
  check_lia "lia: y < x < z, model y=0 x=2 z=5"
    (Formula.and_of
       [ Formula.lt (vi "y") (vi "x"); Formula.lt (vi "x") (vi "z") ])
    (model_of_lia
       [
         (Ident.Tvar "y", Z.zero);
         (Ident.Tvar "x", Z.of_int 2);
         (Ident.Tvar "z", Z.of_int 5);
       ])
    "x";
  (* Both sides with NO room: the only integer strictly between 0 and 2 is 1, so
     a selection that widens the interval by rounding is caught here and nowhere
     else. *)
  check_lia "lia: y < x < y+2, model y=0 x=1"
    (Formula.and_of
       [
         Formula.lt (vi "y") (vi "x");
         Formula.lt (vi "x") (T_int.mk_add (vi "y") (i 2));
       ])
    (model_of_lia [ (Ident.Tvar "y", Z.zero); (Ident.Tvar "x", Z.one) ])
    "x";
  (* An equality, which the real arm special-cases and the integer arm does not.
     The contract does not require the equality to be *used*; it requires the
     result to satisfy the formula, which pins the arm that does not use it. *)
  check_lia "lia: x = y+1, model y=3 x=4"
    (Formula.eq (vi "x") (T_int.mk_add (vi "y") (i 1)))
    (model_of_lia
       [ (Ident.Tvar "y", Z.of_int 3); (Ident.Tvar "x", Z.of_int 4) ])
    "x";
  (* The variable does not occur at all: the function must still return a term
     free of it, and the formula must still hold. *)
  check_lia "lia: y < z with x absent, model y=0 z=1 x=7"
    (Formula.lt (vi "y") (vi "z"))
    (model_of_lia
       [
         (Ident.Tvar "y", Z.zero);
         (Ident.Tvar "z", Z.one);
         (Ident.Tvar "x", Z.of_int 7);
       ])
    "x";
  (* A disjunction, where only one branch holds at the model: the selection must
     keep that branch true rather than the other. *)
  check_lia "lia: x < y or x > z, model x=0 y=5 z=9"
    (Formula.or_of
       [ Formula.lt (vi "x") (vi "y"); Formula.gt (vi "x") (vi "z") ])
    (model_of_lia
       [
         (Ident.Tvar "x", Z.zero);
         (Ident.Tvar "y", Z.of_int 5);
         (Ident.Tvar "z", Z.of_int 9);
       ])
    "x";
  check_lra "lra: x < y, model x=0 y=5"
    (Formula.lt (vr "x") (vr "y"))
    (model_of_lra [ (Ident.Tvar "x", Q.zero); (Ident.Tvar "y", Q.of_int 5) ])
    "x";
  check_lra "lra: y < x, model x=5 y=0"
    (Formula.lt (vr "y") (vr "x"))
    (model_of_lra [ (Ident.Tvar "x", Q.of_int 5); (Ident.Tvar "y", Q.zero) ])
    "x";
  check_lra "lra: y < x < z, model y=0 x=2 z=5"
    (Formula.and_of
       [ Formula.lt (vr "y") (vr "x"); Formula.lt (vr "x") (vr "z") ])
    (model_of_lra
       [
         (Ident.Tvar "y", Q.zero);
         (Ident.Tvar "x", Q.of_int 2);
         (Ident.Tvar "z", Q.of_int 5);
       ])
    "x";
  check_lra "lra: x = y+1, model y=3 x=4"
    (Formula.eq (vr "x") (T_real.mk_radd (vr "y") (r 1)))
    (model_of_lra
       [ (Ident.Tvar "y", Q.of_int 3); (Ident.Tvar "x", Q.of_int 4) ])
    "x";
  check_lra "lra: y < z with x absent, model y=0 z=1 x=7"
    (Formula.lt (vr "y") (vr "z"))
    (model_of_lra
       [
         (Ident.Tvar "y", Q.zero);
         (Ident.Tvar "z", Q.one);
         (Ident.Tvar "x", Q.of_int 7);
       ])
    "x";
  (* The game's selection with virtual terms.  Strict bounds on both sides:
     the nearer bound plus or minus [e], instantiated at the midpoint. *)
  let m3 y xv z =
    model_of_lra
      [
        (Ident.Tvar "y", Q.of_int y);
        (Ident.Tvar "x", Q.of_int xv);
        (Ident.Tvar "z", Q.of_int z);
      ]
  in
  let open_yz =
    Formula.and_of [ Formula.lt (vr "y") (vr "x"); Formula.lt (vr "x") (vr "z") ]
  in
  check_lravs "lravs: y < x < z, model y=0 x=2 z=5" open_yz (m3 0 2 5) "x"
    ~expect_eps:1;
  check_lravs "lravs: y < x < z, model y=0 x=4 z=5" open_yz (m3 0 4 5) "x"
    ~expect_eps:(-1);
  (* a non-strict bound is admissible and is returned itself *)
  check_lravs "lravs: y <= x < z, model y=0 x=1 z=5"
    (Formula.and_of
       [ Formula.leq (vr "y") (vr "x"); Formula.lt (vr "x") (vr "z") ])
    (m3 0 1 5) "x" ~expect_eps:0;
  (* the interval's other side is cut by a disjunct false at the model: the
     virtual term must keep the true branch *)
  check_lravs "lravs: (y < x < z) or x > 9, model y=0 x=1 z=5"
    (Formula.or_of [ open_yz; Formula.gt (vr "x") (r 9) ])
    (m3 0 1 5) "x" ~expect_eps:1;
  (* an atom that becomes true at the virtual point: x <> y + 1 is true at
     M, and still at y + e *)
  check_lravs "lravs: y < x < z and x <> y+1, model y=0 x=2 z=5"
    (Formula.and_of
       [ open_yz; Formula.neq (vr "x") (T_real.mk_radd (vr "y") (r 1)) ])
    (m3 0 2 5) "x" ~expect_eps:1;
  check_lravs "lravs: x = y+1, model y=3 x=4"
    (Formula.eq (vr "x") (T_real.mk_radd (vr "y") (r 1)))
    (model_of_lra
       [ (Ident.Tvar "y", Q.of_int 3); (Ident.Tvar "x", Q.of_int 4) ])
    "x" ~expect_eps:0;
  check_lravs "lravs: x < y only, model x=0 y=5"
    (Formula.lt (vr "x") (vr "y"))
    (model_of_lra [ (Ident.Tvar "x", Q.zero); (Ident.Tvar "y", Q.of_int 5) ])
    "x" ~expect_eps:0;
  (* the rules: [2x - y > 0], [y - 2x > 0], [2x - y = 0] at x = y/2 +- e,
     y = 2, where the atom's value at the bound is zero and the sign of the
     infinitesimal part decides; and one with a nonzero value *)
  let y2 = model_of_lra [ (Ident.Tvar "y", Q.of_int 2) ] in
  let half_y = RTerm.mul (Q.of_string "1/2") (RTerm.of_var (Ident.Tvar "y")) in
  let two_x = T_real.mk_rmul (r 2) (vr "x") in
  List.iter [ 1; -1 ] ~f:(fun eps ->
      check_vs_rule (sprintf "lravs rule: 2x > y at y/2 %+d e" eps)
        (Formula.gt two_x (vr "y")) y2 "x" ~eps ~base:half_y;
      check_vs_rule (sprintf "lravs rule: 2x < y at y/2 %+d e" eps)
        (Formula.lt two_x (vr "y")) y2 "x" ~eps ~base:half_y;
      check_vs_rule (sprintf "lravs rule: 2x = y at y/2 %+d e" eps)
        (Formula.eq two_x (vr "y")) y2 "x" ~eps ~base:half_y;
      check_vs_rule (sprintf "lravs rule: 2x > y - 1 at y/2 %+d e" eps)
        (Formula.gt two_x (T_real.mk_rsub (vr "y") (r 1)))
        y2 "x" ~eps ~base:half_y);
  (* The ends of the interval.  Non-strict bounds: the bounds themselves are
     admissible and are the ends, the one on the model's side first. *)
  let rq q = T_real.mk_real (Q.of_string q) in
  let closed_box =
    Formula.and_of
      [ Formula.leq (rq "-3/10") (vr "x"); Formula.leq (vr "x") (rq "3/10") ]
  in
  check_lra_bounds "lra ends: -3/10 <= x <= 3/10, model x=1/10" closed_box
    (model_of_lra [ (Ident.Tvar "x", Q.of_string "1/10") ])
    "x" ~expect:(Some ("3/10", "-3/10"));
  check_lra_bounds "lra ends: -3/10 <= x <= 3/10, model x=-1/5" closed_box
    (model_of_lra [ (Ident.Tvar "x", Q.of_string "-1/5") ])
    "x" ~expect:(Some ("-3/10", "3/10"));
  (* Strict bounds: a bound is NOT admissible, and an end that returned it
     would put the model outside the formula.  The ends are the points 7/8 of
     the way from the centre to each bound, (7*(3/10) - 3/10)/8 = 9/40. *)
  check_lra_bounds "lra ends: -3/10 < x < 3/10, model x=0"
    (Formula.and_of
       [ Formula.lt (rq "-3/10") (vr "x"); Formula.lt (vr "x") (rq "3/10") ])
    (model_of_lra [ (Ident.Tvar "x", Q.zero) ])
    "x" ~expect:(Some ("9/40", "-9/40"));
  (* Mixed: closed above, open below, bounds over other variables. *)
  check_lra_bounds "lra ends: y < x <= z, model y=0 x=1 z=5"
    (Formula.and_of
       [ Formula.lt (vr "y") (vr "x"); Formula.leq (vr "x") (vr "z") ])
    (model_of_lra
       [
         (Ident.Tvar "y", Q.zero);
         (Ident.Tvar "x", Q.one);
         (Ident.Tvar "z", Q.of_int 5);
       ])
    "x" ~expect:(Some ("5/8", "5"));
  (* One side only, and an equality: no pair, the caller keeps [select]. *)
  check_lra_bounds "lra ends: x < y only, model x=0 y=5"
    (Formula.lt (vr "x") (vr "y"))
    (model_of_lra [ (Ident.Tvar "x", Q.zero); (Ident.Tvar "y", Q.of_int 5) ])
    "x" ~expect:None;
  check_lra_bounds "lra ends: x = y+1, model y=3 x=4"
    (Formula.eq (vr "x") (T_real.mk_radd (vr "y") (r 1)))
    (model_of_lra
       [ (Ident.Tvar "y", Q.of_int 3); (Ident.Tvar "x", Q.of_int 4) ])
    "x" ~expect:None;
  (* A disjunction whose other branch is false at the model: the ends must
     keep the true branch, so they are the ends of ITS interval. *)
  check_lra_bounds "lra ends: (0 < x < 1) or x > 9, model x=1/2"
    (Formula.or_of
       [
         Formula.and_of
           [ Formula.lt (r 0) (vr "x"); Formula.lt (vr "x") (r 1) ];
         Formula.gt (vr "x") (r 9);
       ])
    (model_of_lra [ (Ident.Tvar "x", Q.of_string "1/2") ])
    "x" ~expect:(Some ("7/8", "1/8"));
  (* Integers: the largest and least admissible values, strictness exact. *)
  check_lia_bounds "lia ends: y < x < z, model y=0 x=1 z=5"
    (Formula.and_of
       [ Formula.lt (vi "y") (vi "x"); Formula.lt (vi "x") (vi "z") ])
    (model_of_lia
       [
         (Ident.Tvar "y", Z.zero);
         (Ident.Tvar "x", Z.one);
         (Ident.Tvar "z", Z.of_int 5);
       ])
    "x" ~expect:(Some (1, 4));
  check_lia_bounds "lia ends: -3 <= x <= 3, model x=2"
    (Formula.and_of
       [ Formula.leq (i (-3)) (vi "x"); Formula.leq (vi "x") (i 3) ])
    (model_of_lia [ (Ident.Tvar "x", Z.of_int 2) ])
    "x" ~expect:(Some (3, -3));
  check_lia_bounds "lia ends: x < y only, model x=0 y=5"
    (Formula.lt (vi "x") (vi "y"))
    (model_of_lia [ (Ident.Tvar "x", Z.zero); (Ident.Tvar "y", Z.of_int 5) ])
    "x" ~expect:None;
  let model_term = i 0 in
  (match
     Old.model_value ~eval:(fun _ -> Value.Int Z.one)
       ~f:(function Value.Int n -> Some n | _ -> None)
       model_term
   with
  | Some n when Z.equal n Z.one -> pass "old model value: accepted integer"
  | _ -> fail "old model value: accepted integer");
  (match
     Old.model_value ~eval:(fun _ -> invalid_arg "unreadable model value")
       ~f:(fun _ -> Some Z.zero) model_term
   with
  | None -> pass "old model value: synchronous failure declines"
  | Some _ -> fail "old model value: synchronous failure declines");
  (try
     ignore
       (Old.model_value ~eval:(fun _ -> raise Common.Timer.Timeout)
          ~f:(fun _ -> Some Z.zero) model_term);
     fail "old model value: timeout propagates"
   with Common.Timer.Timeout -> pass "old model value: timeout propagates");
  printf "\n%d ok, %d violations\n" !ok !bad
