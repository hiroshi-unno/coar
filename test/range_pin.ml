(* Do [RangePin.pin], [RangePin.expand_ground] and
   [PCSP.RecFunGraph.guarded_body] keep the meaning they claim?

   - [expand_ground]: hand cases ([exists] with its range in the body's
     conjunction, [forall] with it in the body's disjunction, an empty range,
     a nested binder) are rewritten to a quantifier-free formula equivalent to
     the input, asked of Z3 over linear integer arithmetic; a range wider than
     the bound and a coefficient of two are left alone; 300 random formulas
     with ground ranges are equivalent after the rewrite, with the count of
     rewritten ones printed so the check is not vacuous;
   - [pin]: for hand cases and 300 random formulas whose ranges have variable
     bounds, [pins => (phi <=> phi')] is valid (the claim that makes a
     countermodel of the pinned question one of [phi]); an existential in
     negative position is not pinned;
   - [guarded_body]: [ite (k >= 0) (ite (k <= 0) 0 s) 0] is accepted as its
     inner [ite]; a different outer base, an outer bound above [c + 1], and an
     outer guard on another variable are refused.
   Prints one line per failure and a tally; exits 1 on a failure.  Run from
   the repository root:
     dune build test/range_pin.exe && ./_build/default/test/range_pin.exe *)
open Core
open Ast
open Ast.LogicOld

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let fail fmt =
  Printf.ksprintf
    (fun s ->
      incr bad;
      printf "FAIL: %s\n" s)
    fmt

let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let ( +! ) = T_int.mk_add
let ( -! ) = T_int.mk_sub

let x = v "x"
and y = v "y"
and z = v "z"
and w = v "w"

let tx = Ident.Tvar "x"

let valid what phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> incr ok
  | `Sat _ -> fail "%s: not valid: %s" what (Formula.str_of phi)
  | _ -> incr undecided

let equivalent what phi psi = valid what (Formula.mk_iff phi psi)
let ge a b = Formula.geq a b
let lt a b = Formula.lt a b

let expect_configured what phi quantifier_free =
  let actual = Formula.is_quantifier_free (RangePin.expand_ground_configured phi) in
  if Bool.equal actual quantifier_free then incr ok
  else fail "%s: quantifier-free=%b, expected %b" what actual quantifier_free

let configured_policy () =
  let phi =
    Formula.exists [ (tx, T_int.SInt) ]
      (Formula.and_of [ ge x (i 0); lt x (i 4); Formula.eq y x ])
  in
  expect_configured "configured none" phi false;
  RangePin.with_ground_expansion_width (Some 8) (fun () ->
      expect_configured "configured width 8" phi true;
      RangePin.with_ground_expansion_width (Some 2) (fun () ->
          expect_configured "nested configured width 2" phi false);
      expect_configured "configured width 8 restored" phi true;
      let child =
        Domain.spawn (fun () ->
            Formula.is_quantifier_free (RangePin.expand_ground_configured phi))
      in
      if Domain.join child then incr ok
      else fail "configured width not inherited by child domain");
  expect_configured "configured none restored" phi false

let ground_cases () =
  let body = Formula.and_of [ ge x (i 1); lt x (i 4); Formula.eq y (x +! x) ] in
  let cases =
    [
      ("exists in range", Formula.exists [ (tx, T_int.SInt) ] body);
      ( "forall in range",
        Formula.forall
          [ (tx, T_int.SInt) ]
          (Formula.or_of [ lt x (i 0); ge x (i 3); Formula.neq y x ]) );
      ( "empty range",
        Formula.exists
          [ (tx, T_int.SInt) ]
          (Formula.and_of [ ge x (i 5); lt x (i 5); Formula.eq y x ]) );
      ( "nested",
        Formula.mk_and
          (ge z (i 0))
          (Formula.forall
             [ (Ident.Tvar "w", T_int.SInt) ]
             (Formula.mk_or
                (lt w (i 0))
                (Formula.exists
                   [ (tx, T_int.SInt) ]
                   (Formula.and_of
                      [ ge x (i 0); lt x (i 2); Formula.eq w (x +! z) ])))) );
    ]
  in
  List.iteri cases ~f:(fun k (what, phi) ->
      let phi' = RangePin.expand_ground ~max_width:8 phi in
      if k < 3 && not (Formula.is_quantifier_free phi') then
        fail "%s: not expanded: %s" what (Formula.str_of phi');
      equivalent what phi phi');
  let wide = Formula.exists [ (tx, T_int.SInt) ] body in
  let wide' = RangePin.expand_ground ~max_width:2 wide in
  if Formula.is_quantifier_free wide' then fail "wider than the bound expanded";
  let two =
    Formula.exists
      [ (tx, T_int.SInt) ]
      (Formula.and_of [ ge (x +! x) (i 1); lt x (i 4); Formula.eq y x ])
  in
  if Formula.is_quantifier_free (RangePin.expand_ground ~max_width:8 two) then
    fail "coefficient two expanded"

let random_body () =
  let atoms =
    [ Formula.eq y (x +! z); ge (x -! y) z; lt (x +! w) (i 3); Formula.neq x w ]
  in
  let pick () = List.nth_exn atoms (Random.int (List.length atoms)) in
  if Random.bool () then Formula.mk_and (pick ()) (pick ())
  else Formula.mk_or (pick ()) (pick ())

let random_ground () =
  let rewritten = ref 0 in
  for _ = 1 to 300 do
    let lo = Random.int 7 - 3 in
    let hi = lo + Random.int 6 - 1 in
    let phi =
      if Random.bool () then
        Formula.exists
          [ (tx, T_int.SInt) ]
          (Formula.and_of [ ge x (i lo); random_body (); lt x (i hi) ])
      else
        Formula.forall
          [ (tx, T_int.SInt) ]
          (Formula.or_of [ lt x (i lo); random_body (); ge x (i hi) ])
    in
    let phi' = RangePin.expand_ground ~max_width:8 phi in
    if Formula.is_quantifier_free phi' then incr rewritten;
    equivalent "random ground" phi phi'
  done;
  printf "random ground: %d of 300 rewritten\n" !rewritten;
  (* the check can fail: an expansion missing its last instance is caught *)
  let phi =
    Formula.exists
      [ (tx, T_int.SInt) ]
      (Formula.and_of [ ge x (i 0); lt x (i 3); Formula.eq y x ])
  in
  let short =
    RangePin.expand_ground ~max_width:8
      (Formula.exists
         [ (tx, T_int.SInt) ]
         (Formula.and_of [ ge x (i 0); lt x (i 2); Formula.eq y x ]))
  in
  (match
     Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
       [ Formula.mk_neg (Formula.mk_iff phi short) ]
   with
  | `Sat _ -> incr ok
  | _ -> fail "a short expansion was not told apart");
  if !rewritten < 200 then fail "random ground: too few rewritten"

let pin_claim what ~width phi =
  match RangePin.pin ~width phi with
  | None -> fail "%s: not pinned" what
  | Some (pins, phi') ->
      valid what
        (Formula.mk_imply (Formula.and_of pins) (Formula.mk_iff phi phi'))

let pin_cases () =
  let range lo hi b = Formula.and_of [ ge x lo; b; lt x hi ] in
  let e lo hi b = Formula.exists [ (tx, T_int.SInt) ] (range lo hi b) in
  pin_claim "pin w=1" ~width:1 (Formula.mk_or (ge z w) (e z w (Formula.eq y x)));
  pin_claim "pin w=3" ~width:3
    (Formula.mk_or (ge z w) (e (z +! i 1) w (Formula.neq y x)));
  pin_claim "pin two" ~width:2
    (Formula.mk_and (e z w (Formula.eq y x)) (e y z (Formula.eq w x)));
  (match RangePin.pin ~width:1 (Formula.mk_neg (e z w (Formula.eq y x))) with
  | None -> incr ok
  | Some _ -> fail "negative existential pinned");
  for _ = 1 to 300 do
    let lo = if Random.bool () then z else z +! i (Random.int 3) in
    let phi = Formula.mk_or (lt w z) (e lo w (random_body ())) in
    pin_claim "random pin" ~width:(1 + Random.int 3) phi
  done

let guarded () =
  let k = v "k" and s = Ident.Tvar "s" in
  let params = [ (s, T_int.SInt); (Ident.Tvar "k", T_int.SInt) ] in
  let step = T_int.mk_add (i 1) (v "s") in
  let inner b = T_bool.ifte (Formula.leq k (i 0)) b step in
  let outer ?(lo = 0) ?(var = k) b' b =
    T_bool.ifte (Formula.geq var (i lo)) (inner b) b'
  in
  (match PCSP.RecFunGraph.guarded_body params (outer (i 0) (i 0)) with
  | Some _ -> incr ok
  | None -> fail "guarded body refused");
  (match PCSP.RecFunGraph.guarded_body params (outer (i 1) (i 0)) with
  | None -> incr ok
  | Some _ -> fail "different outer base accepted");
  (match PCSP.RecFunGraph.guarded_body params (outer ~lo:2 (i 0) (i 0)) with
  | None -> incr ok
  | Some _ -> fail "outer bound above c + 1 accepted");
  match
    PCSP.RecFunGraph.guarded_body params (outer ~var:(v "s") (i 0) (i 0))
  with
  | None -> incr ok
  | Some _ -> fail "outer guard on another variable accepted"

let () =
  Random.init 20261029;
  configured_policy ();
  ground_cases ();
  random_ground ();
  pin_cases ();
  guarded ();
  printf "range_pin: %d ok, %d failed, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
