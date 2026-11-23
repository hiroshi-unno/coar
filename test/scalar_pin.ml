(* Does the point pin of the zero-unknown verdict (coordinator field
 * zero_unknown.pins.scalars) report a point only where the clause is
 * proved false there, and never on a guess alone?  A clause
 *   (forall s. len s >= 0) => a != 10
 * has every sequence bound and the countermodel a = 10; the route guesses a
 * point from a quantifier-free relaxation of the negation, fixes the clause's
 * free variables to it, and proves the negation valid at that point.
 * Checked below, with the validity questions asked of Z3 only when they are
 * quantifier-free (anything else is answered unknown and recorded):
 *   - the clause above is refuted at a = 10, with Z3 guessing the point, and
 *     every guess question is quantifier-free;
 *   - a clause whose hypothesis fails at the guessed point,
 *       (forall s. len s >= a) => a != 10   (valid),
 *     is not refuted, whether the guess is Z3's or a stub insisting on 10;
 *   - a wrong first guess is excluded from the second question, and the
 *     second guess is the refutation;
 *   - with two free integers the reported point falsifies the conclusion;
 *   - an unassigned integer takes 0, an open value drops the point unproved,
 *     a clause already shown valid and a disabled route ask nothing;
 *   - with default_compound, an unassigned tuple variable takes a closed
 *     tuple of defaults (nested tuples included) and the point is kept, so
 *     a clause refuted there is refuted; without it, or for a sort variable,
 *     the point is dropped as before;
 *   - with expired (zero_unknown.early_stage.pins (Early_pins stop_at_deadline)), a search
 *     that never expires asks the same guesses and finds the same point as
 *     without it, the lazily built relaxations are the eager ones, and a
 *     search already expired asks nothing; one that expires after its first
 *     guess asks no second.
 *
 * Build and run with
 *   dune build test/scalar_pin.exe && ./_build/default/test/scalar_pin.exe *)

open Core
open Ast
open Ast.LogicOld
module SP = PCSatCommon.ScalarPin
module SeqInstantiation_pieces = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let ssrt = T_seq.SSeq T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let ta = Ident.Tvar "a"
let tb = Ident.Tvar "b"
let a = Term.mk_var ta isrt
let b = Term.mk_var tb isrt
let s = Term.mk_var (Ident.Tvar "s") ssrt
let all_s body = Formula.forall [ (Ident.Tvar "s", ssrt) ] body
let fenv = Map.Poly.empty
let timeout = Some 2000

(* (forall s. len s >= lo) => concl *)
let clause lo concl =
  Formula.mk_imply (all_s (Formula.geq (T_seq.mk_len T_int.SInt s) lo)) concl

let c1 = clause (int 0) (Formula.neq a (int 10))
let c2 = clause a (Formula.neq a (int 10))
let c4 = clause (int 0) (Formula.neq (T_int.mk_add a b) (int 7))
let asked_quantified = ref 0
let asks = ref 0

let ask phi =
  incr asks;
  if not (Formula.is_quantifier_free phi) then (
    incr asked_quantified;
    `Unknown "quantified")
  else
    match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
    | `Valid -> `Valid
    | `Invalid m -> `Invalid m
    | `Timeout -> `Timeout
    | `Unknown r -> `Unknown r
    | _ -> `Unknown "unexpected"

let guesses = ref []

let z3_guess phi =
  guesses := phi :: !guesses;
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

let queue points =
  let q = ref points in
  fun phi ->
    guesses := phi :: !guesses;
    match !q with
    | [] -> None
    | p :: rest ->
        q := rest;
        Some p

let at_a v = [ ((ta, isrt), v) ]

let refute ?(enabled = true) ?(default_compound = false)
    ?(already_valid = fun _ -> false) ?expired ~guess cs =
  guesses := [];
  asks := 0;
  SP.refute ~enabled ~default_compound ~already_valid ?expired ~guess ~ask cs

let value_of x point =
  List.find_map point ~f:(fun ((y, _), t) ->
      if Ident.tvar_equal x y then t else None)

let is_int n = function
  | Some t -> Stdlib.( = ) (Term.str_of t) (Term.str_of (int n))
  | None -> false

let () =
  print_endline "=== a clause whose countermodel is a point";
  let r = refute ~guess:z3_guess [ c1 ] in
  check "refuted, with Z3 guessing the point" (Option.is_some r);
  check "at a = 10" (Option.exists r ~f:(fun p -> is_int 10 (value_of ta p)));
  check "every guess question is quantifier-free"
    (List.for_all !guesses ~f:Formula.is_quantifier_free);
  check "no validity question handed on was quantified" (!asked_quantified = 0);

  print_endline "=== a hypothesis that fails at the point";
  let r = refute ~guess:z3_guess [ c2 ] in
  check "not refuted with Z3 guessing" (Option.is_none r);
  let r = refute ~guess:(fun phi -> queue [ at_a (Some (int 10)) ] phi) [ c2 ] in
  check "not refuted when the guess insists on a = 10" (Option.is_none r);
  check "  (and the point was tried)" (!asks > 0);

  print_endline "=== a wrong guess, then the right one";
  let r =
    refute ~guess:(queue [ at_a (Some (int 3)); at_a (Some (int 10)) ]) [ c1 ]
  in
  check "refuted at the second guess"
    (Option.exists r ~f:(fun p -> is_int 10 (value_of ta p)));
  check "two guesses asked" (List.length !guesses = 2);
  (match !guesses with
  | second :: first :: _ ->
      check "the second question excludes the first point"
        (Formula.is_quantifier_free second
        && not (Stdlib.( = ) (Formula.str_of first) (Formula.str_of second)))
  | _ -> check "the second question excludes the first point" false);

  print_endline "=== two free integers";
  let r = refute ~guess:z3_guess [ c4 ] in
  check "refuted" (Option.is_some r);
  check "the point falsifies the conclusion"
    (Option.exists r ~f:(fun p ->
         match (value_of ta p, value_of tb p) with
         | Some va, Some vb -> (
             match
               Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv
                 (Formula.eq (T_int.mk_add va vb) (int 7))
             with
             | `Valid -> true
             | _ -> false)
         | _ -> false));

  print_endline "=== what is not reported";
  let r = refute ~guess:(queue [ [ ((ta, isrt), None) ] ]) [ c1 ] in
  check "an unassigned integer takes 0, where the clause holds" (Option.is_none r);
  check "  (the point 0 was tried)" (!asks > 0);
  let r = refute ~guess:(queue [ at_a (Some b) ]) [ c1 ] in
  check "an open value drops the point" (Option.is_none r && !asks = 0);
  let r = refute ~already_valid:(fun _ -> true) ~guess:z3_guess [ c1 ] in
  check "a clause already valid is skipped"
    (Option.is_none r && List.is_empty !guesses);
  let r = refute ~enabled:false ~guess:z3_guess [ c1 ] in
  check "disabled: nothing asked"
    (Option.is_none r && List.is_empty !guesses && !asks = 0);

  print_endline "=== compound defaults";
  let tsrt = T_tuple.STuple [ isrt; T_tuple.STuple [ T_bool.SBool; T_real.SReal ] ] in
  let tx = Ident.Tvar "x" in
  let x = Term.mk_var tx tsrt in
  let closed = function
    | Some t -> Set.is_empty (Term.tvs_of t) && Stdlib.( = ) (Term.sort_of t) tsrt
    | None -> false
  in
  check "a tuple has no default without the switch"
    (Option.is_none (SP.default_value tsrt));
  check "a nested tuple's default is closed and of its sort"
    (closed (SP.default_value ~compound:true tsrt));
  let svar = Sort.SVar (Ident.Svar "alpha") in
  check "a sort variable has no default even with the switch"
    (Option.is_none (SP.default_value ~compound:true svar));
  let vars = [ (ta, isrt); (tx, tsrt) ] in
  let model = [ ((ta, isrt), Some (int 10)) ] in
  check "point_of drops a point whose tuple is absent, without the switch"
    (Option.is_none (SP.point_of vars model));
  check "point_of keeps it with the switch"
    (Option.exists (SP.point_of ~default_compound:true vars model)
       ~f:(fun p -> List.length p = 2 && closed (value_of tx (List.map p ~f:(fun (b, t) -> (b, Some t))))));
  (* the conclusion mentions x only through a component the relaxation
     cannot fix; at a = 10 and x's default (0, (false, 0.0)) it is false *)
  let c5 =
    clause (int 0)
      (Formula.or_of
         [ Formula.neq a (int 10);
           Formula.eq (T_tuple.mk_tuple_sel [ isrt; T_tuple.STuple [ T_bool.SBool; T_real.SReal ] ] x 0) (int 1) ])
  in
  let r = refute ~guess:(queue [ at_a (Some (int 10)) ]) [ c5 ] in
  check "without the switch the point is dropped" (Option.is_none r && !asks = 0);
  let r =
    refute ~default_compound:true ~guess:(queue [ at_a (Some (int 10)) ]) [ c5 ]
  in
  check "with the switch the point is kept and refutes"
    (Option.exists r ~f:(fun p -> is_int 10 (value_of ta p) && closed (value_of tx p)));

  print_endline "=== a deadline (expired)";
  let r0 = refute ~guess:z3_guess [ c1 ] in
  let g0 = List.map !guesses ~f:Formula.str_of in
  let r1 = refute ~expired:(fun () -> false) ~guess:z3_guess [ c1 ] in
  let g1 = List.map !guesses ~f:Formula.str_of in
  check "never expiring: the same point"
    (Option.exists r1 ~f:(fun p -> is_int 10 (value_of ta p))
    && Option.is_some r0);
  check "never expiring: the same guesses" (List.equal String.equal g0 g1);
  List.iter [ c1; c2; c4 ] ~f:(fun c ->
      List.iter
        (SeqInstantiation_pieces.pieces c)
        ~f:(fun piece ->
          let eager = List.map (SP.relaxations piece) ~f:Formula.str_of in
          let lazy_ =
            Sequence.to_list
              (SP.relaxations_until ~expired:(fun () -> false) piece)
            |> List.map ~f:Formula.str_of
          in
          check "lazy relaxations are the eager ones"
            (List.equal String.equal eager lazy_)));
  let r = refute ~expired:(fun () -> true) ~guess:z3_guess [ c1 ] in
  check "already expired: nothing asked, no point"
    (Option.is_none r && List.is_empty !guesses && !asks = 0);
  let r =
    refute
      ~expired:(fun () -> not (List.is_empty !guesses))
      ~guess:(queue [ at_a (Some (int 3)); at_a (Some (int 10)) ]) [ c1 ]
  in
  check "expiring after the first guess: no second guess"
    (Option.is_none r && List.length !guesses = 1);

  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
