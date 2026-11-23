(* Do the adaptive scalar-diversity and arm-rotation teachers keep their
   contracts and isolate the histories of independent validators?  Asked of Z3:
   - the first model for a set of integer variables is kept and recorded;
   - a later model within the current distance [m] of the last one is asked
     again, and the model returned is a model of the query whose integers lie
     at Manhattan distance at least [m] from the last point; [m] then doubles;
   - where no such model exists (the query fixes every integer), the first
     model is kept and [m] halves, never below 1;
   - a model already far enough asks nothing;
   - a model with no integer variable asks nothing;
   - a mutant whose distance condition is dropped is caught (it returns a
     model closer than [m]). *)
open Core
open Ast
open Ast.LogicOld
module SD = PCSatCommon.ScalarDiversity
module AR = PCSatCommon.ArmRotation
module Zi = Z3Smt.Z3interface

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let ask psi =
  match Zi.check_sat ~id:None ~timeout:(Some 5000) Map.Poly.empty [ psi ] with
  | `Sat m -> Some m
  | _ -> None

let sat_by phi (m : SD.model) =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.filter_map m ~f:(fun ((x, _), t) ->
        Option.map t ~f:(fun t -> (x, t)))
  in
  Formula.is_true (Evaluator.simplify (Formula.subst sub phi))

let s = Ident.Tvar "S"
and i = Ident.Tvar "i"

let vs = Term.mk_var s T_int.SInt
and vi = Term.mk_var i T_int.SInt

let pt m = SD.int_point m

let () =
  let sd = SD.create () in
  (* 1 <= S /\ i = 0: the fact clause of a loop bounded by S *)
  let phi =
    Formula.and_of
      [ Formula.leq (T_int.one ()) vs; Formula.eq vi (T_int.zero ()) ]
  in
  let m1 =
    Option.value_exn
      (ask (Formula.and_of [ phi; Formula.eq vs (T_int.one ()) ]))
  in
  let r1 = SD.reask sd ~ask phi m1 in
  check "first model kept" (phys_equal r1 m1);
  let before, _ = SD.stats sd in
  let r2 = SD.reask sd ~ask phi m1 in
  let after, _ = SD.stats sd in
  check "close model re-asked" (after = before + 1);
  check "re-asked model satisfies the query" (sat_by phi r2);
  check "re-asked model at distance >= 4"
    (Z.geq (SD.distance (pt r2) (pt m1)) (Z.of_int 4));
  (* the next one must be 8 away from r2 *)
  let r3 = SD.reask sd ~ask phi r2 in
  check "m doubled: distance >= 8"
    (Z.geq (SD.distance (pt r3) (pt r2)) (Z.of_int 8));
  check "r3 satisfies the query" (sat_by phi r3);
  (* a model already far: nothing asked *)
  let far =
    Option.value_exn
      (ask
         (Formula.and_of
            [ phi; Formula.eq vs (T_int.mk_int (Z.of_int 100000)) ]))
  in
  let b, _ = SD.stats sd in
  let r4 = SD.reask sd ~ask phi far in
  let c, _ = SD.stats sd in
  check "far model kept, nothing asked" (phys_equal r4 far && c = b);
  (* a query that fixes every integer: kept, m halves *)
  SD.reset sd;
  let fixed =
    Formula.and_of
      [ Formula.eq vs (T_int.one ()); Formula.eq vi (T_int.zero ()) ]
  in
  let f1 = Option.value_exn (ask fixed) in
  ignore (SD.reask sd ~ask fixed f1);
  let f2 = SD.reask sd ~ask fixed f1 in
  check "unsatisfiable preference keeps the first model" (phys_equal f2 f1);
  let key = SD.key_of (pt f1) in
  check "m halved to 2"
    (Option.value_map (SD.int_measure sd key) ~default:false ~f:(fun m ->
         Z.equal m (Z.of_int 2)));
  ignore (SD.reask sd ~ask fixed f1);
  ignore (SD.reask sd ~ask fixed f1);
  check "m never below 1"
    (Option.value_map (SD.int_measure sd key) ~default:false ~f:(fun m ->
         Z.equal m Z.one));
  (* no integer variable: nothing asked *)
  let b = Ident.Tvar "b" in
  let bphi = Formula.of_bool_var b in
  let bm = Option.value_exn (ask bphi) in
  let c, _ = SD.stats sd in
  let bm' = SD.reask sd ~ask bphi bm in
  let d, _ = SD.stats sd in
  check "no integer: kept, nothing asked" (phys_equal bm' bm && d = c);
  (* mutant: an [ask] that ignores the condition returns a close model *)
  SD.reset sd;
  ignore (SD.reask sd ~ask phi m1);
  let mut = SD.reask sd ~ask:(fun _ -> Some m1) phi m1 in
  check "mutant detected (distance < 4)"
    (Z.lt (SD.distance (pt mut) (pt m1)) (Z.of_int 4));
  (* A fresh teacher must not inherit the first teacher's point. *)
  let sd_fresh = SD.create () in
  let fresh_asks = ref 0 in
  let fresh_model =
    SD.reask sd_fresh
      ~ask:(fun _ ->
        incr fresh_asks;
        None)
      phi m1
  in
  check "fresh scalar teacher starts without history"
    (phys_equal fresh_model m1 && !fresh_asks = 0);
  (* The arm teacher has the same session boundary: the second observation in
     one session asks another arm, while another session records its first. *)
  let arms =
    Formula.mk_or
      (Formula.eq vs (T_int.one ()))
      (Formula.eq vs (T_int.mk_int (Z.of_int 2)))
  in
  let ar = AR.create () in
  let arm_asks = ref 0 in
  ignore
    (AR.reask ar
       ~ask:(fun _ ->
         incr arm_asks;
         None)
       arms m1);
  ignore
    (AR.reask ar
       ~ask:(fun _ ->
         incr arm_asks;
         None)
       arms m1);
  check "repeated arm asks another arm" (!arm_asks = 1);
  let ar_fresh = AR.create () in
  let fresh_arm_asks = ref 0 in
  let fresh_arm_model =
    AR.reask ar_fresh
      ~ask:(fun _ ->
        incr fresh_arm_asks;
        None)
      arms m1
  in
  check "fresh arm teacher starts without history"
    (phys_equal fresh_arm_model m1 && !fresh_arm_asks = 0);
  printf "scalar_diversity: %d ok, %d failed\n" !oks !fails;
  if !fails > 0 then exit 1
