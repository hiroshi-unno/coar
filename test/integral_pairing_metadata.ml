(* Association transport only: no source sampling or solver verdicts. *)
open Core
open Ast
module P = IntegralPairing
module S = LogicOld

let checks = ref 0
let check label b = incr checks; if not b then failwith label
let ok label r = check label (Result.is_ok r)
let bad label r = check label (Result.is_error r)
let pv s = Ident.Pvar s
let sorts = [ S.T_int.SInt; S.T_real.SReal; S.T_real.SReal ]
let reduced = [ S.T_int.SInt; S.T_real.SReal ]
let make a b =
  P.make ~integrand:(pv a) ~integral:(pv b) ~integrand_sorts:sorts
    ~integral_sorts:reduced ~sample_position:1 ~result_position:2
    ~surviving_positions:[ 0; 2 ]
let map xs = Map.Poly.of_alist_exn (List.map xs ~f:(fun (a,b) -> pv a,pv b))

let () =
  let first = Result.ok_or_failwith (make "p" "q") in
  let second = Result.ok_or_failwith (make "r" "s") in
  let original = Result.ok_or_failwith (P.add [ first ] second) in
  ok "two independent samples" (P.validate_table original);
  bad "coincident endpoints" (make "p" "p");
  bad "duplicate integrand" (P.add original first);
  bad "endpoint shared across roles" (P.add [ first ] { second with integral=pv "p" });
  bad "sample cannot be result" (P.validate { first with sample_position=2 });
  bad "result must be final" (P.validate { first with result_position=0 });
  bad "negative sample position" (P.validate { first with sample_position=(-1) });
  bad "sample outside signature" (P.validate { first with sample_position=3 });
  bad "integer sample" (P.validate { first with integrand_sorts=[S.T_int.SInt;S.T_int.SInt;S.T_real.SReal] });
  bad "integer result" (P.validate { first with integrand_sorts=[S.T_int.SInt;S.T_real.SReal;S.T_int.SInt] });
  bad "context sort mismatch" (P.validate { first with integral_sorts=[S.T_real.SReal;S.T_real.SReal] });
  let polymorphic_context () =
    S.Sort.SPoly
      (Set.Poly.of_list [Ident.Svar "a"; Ident.Svar "b"], S.T_int.SInt)
  in
  bad "independently rebuilt polymorphic contexts refuse without exception"
    (P.validate { first with
      integrand_sorts=[polymorphic_context (); S.T_real.SReal; S.T_real.SReal];
      integral_sorts=[polymorphic_context (); S.T_real.SReal] });
  bad "position permutation" (P.validate { first with surviving_positions=[2;0] });
  bad "unsafe extra argument removal" (P.validate { first with surviving_positions=[2] });
  let occupied = Set.add (P.endpoints original) (pv "external") in
  let clone renaming table = P.clone ~occupied ~renaming table in
  let once = Result.ok_or_failwith (clone (map ["p","p1";"q","q1"]) original) in
  check "clone retains original and unrelated pair" (Poly.equal (List.take once 2) original);
  check "clone adds exactly one pair" (List.length once=3);
  let twice = Result.ok_or_failwith
      (P.clone ~occupied:(Set.union occupied (P.endpoints once))
         ~renaming:(map ["p","p2";"q","q2"]) once) in
  check "repeated generalized uses have separate endpoints"
    (List.length twice=4 && Set.length (P.endpoints twice)=8);
  bad "partial clone refused" (clone (map ["p","p1"]) original);
  bad "noninjective clone refused" (clone (map ["p","z";"q","z"]) original);
  bad "original endpoint cannot be fresh clone" (clone (map ["p","p";"q","q1"]) original);
  bad "external occupied name refused" (clone (map ["p","external";"q","q1"]) original);
  bad "unknown clone source refused" (clone (map ["other","fresh"]) original);
  ok "whole association renamed" (P.rename ~occupied ~renaming:(map ["p","a";"q","b"]) original);
  ok "injective whole endpoint permutation" (P.rename ~occupied ~renaming:(map ["p","q";"q","p"]) original);
  bad "partial rename refused" (P.rename ~occupied ~renaming:(map ["p","a"]) original);
  bad "rename collides with untouched pair" (P.rename ~occupied ~renaming:(map ["p","r";"q","b"]) original);
  bad "paired endpoint removal refused" (P.refuse_removal ~removed:(Set.Poly.singleton (pv "q")) original);
  ok "unrelated removal allowed" (P.refuse_removal ~removed:(Set.Poly.singleton (pv "other")) original);
  bad "paired argument erasure refused" (P.refuse_argument_erasure ~predicate:(pv "p") ~positions:[0] original);
  ok "empty argument erasure allowed" (P.refuse_argument_erasure ~predicate:(pv "q") ~positions:[] original);
  ok "unrelated argument erasure allowed" (P.refuse_argument_erasure ~predicate:(pv "other") ~positions:[0] original);
  printf "integral pairing metadata: %d checks passed\n" !checks
