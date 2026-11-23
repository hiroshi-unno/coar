(* Does [UndecidedRotation.block] exclude exactly the template-parameter
 * assignments that give the same candidate on the unknowns being rotated, so
 * that asking the synthesis question again with it can only return a different
 * candidate there, and never excludes one that differs?
 *
 * Checked, on fixed and on random models:
 *   - the constraint is false under the model itself;
 *   - it is true under any change of one non-key parameter's value, and under
 *     any change of one key's sign (positive, zero, negative);
 *   - it is false under a change of a key's magnitude that keeps its sign (a
 *     qualifier key enters a template only by its sign, so such a model gives
 *     the same candidate); a mutant that fixes a key by its value is caught
 *     by this check;
 *   - parameters outside [params] and unassigned ones are not constrained, and
 *     a model assigning no parameter of [params] gives no constraint;
 *   - [params_of] restricts to the query's parameters and returns the keys;
 *   - [agrees_on] compares only the named unknowns, up to bound names.
 *   - a pending rotation records the preceding candidate and suppresses
 *     auxiliary proposal routes (WF-LP, per-unknown and the false probe) until
 *     the joint query can apply the block.
 * No solver runs.
 *
 * Build and run with
 *   dune build test/undecided_rotation.exe && ./_build/default/test/undecided_rotation.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let v s = Ident.Tvar s
let int n = T_int.mk_int (Z.of_int n)

(* the truth value of [phi] once every parameter of [asg] is replaced by its
   value; every free variable of [phi] must be assigned *)
let holds (asg : (string * int) list) phi =
  let sub =
    Map.Poly.of_alist_exn (List.map asg ~f:(fun (x, n) -> (v x, int n)))
  in
  Evaluator.eval (Formula.subst sub phi)

let model_of asg =
  List.map asg ~f:(fun (x, n) -> ((v x, T_int.SInt), Some (int n)))

let set l = Set.Poly.of_list (List.map l ~f:v)

(* the mutant: every parameter, keys included, fixed by its value *)
let block_by_value ~params model =
  UndecidedRotation.block ~params ~keys:Set.Poly.empty model

let sign n = Int.sign n |> Sign.to_int

let () =
  (* a fixed case: keys k1 k2, coefficients c1 c2, and a parameter c9 of
     another unknown, outside [params] *)
  let params = set [ "k1"; "k2"; "c1"; "c2" ] and keys = set [ "k1"; "k2" ] in
  let asg = [ ("k1", 3); ("k2", -1); ("c1", 0); ("c2", 5); ("c9", 7) ] in
  match UndecidedRotation.block ~params ~keys (model_of asg) with
  | None -> check "a constraint for a model assigning parameters" false
  | Some b ->
      let with_ x n = List.map asg ~f:(fun (y, m) -> (y, if String.equal x y then n else m)) in
      check "false under the model" (not (holds asg b));
      check "true when a coefficient changes" (holds (with_ "c1" 1) b);
      check "true when another coefficient changes" (holds (with_ "c2" (-5)) b);
      check "true when a key turns zero" (holds (with_ "k1" 0) b);
      check "true when a key turns negative" (holds (with_ "k1" (-3)) b);
      check "true when a negative key turns positive" (holds (with_ "k2" 1) b);
      check "false when a key grows with its sign" (not (holds (with_ "k1" 100) b));
      check "false when a negative key shrinks with its sign"
        (not (holds (with_ "k2" (-9)) b));
      check "false when only a parameter outside params changes"
        (not (holds (with_ "c9" 0) b));
      check "the parameter outside params is not mentioned"
        (not (Set.mem (Formula.tvs_of b) (v "c9")));
      (match block_by_value ~params (model_of asg) with
      | Some m ->
          check "the mutant fixing a key by value is caught"
            (holds (with_ "k1" 100) m)
      | None -> check "mutant built" false);
      check "no constraint when no parameter of params is assigned"
        (Option.is_none
           (UndecidedRotation.block ~params ~keys
              (model_of [ ("c9", 1) ] @ [ ((v "c1", T_int.SInt), None) ])));
      check "no constraint on an empty model"
        (Option.is_none (UndecidedRotation.block ~params ~keys []))

let () =
  (* random models *)
  Random.init 20261025;
  for trial = 1 to 2000 do
    let nk = 1 + Random.int 3 and nc = Random.int 4 in
    let kn = List.init nk ~f:(sprintf "k%d") and cn = List.init nc ~f:(sprintf "c%d") in
    let rnd () = Random.int 11 - 5 in
    let asg = List.map (kn @ cn) ~f:(fun x -> (x, rnd ())) in
    let params = set (kn @ cn) and keys = set kn in
    match UndecidedRotation.block ~params ~keys (model_of asg) with
    | None -> check (sprintf "trial %d: constraint built" trial) false
    | Some b ->
        check (sprintf "trial %d: false under the model" trial) (not (holds asg b));
        (* one random change *)
        let x, n = List.nth_exn asg (Random.int (List.length asg)) in
        let n' = rnd () in
        let asg' = List.map asg ~f:(fun (y, m) -> (y, if String.equal x y then n' else m)) in
        let is_key = List.mem kn x ~equal:String.equal in
        let same = if is_key then sign n = sign n' else n = n' in
        check
          (sprintf "trial %d: %s %d -> %d %s" trial x n n'
             (if same then "excluded" else "allowed"))
          (Bool.equal (holds asg' b) (not same))
  done

let () =
  let temp_params = set [ "k1"; "c1"; "k2"; "c2" ] in
  let template_fvs = function
    | Ident.Tvar "P" -> set [ "c1"; "x" ]
    | Ident.Tvar "Q" -> set [ "c2" ]
    | _ -> Set.Poly.empty
  in
  let qualifier_keys = function
    | Ident.Tvar "P" -> set [ "k1"; "kgone" ]
    | Ident.Tvar "Q" -> set [ "k2" ]
    | _ -> Set.Poly.empty
  in
  let params, keys =
    UndecidedRotation.params_of ~temp_params ~template_fvs ~qualifier_keys (set [ "P" ])
  in
  check "params_of: P's parameters of the query"
    (Set.equal params (set [ "k1"; "c1" ]));
  check "params_of: P's keys of the query" (Set.equal keys (set [ "k1" ]))

let () =
  let open Logic in
  let lam x body = Term.mk_lambda [ (v x, IntTerm.SInt) ] body in
  let geq x n = ExtTerm.geq_of (Term.mk_var (v x)) (IntTerm.mk_int (Z.of_int n)) in
  let c1 =
    Map.Poly.of_alist_exn
      [ (v "P", (Sort.SVar (Ident.Svar "s"), lam "x" (geq "x" 0)));
        (v "Q", (Sort.SVar (Ident.Svar "s"), lam "y" (geq "y" 1))) ]
  and c2 =
    Map.Poly.of_alist_exn
      [ (v "P", (Sort.SVar (Ident.Svar "s"), lam "z" (geq "z" 0)));
        (v "Q", (Sort.SVar (Ident.Svar "s"), lam "y" (geq "y" 2))) ]
  in
  check "agrees_on P: equal up to the bound name" (UndecidedRotation.agrees_on (set [ "P" ]) c1 c2);
  check "agrees_on Q: differs" (not (UndecidedRotation.agrees_on (set [ "Q" ]) c1 c2));
  check "agrees_on P,Q: differs" (not (UndecidedRotation.agrees_on (set [ "P"; "Q" ]) c1 c2));
  check "agrees_on an unknown absent from both" (UndecidedRotation.agrees_on (set [ "R" ]) c1 c2)

let () =
  let open UndecidedRotation in
  let none =
    plan ~enabled:true ~history_limit:2 ~undecided:Set.Poly.empty
      ~previous:(Some "latest") ~rejected:[ "older" ]
  in
  check "no undecided clause leaves auxiliary routes available"
    none.allow_auxiliary;
  check "no undecided clause does not reject the preceding candidate"
    (List.equal String.equal none.rejected [ "older" ]);
  let disabled =
    plan ~enabled:false ~history_limit:2 ~undecided:(set [ "P" ])
      ~previous:(Some "latest") ~rejected:[ "older" ]
  in
  check "disabled rotation leaves auxiliary routes available"
    disabled.allow_auxiliary;
  check "disabled rotation has no target" (Set.is_empty disabled.rotate_for);
  let active =
    plan ~enabled:true ~history_limit:2 ~undecided:(set [ "P" ])
      ~previous:(Some "latest") ~rejected:[ "older"; "oldest" ]
  in
  check "pending rotation suppresses auxiliary proposal routes"
    (not active.allow_auxiliary);
  check "pending rotation preserves its unknowns"
    (Set.equal active.rotate_for (set [ "P" ]));
  check "pending rotation records and caps rejected candidates"
    (List.equal String.equal active.rejected [ "latest"; "older" ]);
  let without_previous =
    plan ~enabled:true ~history_limit:2 ~undecided:(set [ "Q" ])
      ~previous:None ~rejected:[ "older" ]
  in
  check "rotation without a preceding candidate still suppresses auxiliaries"
    (not without_previous.allow_auxiliary);
  check "rotation without a preceding candidate fabricates no rejection"
    (List.equal String.equal without_previous.rejected [ "older" ])

let () =
  printf "undecided_rotation: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
