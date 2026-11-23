(* Does [PCSP.Problem.restore_witness_universals] (the preprocessor's
 * [restore_witness_universals]) replace a functional witness's clauses only
 * by an equivalent clause?
 *
 * Random problems over the Booleans: a witness FN(x, y), clauses
 * [not FN(x, y) \/ R \/ phi_k(x, y, z)] renamed apart (as the reader leaves
 * them), [R] a shared head [H] and/or body atom [p(x)] or [p(z)].  The input's
 * satisfiability is decided by enumerating FN, p and H; the restored
 * problem's by enumerating p and H and asking Z3 for the validity of each
 * restored formula.  Where the step fires, the two must agree.
 * Mutation: the restored form with the extra variables quantified outside
 * the witness ([forall E. exists y]) instead of inside, evaluated by
 * enumeration, disagrees on some of the same cases.
 * The definition the step records for the removed witness must be a model of
 * the witness: functional and total (Z3), and with it substituted into the
 * input the input stays satisfiable wherever it was.  Mutation: the default
 * an unconstrained functional predicate gets ([y = false]) is caught.
 *
 * Build and run with
 *   dune build test/restore_witness.exe && ./_build/default/test/restore_witness.exe *)

open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let tv s = Ident.Tvar s
let bv x = Logic.Term.mk_var (tv x)
let neg t = Logic.BoolTerm.neg_of t
let fn_t = tv "FN_w"
let p_t = tv "p"
let h_t = tv "H"

type shape = {
  head : bool;
  body : [ `None | `X | `Z ];
  pures : (string * bool) list list list;  (** per member: DNF over x y z *)
}

let formula_of ~k s pure =
  let v x = bv (x ^ string_of_int k) in
  let senv =
    Map.Poly.of_alist_exn
      (List.map [ "x"; "y"; "z" ] ~f:(fun x ->
           (tv (x ^ string_of_int k), Logic.BoolTerm.SBool)))
  in
  let lits =
    [ neg (Logic.Term.mk_var_app fn_t [ v "x"; v "y" ]) ]
    @ (match s.body with
      | `None -> []
      | `X -> [ neg (Logic.Term.mk_var_app p_t [ v "x" ]) ]
      | `Z -> [ neg (Logic.Term.mk_var_app p_t [ v "z" ]) ])
    @ (if s.head then [ Logic.Term.mk_var h_t ] else [])
    @ List.map pure ~f:(fun conj ->
        Logic.BoolTerm.and_of
          (List.map conj ~f:(fun (x, b) -> if b then v x else neg (v x))))
  in
  (senv, Logic.BoolTerm.or_of lits)

let problem s =
  let senv =
    Map.Poly.of_alist_exn
      [
        ( fn_t,
          Logic.Sort.mk_fun
            [ Logic.BoolTerm.SBool; Logic.BoolTerm.SBool; Logic.BoolTerm.SBool ] );
        (p_t, Logic.Sort.mk_fun [ Logic.BoolTerm.SBool; Logic.BoolTerm.SBool ]);
        (h_t, Logic.BoolTerm.SBool);
      ]
  in
  let kind_map =
    Map.Poly.of_alist_exn [ (fn_t, Kind.FN); (p_t, Kind.Ord); (h_t, Kind.Ord) ]
  in
  PCSP.Problem.of_formulas
    ~params:(PCSP.Params.make ~kind_map senv)
    (Set.Poly.of_list (List.mapi s.pures ~f:(fun k pure -> formula_of ~k s pure)))

let bools = [ false; true ]

(* the input, by enumeration; [restored_mutant] instead evaluates the wrong
   restored form [forall x z. R \/ ... ] with [exists y] inside [forall z] *)
let sat_input s =
  List.exists [ 0; 1; 2; 3 ] ~f:(fun f ->
      List.exists [ 0; 1; 2; 3 ] ~f:(fun p ->
          List.exists bools ~f:(fun h ->
              let fv x = f land (1 lsl if x then 1 else 0) <> 0 in
              let pv x = p land (1 lsl if x then 1 else 0) <> 0 in
              List.for_all s.pures ~f:(fun pure ->
                  List.for_all bools ~f:(fun x ->
                      List.for_all bools ~f:(fun z ->
                          let y = fv x in
                          let env = function "x" -> x | "y" -> y | _ -> z in
                          let r =
                            (s.head && h)
                            || (match s.body with
                               | `None -> false
                               | `X -> not (pv x)
                               | `Z -> not (pv z))
                          in
                          r
                          || List.exists pure ~f:(fun conj ->
                              List.for_all conj ~f:(fun (v, b) ->
                                  Bool.equal (env v) b))))))))

let holds_pure pure env =
  List.exists pure ~f:(fun conj ->
      List.for_all conj ~f:(fun (v, b) -> Bool.equal (env v) b))

let sat_mutant s =
  (* exists y per (x, z): the witness may depend on z *)
  List.exists [ 0; 1; 2; 3 ] ~f:(fun p ->
      List.exists bools ~f:(fun h ->
          let pv x = p land (1 lsl if x then 1 else 0) <> 0 in
          List.for_all bools ~f:(fun x ->
              List.for_all bools ~f:(fun z ->
                  let r =
                    (s.head && h)
                    ||
                    match s.body with
                    | `None -> false
                    | `X -> not (pv x)
                    | `Z -> not (pv z)
                  in
                  let some_y =
                    List.exists bools ~f:(fun y ->
                        let env = function "x" -> x | "y" -> y | _ -> z in
                        List.for_all s.pures ~f:(fun pure -> holds_pure pure env))
                  in
                  r || some_y))))

let sat_restored pcsp =
  let senv = PCSP.Problem.senv_of pcsp in
  let p_terms =
    if Map.Poly.mem senv p_t then
      List.map [ 0; 1; 2; 3 ] ~f:(fun p ->
          let a = Ident.Tvar "a" in
          let at b = if p land (1 lsl if b then 1 else 0) <> 0 then [ b ] else [] in
          let allowed = at false @ at true in
          Some
            (Logic.Term.mk_lambda
               [ (a, Logic.BoolTerm.SBool) ]
               (Logic.BoolTerm.or_of
                  (List.map allowed ~f:(fun b ->
                       if b then Logic.Term.mk_var a
                       else neg (Logic.Term.mk_var a))))))
    else [ None ]
  in
  let h_terms =
    if Map.Poly.mem senv h_t then
      List.map bools ~f:(fun b -> Some (Logic.BoolTerm.mk_bool b))
    else [ None ]
  in
  List.exists p_terms ~f:(fun pt ->
      List.exists h_terms ~f:(fun ht ->
          let sub =
            Map.Poly.of_alist_exn
              (Option.to_list (Option.map pt ~f:(fun t -> (p_t, t)))
              @ Option.to_list (Option.map ht ~f:(fun t -> (h_t, t))))
          in
          Set.for_all (PCSP.Problem.formulas_of pcsp) ~f:(fun (uni, phi) ->
              let phi =
                Logic.ExtTerm.to_old_fml Map.Poly.empty uni
                  (Logic.Term.beta_reduction (Logic.ExtTerm.subst sub phi))
              in
              let phi =
                LogicOld.Formula.forall
                  (Map.Poly.to_alist
                  @@ Map.Poly.map uni ~f:Logic.ExtTerm.to_old_sort)
                  phi
              in
              match
                Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 2000)
                  (LogicOld.get_fenv ()) phi
              with
              | `Valid -> true
              | _ -> false)))

let has_fn pcsp = Map.Poly.mem (PCSP.Problem.senv_of pcsp) fn_t

(* the definition the step records for the removed witness, read as a model
   of the witness in the INPUT: the input with [FN_w := def] must be
   satisfiable exactly when the input is (the definition is a choice that
   works wherever some choice does), and [def] must be functional and total,
   both decided by Z3 *)
let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 2000)
      (LogicOld.get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let functional_total def =
  let app x y = Logic.Term.beta_reduction (Logic.Term.mk_apps def [ x; y ]) in
  let x = tv "fx" and y = tv "fy" and y2 = tv "fy2" in
  let b = Logic.BoolTerm.SBool in
  let uni = Map.Poly.of_alist_exn [ (x, b); (y, b); (y2, b) ] in
  let old t = Logic.ExtTerm.to_old_fml Map.Poly.empty uni t in
  let vx = Logic.Term.mk_var x and vy = Logic.Term.mk_var y
  and vy2 = Logic.Term.mk_var y2 in
  let functional =
    Logic.BoolTerm.imply_of
      (Logic.BoolTerm.and_of [ app vx vy; app vx vy2 ])
      (Logic.BoolTerm.eq_of b vy vy2)
  in
  let total = Logic.BoolTerm.exists [ (y, b) ] (app vx vy) in
  let fa vs t =
    LogicOld.Formula.forall
      (List.map vs ~f:(fun v -> (v, LogicOld.T_bool.SBool)))
      (old t)
  in
  valid (fa [ x; y; y2 ] functional) && valid (fa [ x ] total)

let sat_with_def s def =
  sat_restored
    (PCSP.Problem.subst (Map.Poly.singleton fn_t def) (problem s))

(* the mutant definition: the default an unconstrained functional predicate
   would get, [y = false] *)
let default_def =
  Logic.Term.mk_lambda
    [ (tv "dx", Logic.BoolTerm.SBool); (tv "dy", Logic.BoolTerm.SBool) ]
    (neg (Logic.Term.mk_var (tv "dy")))

let () =
  let rnd = Random.State.make [| 20261003 |] in
  let lit () = (List.random_element_exn ~random_state:rnd [ "x"; "y"; "y"; "z" ], Random.State.bool rnd) in
  let fired = ref 0 and agree = ref 0 and disagree = ref 0 and mutant = ref 0 in
  let def_ok = ref 0 and def_bad = ref 0 and def_mutant = ref 0 in
  for _ = 1 to 300 do
    let s =
      {
        head = Random.State.int rnd 3 = 0;
        body = List.random_element_exn ~random_state:rnd [ `None; `None; `X; `Z ];
        pures =
          List.init (1 + Random.State.int rnd 2) ~f:(fun _ ->
              List.init (1 + Random.State.int rnd 2) ~f:(fun _ ->
                  List.init (1 + Random.State.int rnd 2) ~f:(fun _ -> lit ())));
      }
    in
    let restored, removed = PCSP.Problem.restore_witness_universals (problem s) in
    let restored = PCSP.Problem.remove_unused_params restored in
    if not (has_fn restored) then (
      incr fired;
      let a = sat_input s and b = sat_restored restored in
      if Bool.equal a b then incr agree
      else (
        incr disagree;
        printf "  disagree: input %b restored %b\n" a b);
      if not (Bool.equal a (sat_mutant s)) then incr mutant;
      (match
         ( Map.Poly.find (PCSP.Problem.sol_for_eliminated_of restored) fn_t,
           removed )
       with
      | Some def, [ (pv, true) ] when Ident.tvar_equal pv fn_t ->
          if functional_total def && Bool.equal a (sat_with_def s def) then
            incr def_ok
          else (
            incr def_bad;
            printf "  definition fails: %s\n" (Logic.ExtTerm.str_of def))
      | _ ->
          incr def_bad;
          printf "  no definition recorded for the removed witness\n");
      if not (Bool.equal a (sat_with_def s default_def)) then incr def_mutant)
  done;
  check
    (sprintf
       "recorded definitions: %d functional, total and a model wherever the \
        input has one; %d not"
       !def_ok !def_bad)
    (!def_ok = !fired && !def_bad = 0);
  printf
    "  (the default [y = false] in its place is no model on %d random case(s))\n"
    !def_mutant;
  check "the default definition is caught as a mutant" (!def_mutant > 0);
  check
    (sprintf "random cases: fired on %d of 300, %d agree, %d disagree" !fired
       !agree !disagree)
    (!fired > 0 && !disagree = 0);
  printf "  (the mutant disagrees with the input on %d random case(s))\n" !mutant;
  (* the case that separates them: y must equal z for every z *)
  let s =
    {
      head = false;
      body = `None;
      pures = [ [ [ ("y", true); ("z", true) ]; [ ("y", false); ("z", false) ] ] ];
    }
  in
  let r =
    PCSP.Problem.remove_unused_params
      (fst (PCSP.Problem.restore_witness_universals (problem s)))
  in
  check "hand case: restored, unsat like the input, while the mutant says sat"
    ((not (has_fn r)) && (not (sat_input s)) && (not (sat_restored r))
    && sat_mutant s);
  (* never fires when the extra variable reaches R *)
  let s =
    {
      head = false;
      body = `Z;
      pures = [ [ [ ("y", true); ("z", true) ] ]; [ [ ("y", false) ] ] ];
    }
  in
  check "not restored when an extra variable of the pure part is in R"
    (has_fn
       (PCSP.Problem.remove_unused_params
          (fst (PCSP.Problem.restore_witness_universals (problem s)))));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
