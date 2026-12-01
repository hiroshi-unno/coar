(* Does the determinization of a ground play's choices by losing relations
   keep its contract?

   MuStrat's guard alternative [refine_guards = Mk_determinize] re-decides which
   selected term each copy of an opponent key takes: the copies are chained,
   each offered every term of its key at its argument point, and the losing
   relations of the chain ([P_j] over the values chosen above node [j],
   holding where every remaining choice loses) are solved; the run takes at
   each node the first offered value its successor relation does not declare
   losing (Murphy and Kincaid, CAV 2024, Section 6).

   What is checked:
   - on random small ground problems (integer values, linear atoms under
     and/or), with forward propagation's least solution: the determinization
     answers exactly when some choice vector wins (by enumeration), the values
     it takes win, and they are the first winning vector in the nodes' order
     of preference (the least solution is the exact losing set, so the run
     never passes over a value that can still win);
   - under another solution of the same system -- the least one widened to
     declare losing every history off one fixed winning vector [w] -- the run
     takes [w]: any solution makes the run win, not only the least;
   - mutant: the run reading each node's own relation instead of its
     successor's is caught on some case;
   - through the selection ([SkolemTerms.solve] with [~labels]): two copies
     whose selected constants may differ but either of which serves both get
     one function and no guard, valid, also when the two copies sit at one
     argument point (where separation refuses); and two copies that need
     different values keep a valid guarded or ungrouped solution; and a copy
     the run moves to another value than its selected one takes its nullary
     unknown with it (one function, valid). *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s
let isort = Logic.IntTerm.SInt

let forward p =
  match PCSP.ForwardPropagate.solve p with
  | Ok (PCSP.Problem.Sat s) -> Some s
  | _ -> None

(* random formulas over y_0 .. y_(k-1), integers, small coefficients *)
let rand_atom rng k =
  let coeff () = Random.State.int rng 5 - 2 in
  let lhs =
    T_int.mk_sum (T_int.zero ())
      (List.init k ~f:(fun i ->
           T_int.mk_mul (T_int.mk_int (Z.of_int (coeff ())))
             (Term.mk_var (tv (sprintf "y_%d" i)) T_int.SInt)))
  in
  let c = T_int.mk_int (Z.of_int (Random.State.int rng 9 - 4)) in
  match Random.State.int rng 3 with
  | 0 -> Formula.leq lhs c
  | 1 -> Formula.geq lhs c
  | _ -> Formula.neq lhs c

let rec rand_formula rng k depth =
  if depth = 0 || Random.State.int rng 3 = 0 then rand_atom rng k
  else
    let l = List.init (2 + Random.State.int rng 2) ~f:(fun _ -> rand_formula rng k (depth - 1)) in
    if Random.State.bool rng then Formula.and_of l else Formula.or_of l

let eval_at phi values =
  let env =
    Map.Poly.of_alist_exn
      (List.mapi values ~f:(fun i v -> (tv (sprintf "y_%d" i), Value.Int (Z.of_int v))))
  in
  Evaluator.eval ~env phi

(* every choice vector, as index lists, in lexicographic order of indices *)
let rec vectors = function
  | [] -> [ [] ]
  | n :: rest ->
      List.concat_map (List.init n ~f:Fn.id) ~f:(fun i ->
          List.map (vectors rest) ~f:(fun v -> i :: v))

let random_cases () =
  let rng = Random.State.make [| 20261031 |] in
  let mismatches = ref 0 and checked = ref 0 and mutant_caught = ref false
  and alt_checked = ref 0 in
  for case = 1 to 150 do
    let k = 1 + Random.State.int rng 3 in
    let opts =
      List.init k ~f:(fun _ ->
          let m = 1 + Random.State.int rng 3 in
          List.dedup_and_sort ~compare:Int.compare
            (List.init m ~f:(fun _ -> Random.State.int rng 7 - 3))
          |> List.permute ~random_state:rng)
    in
    let phi_old = rand_formula rng k 2 in
    let phi = Logic.ExtTerm.of_old_formula phi_old in
    let nodes =
      List.mapi opts ~f:(fun i o ->
          {
            MuStrat.MkDetermGuards.result = tv (sprintf "y_%d" i);
            options = List.map o ~f:(fun v -> Logic.IntTerm.mk_int (Z.of_int v));
          })
    in
    let value_of idx = List.map2_exn opts idx ~f:List.nth_exn in
    let winning =
      List.filter (vectors (List.map opts ~f:List.length)) ~f:(fun idx ->
          eval_at phi_old (value_of idx))
    in
    incr checked;
    (match (MuStrat.MkDetermGuards.determinize ~solve:forward ~sort:isort ~phi nodes, winning) with
    | Ok idx, first :: _ ->
        if not (eval_at phi_old (value_of idx)) then (
          incr mismatches;
          fail (sprintf "case %d: the values taken do not win" case))
        else if not (List.equal Int.equal idx first) then (
          incr mismatches;
          fail (sprintf "case %d: not the first winning vector in preference order" case))
    | Error _, [] -> ()
    | Ok _, [] ->
        incr mismatches;
        fail (sprintf "case %d: an answer where no vector wins" case)
    | Error r, _ :: _ ->
        incr mismatches;
        fail (sprintf "case %d: no answer though a vector wins (%s)" case r));
    (* the mutant and the widened solution, on cases with a winning vector *)
    match winning with
    | [] -> ()
    | _ ->
        let pcsp, rels = MuStrat.MkDetermGuards.system ~sort:isort ~phi nodes in
        let least = Option.value_exn (forward pcsp) in
        (match
           MuStrat.MkDetermGuards.run ~labels:least ~rels:(List.drop rels 1 @ [ List.hd_exn rels ]) ~phi nodes
         with
        | Some idx when List.equal Int.equal idx (List.hd_exn winning) -> ()
        | _ -> mutant_caught := true);
        (* widen: theta(P_j)(v) := least(P_j)(v) \/ v <> w_<j, w the last winning vector *)
        let w = List.last_exn winning in
        let wv = List.map (value_of w) ~f:(fun v -> Logic.IntTerm.mk_int (Z.of_int v)) in
        let widened =
          Map.Poly.of_alist_exn
            (List.mapi rels ~f:(fun j p ->
                 let params = Logic.mk_fresh_sort_env_list (List.init j ~f:(fun _ -> isort)) in
                 let args = List.map params ~f:(fun (x, _) -> Logic.Term.mk_var x) in
                 let lam = Map.Poly.find_exn least p in
                 let off =
                   Logic.BoolTerm.or_of
                     (List.map2_exn args (List.take wv j) ~f:(fun a c ->
                          Logic.Term.mk_apps (Logic.ExtTerm.mk_int_neq ()) [ a; c ]))
                 in
                 ( p,
                   Logic.Term.mk_lambda params
                     (Logic.BoolTerm.or_of
                        [ Logic.Term.beta_reduction (Logic.Term.mk_apps lam args); off ]) )))
        in
        incr alt_checked;
        match MuStrat.MkDetermGuards.run ~labels:widened ~rels ~phi nodes with
        | Some idx when List.equal Int.equal idx w -> ()
        | _ -> fail (sprintf "case %d: under the widened solution the run did not take w" case)
  done;
  if !mismatches = 0 then
    pass (sprintf "%d random ground problems: answer iff a vector wins, the first winning vector taken" !checked);
  pass (sprintf "%d widened solutions: the run takes their one winning vector" !alt_checked);
  if !mutant_caught then pass "mutant (a node reading its own relation) caught"
  else fail "mutant (a node reading its own relation) not caught"

(* -- through the selection -- *)

(* not C_i(s_i) \/ ... \/ (phi /\ K$1(a_1, r_1) /\ K$2(a_2, r_2)), integer *)
let problem ~vars ~phi ~copies =
  let consts = List.map vars ~f:(fun s -> ("C_" ^ s, s)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ T_int.SInt ] [ Term.mk_var (tv s) T_int.SInt ])
  in
  let names = List.mapi copies ~f:(fun j _ -> sprintf "K$%d" (j + 1)) in
  let key_atoms =
    List.map2_exn names copies ~f:(fun name (a, r) ->
        Formula.mk_atom @@ Atom.mk_pvar_app (pv name) [ T_int.SInt; T_int.SInt ] [ a; r ])
  in
  let body = Formula.or_of (skolem_lits @ [ Formula.and_of (phi :: key_atoms) ]) in
  let uni_senv = Map.Poly.of_alist_exn (List.map vars ~f:(fun s -> (tv s, isort))) in
  let fsort n = Logic.Sort.mk_fun (List.init n ~f:(fun _ -> isort) @ [ Logic.BoolTerm.SBool ]) in
  let senv =
    Map.Poly.of_alist_exn
      (List.map names ~f:(fun n -> (tv n, fsort 2))
      @ List.map consts ~f:(fun (c, _) -> (tv c, fsort 1)))
  in
  let params = PCSP.Params.make ~kind_map:(Map.Poly.map senv ~f:(fun _ -> Kind.FN)) senv in
  ( List.map names ~f:tv,
    PCSP.Problem.normalize
    @@ PCSP.Problem.of_formulas ~params
         (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body)) )

let origin_of x =
  if String.is_prefix (Ident.name_of_tvar x) ~prefix:"K$" then Some (tv "K") else None

let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi = Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv @@ Logic.ExtTerm.subst sol phi in
      match Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (LogicOld.get_fenv ()) phi with
      | `Valid -> true
      | _ -> false)

let rec has_ite = function
  | Logic.Con (Logic.BoolTerm.IfThenElse, _) -> true
  | Logic.Var _ | Logic.Con _ -> false
  | Logic.App (t1, t2, _) -> has_ite t1 || has_ite t2
  | Logic.Bin (_, _, _, t, _) | Logic.TyApp (t, _, _) | Logic.TyLam (_, t, _) -> has_ite t
  | Logic.Let (_, _, t1, t2, _) -> has_ite t1 || has_ite t2

let notes_str notes =
  String.concat ~sep:" | " @@ List.map notes ~f:(fun (k, w) -> Ident.name_of_tvar k ^ ": " ^ w)

let v s = Term.mk_var (tv s) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let between t lo hi = Formula.and_of [ Formula.geq t (i lo); Formula.leq t (i hi) ]

let solve_with ~labels pfwcsp =
  if labels then MuStrat.SkolemTerms.solve ~origin_of ~labels:forward pfwcsp
  else MuStrat.SkolemTerms.solve ~origin_of pfwcsp

let case_one name ~a1 ~a2 =
  let copies, p =
    problem ~vars:[ "r1"; "r2" ]
      ~phi:(Formula.and_of [ between (v "r1") 0 10; between (v "r2") 0 10 ])
      ~copies:[ (i a1, v "r1"); (i a2, v "r2") ]
  in
  match (solve_with ~labels:true p, solve_with ~labels:false p) with
  | exception MuStrat.SkolemTerms.Shape_mismatch r -> fail (sprintf "%s: no solution (%s)" name r)
  | (sol, _, notes), (sep, _, sep_notes) ->
      if valid p sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      let fns = List.map copies ~f:(Map.Poly.find_exn sol) in
      let fn0 = List.hd_exn fns in
      if List.for_all fns ~f:(fun f -> Stdlib.(f = fn0)) && not (List.exists fns ~f:has_ite)
      then
        pass
          (sprintf "%s: one function, no guard [%s] (separation: %s [%s])" name (notes_str notes)
             (if List.exists (List.map copies ~f:(Map.Poly.find_exn sep)) ~f:has_ite then "guarded"
              else "unguarded")
             (notes_str sep_notes))
      else fail (sprintf "%s: not one unguarded function [%s]" name (notes_str notes))

let case_two () =
  let name = "two copies needing different values" in
  let copies, p =
    problem ~vars:[ "r1"; "r2" ]
      ~phi:(Formula.and_of [ Formula.eq (v "r1") (i 0); Formula.eq (v "r2") (i 5) ])
      ~copies:[ (i 0, v "r1"); (i 1, v "r2") ]
  in
  match solve_with ~labels:true p with
  | exception MuStrat.SkolemTerms.Shape_mismatch r -> fail (sprintf "%s: no solution (%s)" name r)
  | sol, _, notes ->
      if valid p sol then pass (sprintf "%s: the solution is valid [%s]" name (notes_str notes))
      else fail (name ^ ": the solution is not valid");
      let fns = List.map copies ~f:(Map.Poly.find_exn sol) in
      if List.exists fns ~f:has_ite then pass (name ^ ": combined by a guard")
      else fail (sprintf "%s: no guard [%s]" name (notes_str notes))

(* the selected terms differ (a constant at one copy, a term over the
   argument at the other) and the term over the argument may serve both:
   never more distinct functions than separation, always valid *)
let case_mixed () =
  let name = "a constant and a term over the argument" in
  let copies, p =
    problem ~vars:[ "x1"; "x2"; "r1"; "r2" ]
      ~phi:
        (Formula.and_of
           [ Formula.eq (v "x1") (i 4); Formula.eq (v "x2") (i 0); Formula.eq (v "r1") (i 4);
             Formula.geq (v "r2") (v "x2"); Formula.leq (v "r2") (T_int.mk_add (v "x2") (i 10)) ])
      ~copies:[ (v "x1", v "r1"); (v "x2", v "r2") ]
  in
  match (solve_with ~labels:true p, solve_with ~labels:false p) with
  | exception MuStrat.SkolemTerms.Shape_mismatch r -> fail (sprintf "%s: no solution (%s)" name r)
  | (sol, _, notes), (sep, _, sep_notes) ->
      let distinct s =
        List.length (List.dedup_and_sort ~compare:Stdlib.compare (List.map copies ~f:(Map.Poly.find_exn s)))
      in
      if valid p sol && distinct sol <= distinct sep then
        pass
          (sprintf "%s: valid, %d function(s) against separation's %d [%s] [separation: %s]" name
             (distinct sol) (distinct sep) (notes_str notes) (notes_str sep_notes))
      else fail (sprintf "%s: invalid or more functions than separation [%s]" name (notes_str notes))

(* a copy whose run value differs from its selected one: copies 1 and 2 are
   forced to 3, copy 3 may take anything in [3, 9] and the selection gives
   it some value; the preferred body (3, two copies) wins at copy 3 too, so
   the run moves copy 3 to 3.  Its result [r3] is a universal defined by the
   nullary unknown [C_r3], which must move with it: kept at the selected
   value, the atom [K$3(2, r3)] reads [old = 3] and the combination fails the
   validity check (one function expected, valid, and [C_r3] defined as 3) *)
let case_moved () =
  let name = "a copy moved to another value, with its nullary unknown" in
  let copies, p =
    problem ~vars:[ "r1"; "r2"; "r3" ]
      ~phi:
        (Formula.and_of
           [ Formula.eq (v "r1") (i 3); Formula.eq (v "r2") (i 3); between (v "r3") 3 9 ])
      ~copies:[ (i 0, v "r1"); (i 1, v "r2"); (i 2, v "r3") ]
  in
  match solve_with ~labels:true p with
  | exception MuStrat.SkolemTerms.Shape_mismatch r -> fail (sprintf "%s: no solution (%s)" name r)
  | sol, _, notes ->
      let fns = List.map copies ~f:(Map.Poly.find_exn sol) in
      let fn0 = List.hd_exn fns in
      let c3 =
        Logic.ExtTerm.str_of
          (Logic.Term.beta_reduction
             (Logic.Term.mk_apps (Map.Poly.find_exn sol (tv "C_r3"))
                [ Logic.Term.mk_var (tv "probe") ]))
      in
      if
        valid p sol
        && List.for_all fns ~f:(fun f -> Stdlib.(f = fn0))
        && not (List.exists fns ~f:has_ite)
      then pass (sprintf "%s: valid, one function, C_r3 := %s [%s]" name c3 (notes_str notes))
      else
        fail
          (sprintf "%s: invalid or not one unguarded function (C_r3 := %s) [%s]" name c3
             (notes_str notes))

let () =
  random_cases ();
  case_moved ();
  case_mixed ();
  case_one "two copies at two points" ~a1:0 ~a2:1;
  case_one "two copies at one point" ~a1:0 ~a2:0;
  case_two ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
