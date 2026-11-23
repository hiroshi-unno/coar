(* Does selection with a ranking fixed beforehand return terms that meet the
   joint demand at the model it ends at?

   The joint refinement keeps the states at the ranked predicate's visits as
   terms of the formula the terms are selected from, conjoins the decrease of
   every chain pair under the fixed ranking, and selects (model-guided
   selection, Farzan and Kincaid, IJCAI 2016).  Since each selection step
   preserves the formula, the final moved model satisfies the play's
   constraints and the decrease with the move equal to the selected term's
   value.  Checked here, from the returned solution alone: the moved model is
   read off the Skolem constants, the move off the key's function, and the
   constraints and the decrease are evaluated there.

   The problems are the stay-or-step game's one step: from a state [x >= 1]
   the move [y] is [x - k] or [x], the ranking is [x] or [2x + 1], and the
   selection is asked at the counter-play's states pinned where the play
   stayed ([y = x]).  A mutant that drops the decrease (the observers still
   present, the ranking not conjoined) must be caught: there the selection
   returns [y := x], which meets the constraints and not the decrease.

   The problems are built directly because the shape is produced several
   stages inside a strategy-synthesis run and no input states it. *)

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
let ivar s = Term.mk_var (tv s) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let sint = Logic.IntTerm.SInt

(*   not C_x(x) \/ not C_y(y) \/ (phi /\ K(x, y) /\ V1(x) /\ V2(y))  *)
let problem phi =
  let app p ts =
    Formula.mk_atom
    @@ Atom.mk_pvar_app (pv p) (List.map ts ~f:(fun _ -> T_int.SInt)) ts
  in
  let body =
    Formula.or_of
      [
        Formula.mk_neg (app "C_x" [ ivar "x" ]);
        Formula.mk_neg (app "C_y" [ ivar "y" ]);
        Formula.and_of
          [
            phi;
            app "K" [ ivar "x"; ivar "y" ];
            app "V1" [ ivar "x" ];
            app "V2" [ ivar "y" ];
          ];
      ]
  in
  let uni_senv = Map.Poly.of_alist_exn [ (tv "x", sint); (tv "y", sint) ] in
  let senv =
    Map.Poly.of_alist_exn
      (List.map
         [ ("K", 2); ("C_x", 1); ("C_y", 1); ("V1", 1); ("V2", 1) ]
         ~f:(fun (u, n) ->
           ( tv u,
             Logic.Sort.mk_fun
               (List.init n ~f:(fun _ -> sint) @ [ Logic.BoolTerm.SBool ]) )))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas
       ~params:(PCSP.Params.make ~kind_map senv)
       (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body))

(* a ranking [lambda (a, b). rho(a) >= rho(b) + 1 /\ rho(a) >= 0] *)
let ranking rho =
  let a = Ident.Tvar "ra" and b = Ident.Tvar "rb" in
  let ta = rho (Term.mk_var a T_int.SInt) and tb = rho (Term.mk_var b T_int.SInt) in
  Logic.Term.mk_lambda
    [ (a, sint); (b, sint) ]
    (Logic.ExtTerm.of_old_formula
       (Formula.and_of
          [ Formula.geq ta (T_int.mk_add tb (int 1)); Formula.geq ta (int 0) ]))

let state_of observed v =
  List.Assoc.find_exn observed (tv v) ~equal:Ident.tvar_equal

let joint ~drop_dec ~lam ~pin =
  {
    MuStrat.Solver.SkolemTerms.observer =
      (fun x -> List.mem [ "V1"; "V2" ] (Ident.name_of_tvar x) ~equal:String.equal);
    dec =
      (fun observed ->
        if drop_dec then Formula.mk_true ()
        else
          Option.value_exn
            (MuStrat.JointWall.ranking_at lam
               (state_of observed "V1" @ state_of observed "V2")));
    at_m =
      (fun observed ->
        Formula.and_of
          [
            Formula.eq (List.hd_exn (state_of observed "V1")) (int pin);
            Formula.eq (List.hd_exn (state_of observed "V2")) (int pin);
          ]);
    record = None;
  }

(* the body [t] of a function [lambda (.., r). r = t], with the parameters
   before the result set to [args] *)
let value_of sol k args =
  let params, body = Logic.Term.let_lam (Map.Poly.find_exn sol (tv k)) in
  let senv = Map.Poly.of_alist_exn params in
  let phi = Logic.ExtTerm.to_old_fml Map.Poly.empty senv body in
  let _, rhs, _ = Formula.let_eq phi in
  let sub =
    Map.Poly.of_alist_exn
      (List.map2_exn (List.drop_last_exn params) args ~f:(fun (x, _) v ->
           (x, int v)))
  in
  match Evaluator.eval_term (Term.subst sub rhs) with
  | Value.Int z -> Z.to_int z
  | _ -> failwith "not an integer"

(* Lemma: [m' |= phi /\ Dec] with the move equal to the selected term *)
let meets_joint sol ~phi ~lam =
  let x = value_of sol "C_x" [] and y = value_of sol "C_y" [] in
  let move = value_of sol "K" [ x ] in
  let env =
    Map.Poly.of_alist_exn
      [ (tv "x", Value.Int (Z.of_int x)); (tv "y", Value.Int (Z.of_int move)) ]
  in
  let dec =
    Option.value_exn (MuStrat.JointWall.ranking_at lam [ ivar "x"; ivar "y" ])
  in
  ( y = move && Evaluator.eval ~env phi && Evaluator.eval ~env dec,
    sprintf "x=%d y=%d K(x)=%d" x y move )

let solve ~drop_dec ~lam ~pin pfwcsp =
  match
    MuStrat.Solver.SkolemTerms.solve
      ~joint:(joint ~drop_dec ~lam ~pin)
      pfwcsp
  with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason -> Error reason
  | sol, _, _ -> Ok sol

let () =
  let rhos =
    [
      ("x", fun t -> t);
      ("2x+1", fun t -> T_int.mk_add (T_int.mk_mul (int 2) t) (int 1));
    ]
  in
  List.iter [ 1; 2; 3 ] ~f:(fun k ->
      List.iter rhos ~f:(fun (rname, rho) ->
          List.iter [ 1; 2; 4; 7 ] ~f:(fun pin ->
              let phi =
                Formula.and_of
                  [
                    Formula.geq (ivar "x") (int 1);
                    Formula.or_of
                      [
                        Formula.eq (ivar "y")
                          (T_int.mk_sub (ivar "x") (int k));
                        Formula.eq (ivar "y") (ivar "x");
                      ];
                  ]
              in
              let lam = ranking rho in
              let p = problem phi in
              let name =
                sprintf "step %d, ranking %s, pinned at x = y = %d" k rname pin
              in
              (match solve ~drop_dec:false ~lam ~pin p with
              | Error r -> fail (sprintf "%s: no joint selection (%s)" name r)
              | Ok sol -> (
                  match meets_joint sol ~phi ~lam with
                  | true, s -> pass (sprintf "%s: joint demand met (%s)" name s)
                  | false, s ->
                      fail (sprintf "%s: joint demand NOT met (%s)" name s)));
              (* the mutant: the decrease dropped *)
              match solve ~drop_dec:true ~lam ~pin p with
              | Error r ->
                  fail (sprintf "%s: the mutant gave nothing (%s)" name r)
              | Ok sol -> (
                  match meets_joint sol ~phi ~lam with
                  | false, s ->
                      pass (sprintf "%s: the mutant is caught (%s)" name s)
                  | true, s ->
                      fail
                        (sprintf "%s: the mutant is NOT caught (%s)" name s)))));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
