(* Does the steered joint refinement (refine_rankings = Joint_steered k) keep
   the two properties its progress rests on, and are two mutants that break
   them caught?

   The steered refinement acts where no ranking contains the played
   counter-play's chain pairs.  It asks another resolution of the check's
   own clauses (the goal at the query's values), builds a ranking for it,
   selects the ranked side's terms with the decrease of every chain pair
   conjoined, and records the chain pairs of the play the selected terms make
   (at the model the selection ended at) among those every later ranking of
   the key must contain.  The installed strategy then beats the strategy it
   was refined against, because that play is a play of the check whose moves
   the strategy makes and whose pairs its ranking contains.

   Part 1, the pieces, on the stay-or-step-down game from the goal P(0):
   P(x) =mu x <= -1 \/ exists y. (y = x - d \/ y = x) /\ P(y), three visits
   (the root and two moves), the played resolution 0, 0, -d (its pair (0, 0)
   is in no well-founded relation), d in {1, 2, 3}, and rankings x + c for
   c in {2d, 2d + 5}.  For each:
   - [SkolemTerms.observed_resolution], asked for a resolution with no pair of
     equal states and not at the played states, returns one whose pairs the
     ranking contains;
   - the selection with that ranking's decrease and the state record returns
     a solution that, read off the solution alone (the Skolem constants'
     values and the keys' functions), satisfies the play's constraints and
     every pair's decrease at the model it ended at, is one resolution of the
     check's own clauses ([SkolemTerms.resolution_at]), and whose recorded
     end states give exactly the pairs read off the solution, all contained
     in the ranking;
   - mutant [drop_record] (no state record): no pair is recorded for the
     play the terms make, caught by the last check;
   - mutant [generalised] (the selection and the resolution asked on the
     clauses with the goal's 0 replaced by a free root, under the ranking
     x - (d - 1), which no resolution from 0 meets): the answer it returns
     is not a resolution of the check's own clauses (for d >= 2 the ranking
     does not even contain the own play's first step, so the strategy
     installed there loses from the goal).

   Part 2, end to end with [main.exe] (built, run from the repository root):
   MuStrat under config/solver/mustrat_joints.json with the audit variable
   on, on benchmarks/muCLP/simple/steer_generalised_goal_forall_valid.hes and
   steer_generalised_goal_valid.hes: the verdict is valid, and every audit
   line reports that the answer is a resolution of the check's own clauses,
   its ranking contains the pairs it ended at, and every ranking installed
   afterwards for the key contains every such pair and keeps it among the
   pairs later rankings must contain.  The forall input makes at least one
   joint answer.

   Build and run from the repository root with
     dune build main.exe test/joint_steered.exe \
       && ./_build/default/test/joint_steered.exe *)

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

(* the game's three visits [x0, y1, y2]: the root and the two moves *)
let visits = [ ("V0", "x0"); ("V1", "y1"); ("V2", "y2") ]

(* every chain pair of the skeleton: the visits lie on one path *)
let pair_names = [ ("V0", "V1"); ("V0", "V2"); ("V1", "V2") ]

let observer x =
  List.exists visits ~f:(fun (v, _) -> String.equal v (Ident.name_of_tvar x))

(* [phi ~own d]: the counter-play's constraints, the root at 0 when [own] *)
let phi ~own d =
  let step a b =
    Formula.or_of
      [
        Formula.eq (ivar b) (T_int.mk_sub (ivar a) (int d));
        Formula.eq (ivar b) (ivar a);
      ]
  in
  Formula.and_of
    ((if own then [ Formula.eq (ivar "x0") (int 0) ] else [])
    @ [ step "x0" "y1"; step "y1" "y2"; Formula.leq (ivar "y2") (int (-1)) ])

(*   not C_x0(x0) \/ not C_y1(y1) \/ not C_y2(y2)
     \/ (phi /\ K1(x0, y1) /\ K2(y1, y2) /\ V0(x0) /\ V1(y1) /\ V2(y2))  *)
let problem phi =
  let app p ts =
    Formula.mk_atom
    @@ Atom.mk_pvar_app (pv p) (List.map ts ~f:(fun _ -> T_int.SInt)) ts
  in
  let body =
    Formula.or_of
      [
        Formula.mk_neg (app "C_x0" [ ivar "x0" ]);
        Formula.mk_neg (app "C_y1" [ ivar "y1" ]);
        Formula.mk_neg (app "C_y2" [ ivar "y2" ]);
        Formula.and_of
          (phi
          :: app "K1" [ ivar "x0"; ivar "y1" ]
          :: app "K2" [ ivar "y1"; ivar "y2" ]
          :: List.map visits ~f:(fun (v, x) -> app v [ ivar x ]));
      ]
  in
  let uni_senv =
    Map.Poly.of_alist_exn [ (tv "x0", sint); (tv "y1", sint); (tv "y2", sint) ]
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map
         [
           ("K1", 2); ("K2", 2); ("C_x0", 1); ("C_y1", 1); ("C_y2", 1);
           ("V0", 1); ("V1", 1); ("V2", 1);
         ]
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
  let ta = rho (Term.mk_var a T_int.SInt)
  and tb = rho (Term.mk_var b T_int.SInt) in
  Logic.Term.mk_lambda
    [ (a, sint); (b, sint) ]
    (Logic.ExtTerm.of_old_formula
       (Formula.and_of
          [ Formula.geq ta (T_int.mk_add tb (int 1)); Formula.geq ta (int 0) ]))

let state_of observed v =
  List.Assoc.find observed (tv v) ~equal:Ident.tvar_equal

let dec_of lam observed =
  Formula.and_of
  @@ List.filter_map pair_names ~f:(fun (v, w) ->
      match (state_of observed v, state_of observed w) with
      | Some sv, Some sw -> MuStrat.JointWall.ranking_at lam (sv @ sw)
      | _ -> None)

let at observed states =
  Formula.and_of
  @@ List.filter_map observed ~f:(fun (v, ts) ->
      Option.map
        (List.Assoc.find states v ~equal:Ident.tvar_equal)
        ~f:(fun gs -> Formula.and_of (List.map2_exn ts gs ~f:Formula.eq)))

let irreflexive observed =
  Formula.and_of
  @@ List.filter_map pair_names ~f:(fun (v, w) ->
      match (state_of observed v, state_of observed w) with
      | Some sv, Some sw ->
          Some (Formula.mk_neg (Formula.and_of (List.map2_exn sv sw ~f:Formula.eq)))
      | _ -> None)

let ground_int t =
  match Evaluator.eval_term t with
  | Value.Int z -> Z.to_int z
  | _ -> failwith "not an integer"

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
  ground_int (Term.subst sub rhs)

let contains lam (a, b) =
  match MuStrat.JointWall.ranking_at lam [ int a; int b ] with
  | Some phi -> Evaluator.eval ~env:Map.Poly.empty phi
  | None -> false

(* the end model read off the solution alone: the constants' values with the
   moves equal to the keys' functions; the play's pairs there *)
let read_solution sol ~own ~d ~lam =
  let x0 = value_of sol "C_x0" [] in
  let y1 = value_of sol "K1" [ x0 ] and y2' = value_of sol "C_y2" [] in
  let y2 = value_of sol "K2" [ y1 ] in
  let env =
    Map.Poly.of_alist_exn
      (List.map [ ("x0", x0); ("y1", y1); ("y2", y2) ] ~f:(fun (x, v) ->
           (tv x, Value.Int (Z.of_int v))))
  in
  let pairs = [ (x0, y1); (x0, y2); (y1, y2) ] in
  ( value_of sol "C_y1" [] = y1
    && y2' = y2
    && Evaluator.eval ~env (phi ~own d)
    && List.for_all pairs ~f:(contains lam),
    pairs,
    sprintf "%d -> %d -> %d" x0 y1 y2 )

type outcome = {
  sol : (Ident.tvar, Logic.term) Map.Poly.t;
  recorded : (int * int) list;
  moved : (Ident.tvar * Term.t list) list;
}

(* one steered step: the resolution asked of [p] under [extra], then the
   selection at it under [lam], the record kept unless [drop_record] *)
let steer ~drop_record ~extra ~lam p =
  match MuStrat.Solver.SkolemTerms.observed_resolution ~observer ~extra p with
  | None -> Error "no resolution"
  | Some states -> (
      let recorded = ref None in
      let joint =
        {
          MuStrat.Solver.SkolemTerms.observer;
          dec = dec_of lam;
          at_m = (fun observed -> at observed states);
          record =
            (if drop_record then None
             else Some (fun ~start:_ ~moved -> recorded := Some moved));
        }
      in
      match MuStrat.Solver.SkolemTerms.solve ~joint p with
      | exception MuStrat.Solver.SkolemTerms.Shape_mismatch r -> Error r
      | sol, _, _ ->
          let moved = Option.value ~default:[] !recorded in
          let g v =
            Option.map (state_of moved v) ~f:(fun ts -> ground_int (List.hd_exn ts))
          in
          let recorded =
            List.filter_map pair_names ~f:(fun (v, w) ->
                match (g v, g w) with Some a, Some b -> Some (a, b) | _ -> None)
          in
          Ok ({ sol; recorded; moved }, states))

let () =
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
      let own = problem (phi ~own:true d) in
      let played =
        List.map visits ~f:(fun (v, _) ->
            (tv v, [ int (if String.equal v "V2" then -d else 0) ]))
      in
      List.iter [ 2 * d; (2 * d) + 5 ] ~f:(fun c ->
          let lam = ranking (fun t -> T_int.mk_add t (int c)) in
          let name = sprintf "step %d, ranking x + %d" d c in
          let extra observed =
            Formula.and_of
              [ irreflexive observed; Formula.mk_neg (at observed played) ]
          in
          (match steer ~drop_record:false ~extra ~lam own with
          | Error r -> fail (sprintf "%s: no steered answer (%s)" name r)
          | Ok (o, states) ->
              let g v = ground_int (List.hd_exn (Option.value_exn (state_of states v))) in
              let res_pairs = [ (g "V0", g "V1"); (g "V0", g "V2"); (g "V1", g "V2") ] in
              (if List.for_all res_pairs ~f:(contains lam) && g "V0" = 0 then
                 pass (sprintf "%s: resolution %d -> %d -> %d ranked" name
                         (g "V0") (g "V1") (g "V2"))
               else fail (sprintf "%s: resolution not ranked or not at 0" name));
              let met, pairs, s = read_solution o.sol ~own:true ~d ~lam in
              if met then pass (sprintf "%s: joint demand met (%s)" name s)
              else fail (sprintf "%s: joint demand NOT met (%s)" name s);
              if
                MuStrat.Solver.SkolemTerms.resolution_at own ~states:o.moved
                  o.sol
              then pass (sprintf "%s: a resolution of the own clauses" name)
              else fail (sprintf "%s: NOT a resolution of the own clauses" name);
              if
                List.equal
                  (fun (a, b) (c, e) -> a = c && b = e)
                  (List.sort ~compare:Stdlib.compare o.recorded)
                  (List.sort ~compare:Stdlib.compare pairs)
                && List.for_all o.recorded ~f:(contains lam)
              then pass (sprintf "%s: the play's pairs recorded" name)
              else fail (sprintf "%s: the play's pairs NOT recorded" name));
          (* mutant: the record dropped *)
          (match steer ~drop_record:true ~extra ~lam own with
          | Error r -> fail (sprintf "%s: drop_record gave nothing (%s)" name r)
          | Ok (o, _) ->
              let _, pairs, _ = read_solution o.sol ~own:true ~d ~lam in
              if
                List.for_all pairs ~f:(fun p ->
                    List.mem o.recorded p ~equal:Stdlib.( = ))
              then fail (sprintf "%s: drop_record NOT caught" name)
              else pass (sprintf "%s: drop_record caught" name)));
      (* mutant: the goal generalised, ranking x - 1 *)
      let gen = problem (phi ~own:false d) in
      (* x - (d - 1): met only by a resolution from a root above 0 *)
      let lam = ranking (fun t -> T_int.mk_sub t (int (d - 1))) in
      let name = sprintf "step %d, generalised goal, ranking x - %d" d (d - 1) in
      match
        steer ~drop_record:false ~extra:(dec_of lam) ~lam gen
      with
      | Error r -> fail (sprintf "%s: the mutant gave nothing (%s)" name r)
      | Ok (o, _) ->
          let _, _, s = read_solution o.sol ~own:false ~d ~lam in
          (* where d >= 2 the ranking does not even contain the own play's
             first step from 0, so the installed strategy loses from the
             goal *)
          let own_step_ranked = contains lam (0, -d) in
          if
            not
              (MuStrat.Solver.SkolemTerms.resolution_at own ~states:o.moved
                 o.sol)
          then
            pass
              (sprintf "%s: caught (%s is no play from 0; own first step %s)"
                 name s
                 (if own_step_ranked then "ranked" else "not ranked"))
          else fail (sprintf "%s: NOT caught (%s)" name s));
  (* Part 2: end to end *)
  let run input =
    let err = Filename_unix.temp_file "joint_steered" ".err" in
    let out = Filename_unix.temp_file "joint_steered" ".out" in
    let cmd =
      sprintf
        "COAR_MUSTRAT_STEER_AUDIT=1 timeout -s TERM 120 ./_build/default/main.exe \
         -c config/solver/mustrat_joints.json -p muclp %s > %s 2> %s"
        input out err
    in
    ignore (Sys_unix.command cmd : int);
    let answer =
      match In_channel.read_lines out with l :: _ -> l | [] -> "(none)"
    in
    let audit =
      List.filter (In_channel.read_lines err) ~f:(fun l ->
          String.is_prefix l ~prefix:"mustrat-steer-audit:")
    in
    Sys_unix.remove out;
    Sys_unix.remove err;
    (answer, audit)
  in
  List.iter
    [
      ("benchmarks/muCLP/simple/steer_generalised_goal_forall_valid.hes", true);
      ("benchmarks/muCLP/simple/steer_generalised_goal_valid.hes", false);
    ]
    ~f:(fun (input, needs_answer) ->
      let answer, audit = run input in
      let answers =
        List.count audit ~f:(String.is_substring ~substring:" answer ")
      in
      let fails = List.count audit ~f:(String.is_substring ~substring:"FAIL") in
      let unavailable =
        List.count audit ~f:(String.is_substring ~substring:"unavailable")
      in
      if String.is_prefix answer ~prefix:"valid" then
        pass (sprintf "%s: %s" input answer)
      else fail (sprintf "%s: answer %s, expected valid" input answer);
      if fails = 0 && unavailable = 0 && ((not needs_answer) || answers > 0) then
        pass
          (sprintf "%s: %d audit line(s), %d joint answer(s), none failed" input
             (List.length audit) answers)
      else
        fail
          (sprintf "%s: %d audit line(s), %d answer(s), %d FAIL, %d unavailable"
             input (List.length audit) answers fails unavailable));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
