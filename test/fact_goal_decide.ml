(* Does deciding a held atom from the problem's fact and goal clauses decide exactly what the
 * clauses force in EVERY model, and nothing that only satisfiability would license?
 *
 * The rule (the HoIce tool paper's post-extraction simplification): a fact clause
 * [forall x. Phi => P(a)] forces [P(v)] where it has an instance saying so, and a goal clause
 * [forall x. Phi /\ P(a1) /\ ... => false] forces [not P(v)].  The published test is the
 * satisfiability of [Phi /\ a = v]; here a clause holds when it holds in every model of the
 * theory, and the test differs in two places, each exercised below:
 *
 *   ground atom      the model only FINDS an instantiation; the answer is the clause's instance
 *                    there, accepted only when it is the unguarded unit -- so an open term in
 *                    [Phi] (a division by zero, an out-of-range sequence read) is never settled by
 *                    the model's choice for it;
 *   guarded atom     [forall p. c => P(t)] is decided by the VALIDITY of
 *                    [c => exists x. Phi /\ a = t].
 *
 * Cases: ground decided (fact, goal with two atoms identified, a fact whose premise reads a
 * sequence in range); guarded decided by validity; guarded where the query is satisfiable and
 * not valid (the published test would decide it: must not); ground over an open term (the
 * published test would decide it: must not); a question the solver may not return on (left
 * undecided); another predicate's atom (not asked).  For each "must not" the published test is
 * run too and shown to answer yes, so the case is not vacuous.
 *
 * Build and run with
 *   dune build test/fact_goal_decide.exe && ./_build/default/test/fact_goal_decide.exe *)

open Core
open Ast
open Ast.LogicOld
module FG = PCSatCommon.FactGoal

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
let ssrt = T_seq.mk_seq_sort isrt
let lsort s = Logic.ExtTerm.of_old_sort s
let pv = Ident.Pvar "P"
let qv = Ident.Pvar "Q"

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lsort isrt; Logic.BoolTerm.SBool ]);
      (Ident.Tvar "Q", Logic.Sort.mk_fun [ lsort isrt; Logic.BoolTerm.SBool ]);
    ]

let int n = T_int.mk_int (Z.of_int n)
let var n s = Term.mk_var (Ident.Tvar n) s
let x = var "x" isrt
let y = var "y" isrt
let s = var "s" ssrt
let papp t = Atom.mk_pvar_app pv [ isrt ] [ t ]

(* a clause is [phi \/ ps \/ not ns] *)
let clause vars ps ns phi =
  Clause.of_old_clause
    ( Map.Poly.of_alist_exn (List.map vars ~f:(fun (n, srt) -> (Ident.Tvar n, lsort srt))),
      Set.Poly.of_list ps,
      Set.Poly.of_list ns,
      phi )

let entry cl = Option.value_exn (FG.entry_of_clause exi_senv cl)
let fenv = Map.Poly.empty
let timeout = Some 2000

let discharge cond =
  match Z3Smt.Z3interface.check_sat ~id:None ~timeout fenv [ cond ] with
  | `Unsat -> `Unsat
  | `Sat _ -> (
      match Z3Smt.Z3interface.check_sat ~id:None ~timeout fenv [ Formula.mk_neg cond ] with
      | `Unsat -> `Sat
      | _ -> `Unknown)
  | _ -> `Unknown

let decide e atm = FG.decide ~id:None ~timeout ~discharge fenv exi_senv e atm
let ground t = ExAtom.PApp ((pv, [ isrt ]), [ t ])
let p1 = Ident.Tvar "$1"
let v1 = Term.mk_var p1 isrt
let guarded cond = ExAtom.PPApp ((Map.Poly.singleton p1 isrt, cond), ((pv, [ isrt ]), [ v1 ]))

(* the published test: is [c /\ Phi /\ a = t] satisfiable? *)
let published e atm =
  match (FG.core e atm, FG.parts_of_atom atm) with
  | Some (_, core), Some (_, _, cond, _) -> (
      match Z3Smt.Z3interface.check_sat ~id:None ~timeout fenv [ Formula.mk_and cond core ] with
      | `Sat _ -> true
      | _ -> false)
  | _ -> false

let is_instance_unit ~pos atm = function
  | FG.Instance (_, ex) ->
      let side = if pos then ex.ExClause.positive else ex.ExClause.negative in
      let other = if pos then ex.ExClause.negative else ex.ExClause.positive in
      Set.is_empty other
      && (match Set.to_list side with
         | [ a ] -> ExAtom.equal (ExAtom.normalize a) (ExAtom.normalize atm)
         | _ -> false)
  | _ -> false

let is_no = function FG.No -> true | _ -> false
let is_valid = function FG.Valid -> true | _ -> false
let is_undecided = function FG.Undecided -> true | _ -> false

(* what the witness checker does with a recorded [instance]: re-derive the clause's instance at
   the recorded substitution and find the example among it *)
let replays (e : FG.entry) = function
  | FG.Instance (sub, ex) ->
      let exs = ExClauseSet.of_subst ~discharge exi_senv (Clause.to_old_formula exi_senv e.clause) sub in
      Set.exists exs ~f:(fun ex' -> String.equal (ExClause.str_of ex') (ExClause.str_of ex))
  | _ -> false

let decided = function FG.Instance _ | FG.Valid -> true | FG.No | FG.Undecided -> false
let show a = FG.str_of_answer a

(* forall x. x >= 0 => P(x) *)
let fact_ge0 = entry (clause [ ("x", isrt) ] [ papp x ] [] (Formula.lt x (int 0)))

(* forall x y. x > 5 /\ y = x /\ P(x) /\ P(y) => false  -- two atoms of one predicate *)
let goal_gt5 =
  entry
    (clause [ ("x", isrt); ("y", isrt) ] [] [ papp x; papp y ]
       (Formula.or_of [ Formula.leq x (int 5); Formula.neq y x ]))

(* forall x s. len s = 2 /\ nth s 0 = x => P(x)  -- the read is in range wherever the premise holds *)
let fact_seq =
  entry
    (clause [ ("x", isrt); ("s", ssrt) ] [ papp x ] []
       (Formula.or_of
          [ Formula.neq (T_seq.mk_len isrt s) (int 2); Formula.neq (T_seq.mk_nth isrt s (int 0)) x ]))

(* forall x. x div 0 = 5 => P(x)  -- a division by zero, fixed by no theory *)
let fact_div0 =
  entry
    (clause [ ("x", isrt) ] [ papp x ] []
       (Formula.neq (T_int.mk_div Value.Euclidean x (int 0)) (int 5)))

(* forall x. nth <> 0 = x => P(x)  -- a read of the empty sequence *)
let fact_nth_empty =
  entry
    (clause [ ("x", isrt) ] [ papp x ] []
       (Formula.neq (T_seq.mk_nth isrt (T_seq.mk_empty isrt) (int 0)) x))

let () =
  print_endline "=== the clauses are classified";
  check "a one-head, no-body clause is a fact" Stdlib.(fact_ge0.role = FG.Fact);
  check "a two-atom, no-head clause of one predicate is a goal"
    (Stdlib.(goal_gt5.role = FG.Goal) && List.length goal_gt5.arg_lists = 2);
  check "a clause with a head and a body atom is neither"
    (Option.is_none
       (FG.entry_of_clause exi_senv (clause [ ("x", isrt) ] [ papp x ] [ papp x ] (Formula.mk_false ()))));
  check "a goal over two predicates is not one"
    (Option.is_none
       (FG.entry_of_clause exi_senv
          (clause [ ("x", isrt) ] [] [ papp x; Atom.mk_pvar_app qv [ isrt ] [ x ] ] (Formula.mk_false ()))));

  print_endline "=== ground atoms decided by an instance";
  let a3 = ground (int 3) in
  let r = decide fact_ge0 a3 in
  printf "     P(3) against the fact: %s\n" (show r);
  check "P(3) is decided positive by the fact, as the unit P(3)" (is_instance_unit ~pos:true a3 r);
  check "  its recorded substitution re-derives it from the clause" (replays fact_ge0 r);
  let r = decide fact_ge0 (ground (int (-1))) in
  check "P(-1) is not decided by the fact (no instance)" (is_no r);
  let a7 = ground (int 7) in
  let r = decide goal_gt5 a7 in
  printf "     P(7) against the two-atom goal: %s\n" (show r);
  check "P(7) is decided negative by the goal, both atoms identified" (is_instance_unit ~pos:false a7 r);
  check "  its recorded substitution re-derives it from the clause" (replays goal_gt5 r);
  check "P(2) is not decided by the goal" (is_no (decide goal_gt5 (ground (int 2))));
  let a4 = ground (int 4) in
  let r = decide fact_seq a4 in
  printf "     P(4) against the fact reading a sequence: %s\n" (show r);
  check "P(4) is decided positive by the in-range sequence read" (is_instance_unit ~pos:true a4 r);
  check "  its recorded substitution re-derives it from the clause" (replays fact_seq r);
  check "  (and its question mentions an open symbol, so the count's validity route would be refused)"
    (ClauseOld.interpretation_dependent (snd (Option.value_exn (FG.core fact_seq a4))));

  print_endline "=== guarded atoms decided by validity";
  let g1 = guarded (Formula.geq v1 (int 1)) in
  let r = decide fact_ge0 g1 in
  printf "     [$1 >= 1] P($1) against the fact: %s\n" (show r);
  check "[$1 >= 1] P($1) is decided positive by validity" (is_valid r);
  check "  the unit asserted is positive"
    (Set.length (FG.unit_of FG.Fact g1).ExClause.positive = 1);

  print_endline "=== nothing the published satisfiability test would decide unsoundly";
  let gm1 = guarded (Formula.geq v1 (int (-1))) in
  check "[$1 >= -1] P($1): the published test says yes (the hazard is real)" (published fact_ge0 gm1);
  let r = decide fact_ge0 gm1 in
  printf "     [$1 >= -1] P($1) against the fact: %s\n" (show r);
  check "[$1 >= -1] P($1) is NOT decided (satisfiable, not valid)" (not (decided r));
  check "P(3) with x div 0 = 5: the published test says yes" (published fact_div0 a3);
  let r = decide fact_div0 a3 in
  printf "     P(3) against the division-by-zero fact: %s\n" (show r);
  check "P(3) with x div 0 = 5 is NOT decided" (not (decided r));
  let a5 = ground (int 5) in
  check "P(5) with nth <> 0 = x: the published test says yes" (published fact_nth_empty a5);
  let r = decide fact_nth_empty a5 in
  printf "     P(5) against the empty-read fact: %s\n" (show r);
  check "P(5) with nth <> 0 = x is NOT decided" (not (decided r));

  print_endline "=== undecided is left alone";
  (* forall x. (forall t:seq. len t >= x) => P(x): its question binds a sequence *)
  let fact_quant =
    entry
      (clause [ ("x", isrt) ] [ papp x ] []
         (Formula.mk_neg
            (Formula.forall [ (Ident.Tvar "t", ssrt) ]
               (Formula.geq (T_seq.mk_len isrt (var "t" ssrt)) x))))
  in
  let q = Option.value_exn (FG.validity_query fact_quant g1) in
  check "  (its validity question is one the solver may not return on)"
    (Z3Smt.Z3interface.may_not_return q);
  let r = decide fact_quant g1 in
  printf "     [$1 >= 1] P($1) against the fact binding a sequence: %s\n" (show r);
  check "a question the solver may not return on leaves the atom undecided" (is_undecided r);
  let qa = ExAtom.PApp ((qv, [ isrt ]), [ int 3 ]) in
  check "another predicate's atom is not asked" (is_undecided (decide fact_ge0 qa));

  print_endline "=== the structured-only firing condition (fact_goal_clauses' structured_only)";
  let cls l = Set.Poly.of_list l in
  let lia = cls [ fact_ge0.clause; goal_gt5.clause ] in
  check "a problem over integers alone is not structured" (not (FG.structured_problem exi_senv lia));
  (* the resolver's gate ([FG.fires], what [decide_by_fact_goal] tests first):
     false means the pass returns before building an entry or asking anything *)
  check "  with the field on, the pass does not fire on it (asks nothing)"
    (not (FG.fires ~enabled:true ~structured_only:true exi_senv lia));
  check "  with the field off, it fires as before"
    (FG.fires ~enabled:true ~structured_only:false exi_senv lia);
  check "  with the pass off, it never fires"
    (not (FG.fires ~enabled:false ~structured_only:false exi_senv lia));
  check "  with the field on, it fires on a structured problem"
    (FG.fires ~enabled:true ~structured_only:true exi_senv (Set.add lia fact_seq.clause));
  check "a clause binding a sequence makes it structured"
    (FG.structured_problem exi_senv (Set.add lia fact_seq.clause));
  let a_srt = T_array.mk_array_sort isrt isrt in
  check "a clause binding an array makes it structured"
    (FG.structured_problem exi_senv
       (Set.add lia (clause [ ("x", isrt); ("a", a_srt) ] [ papp x ] []
          (Formula.neq (T_array.mk_select isrt isrt (var "a" a_srt) (int 0)) x))));
  let sv = Sort.SVar (Ident.Svar "elem") in
  check "a clause binding a variable of a forall-sort makes it structured"
    (FG.structured_problem exi_senv
       (Set.add lia (clause [ ("x", isrt); ("e", sv) ] [ papp x ] [] (Formula.mk_false ()))));
  let senv_with srt =
    Map.Poly.set exi_senv ~key:(Ident.Tvar "R")
      ~data:(Logic.Sort.mk_fun [ lsort srt; Logic.BoolTerm.SBool ])
  in
  check "an unknown with a forall-sort parameter makes it structured"
    (FG.structured_problem (senv_with sv) lia);
  check "an unknown with a sequence parameter makes it structured"
    (FG.structured_problem (senv_with ssrt) lia);
  check "an unknown with an array-of-arrays parameter makes it structured"
    (FG.structured_problem (senv_with (T_array.mk_array_sort isrt a_srt)) lia);
  check "an unknown over reals and integers only does not"
    (not (FG.structured_problem (senv_with T_real.SReal) lia));
  let box =
    Datatype.add_cons
      (Datatype.make "FgdBox" [ Datatype.mk_dt "FgdBox" [] ] Datatype.FDt)
      (Datatype.mk_cons "fgd_box" ~sels:[ Datatype.mk_sel "fgd_unbox" isrt ])
  in
  let box_srt = T_dt.SDT box in
  check "a clause binding a datatype variable makes it structured"
    (FG.structured_problem exi_senv
       (Set.add lia (clause [ ("x", isrt); ("b", box_srt) ] [ papp x ] [] (Formula.mk_false ()))));
  check "an unknown with a datatype parameter makes it structured"
    (FG.structured_problem (senv_with box_srt) lia);
  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
