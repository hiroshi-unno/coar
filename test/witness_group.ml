(* Does rule W ([FactGoal.wgroups_of_problem], [FactGoal.decide_witness]) decide
 * a head, or refute a problem, only where every solution agrees?
 *
 * A witness group is a set of clauses sharing their head and their functional
 * body atoms; the rule says the head holds at [v] when [exists x. head(x) = v
 * /\ forall y. \/_m (Phi_m /\ U(B_m))] is valid, [U] reading the other body
 * atoms through decided positive examples.
 *
 * Checked, on random problems over the Booleans where the solutions can be
 * enumerated (a functional unknown FN(x, y), an ordinary unknown p, a nullary
 * head H or none, and fact clauses p(c) that also serve as the decided
 * positives):
 * - whenever the rule answers valid for [H], every solution makes [H] true;
 *   for a group without a head, there is no solution;
 * - it fires on some of them;
 * - hand cases: the find_first shape (the case split over the witness's value
 *   covered by a parametric positive) is decided, and the same shape with the
 *   positive missing is not.
 * Mutation: the rule with the witness's value existential instead of
 * universal (the published satisfiability-style reading) is caught by the same
 * enumeration.
 *
 * Foreign members ([~foreign_heads]): the same enumeration with members whose
 * head is p(x) or p(y) and with negative facts (p(c) false, read as [L_p]);
 * whenever the rule answers valid, every solution agrees; it fires on some
 * case that needs a foreign member; and reading a foreign member without its
 * [L_p] conjunct is caught.  Hand case: the one-step existential [phi(p) =>
 * exists y. y <= 0 /\ phi(y)] with [p >= 1 => phi(p)] and [phi(p) => p >= 1]
 * is refuted, and is not without the goal clause's negative part.
 *
 * Build and run with
 *   dune build test/witness_group.exe && ./_build/default/test/witness_group.exe *)

open Core
open Ast
open Ast.LogicOld
module FactGoal = PCSatCommon.FactGoal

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

(* a member: a premise as a conjunction of literals over x, y; optional body
   atom p(x) or p(y) *)
type member = {
  lits : (string * bool) list;
  body : string option;
  fhead : string option;  (** a foreign head p(x) or p(y) instead of H *)
}

let fn_t = tv "FN_w"
let p_t = tv "p"
let h_t = tv "H"

let clause_of ~head m =
  let senv =
    Map.Poly.of_alist_exn
      [ (tv "x", Logic.BoolTerm.SBool); (tv "y", Logic.BoolTerm.SBool) ]
  in
  let ns =
    Logic.Term.mk_var_app fn_t [ bv "x"; bv "y" ]
    :: (match m.body with
       | Some z -> [ Logic.Term.mk_var_app p_t [ bv z ] ]
       | None -> [])
  in
  let ps =
    match m.fhead with
    | Some z -> [ Logic.Term.mk_var_app p_t [ bv z ] ]
    | None -> if head then [ Logic.Term.mk_var h_t ] else []
  in
  (* the pure part is the negated premise *)
  let phi =
    Logic.BoolTerm.or_of
      (List.map m.lits ~f:(fun (z, b) -> if b then neg (bv z) else bv z))
  in
  (senv, Set.Poly.of_list ps, Set.Poly.of_list ns, phi)

let exi_senv ~head =
  Map.Poly.of_alist_exn
    ([
       ( fn_t,
         Logic.Sort.mk_fun
           [ Logic.BoolTerm.SBool; Logic.BoolTerm.SBool; Logic.BoolTerm.SBool ] );
       (p_t, Logic.Sort.mk_fun [ Logic.BoolTerm.SBool; Logic.BoolTerm.SBool ]);
     ]
    @ if head then [ (h_t, Logic.BoolTerm.SBool) ] else [])

let fnpvs = Set.Poly.singleton fn_t

(* solutions by enumeration: f : B -> B, p a subset of B, H a Boolean *)
let solutions ?(nfacts = []) ~head members facts =
  let bools = [ false; true ] in
  List.concat_map [ 0; 1; 2; 3 ] ~f:(fun f ->
      List.concat_map [ 0; 1; 2; 3 ] ~f:(fun p ->
          List.filter_map (if head then bools else [ false ]) ~f:(fun h ->
              let fv x = f land (1 lsl if x then 1 else 0) <> 0 in
              let pv x = p land (1 lsl if x then 1 else 0) <> 0 in
              let facts_ok =
                List.for_all facts ~f:pv
                && List.for_all nfacts ~f:(fun c -> not (pv c))
              in
              let clause_ok m =
                List.for_all bools ~f:(fun x ->
                    List.for_all bools ~f:(fun y ->
                        let env = function "x" -> x | _ -> y in
                        let premise =
                          Bool.equal (fv x) y
                          && List.for_all m.lits ~f:(fun (z, b) ->
                              Bool.equal (env z) b)
                          && (match m.body with
                             | Some z -> pv (env z)
                             | None -> true)
                        in
                        (not premise)
                        ||
                        match m.fhead with
                        | Some z -> pv (env z)
                        | None -> head && h))
              in
              if facts_ok && List.for_all members ~f:clause_ok then Some h
              else None)))

let pos_of facts =
  List.map facts ~f:(fun c ->
      ( Ident.Pvar "p",
        Map.Poly.empty,
        Formula.mk_true (),
        [ T_bool.of_atom (if c then Atom.mk_true () else Atom.mk_false ()) ] ))

let h_atom = ExAtom.mk_papp (Ident.Pvar "H") [] []

let rule ?(foreign_heads = false) ?(nfacts = []) ~head members facts =
  let clauses =
    Set.Poly.of_list (List.map members ~f:(clause_of ~head))
  in
  let groups =
    FactGoal.wgroups_of_problem ~foreign_heads ~fnpvs (exi_senv ~head) clauses
  in
  (* the group of the first member, which has no foreign head *)
  let gkey = if head then Some (Ident.Pvar "H", []) else None in
  match
    List.filter groups ~f:(fun (g : FactGoal.wgroup) ->
        Stdlib.( = ) g.ghead gkey)
  with
  | [ g ] ->
      Some
        (FactGoal.decide_witness ~neg:(pos_of nfacts) ~id:None
           ~timeout:(Some 2000) (LogicOld.get_fenv ()) g (pos_of facts)
           (if head then Some h_atom else None))
  | _ -> None

(* the mutant for foreign members: their [L_p] conjunct dropped, i.e. a
   foreign member read as if its head were the group's; decided by
   enumeration like [mutant_says_forced] *)
let foreign_mutant_says_forced members facts =
  let bools = [ false; true ] in
  List.exists bools ~f:(fun x ->
      List.for_all bools ~f:(fun y ->
          List.exists members ~f:(fun m ->
              let env = function "x" -> x | _ -> y in
              List.for_all m.lits ~f:(fun (z, b) -> Bool.equal (env z) b)
              &&
              match m.body with
              | Some z -> List.mem facts (env z) ~equal:Bool.equal
              | None -> true)))

(* the mutant: the witness's value read existentially, as a satisfiability
   test would, decided here by enumeration *)
let mutant_says_forced members facts =
  let bools = [ false; true ] in
  List.exists bools ~f:(fun x ->
      List.exists bools ~f:(fun y ->
          List.exists members ~f:(fun m ->
              let env = function "x" -> x | _ -> y in
              List.for_all m.lits ~f:(fun (z, b) -> Bool.equal (env z) b)
              &&
              match m.body with
              | Some z -> List.mem facts (env z) ~equal:Bool.equal
              | None -> true)))

let () =
  let rnd = Random.State.make [| 20261003 |] in
  let rand_member () =
    {
      lits =
        List.filter_map [ "x"; "y" ] ~f:(fun z ->
            if Random.State.int rnd 3 = 0 then Some (z, Random.State.bool rnd)
            else None);
      body =
        (match Random.State.int rnd 3 with
        | 0 -> Some "x"
        | 1 -> Some "y"
        | _ -> None);
      fhead = None;
    }
  in
  let fired = ref 0 and wrong = ref 0 and mutant_wrong = ref 0 in
  for _ = 1 to 400 do
    let head = Random.State.int rnd 3 > 0 in
    let members = List.init (1 + Random.State.int rnd 3) ~f:(fun _ -> rand_member ()) in
    let facts =
      List.filter [ false; true ] ~f:(fun _ -> Random.State.bool rnd)
    in
    let sols = solutions ~head members facts in
    let forced = List.for_all sols ~f:Fn.id in
    (match rule ~head members facts with
    | Some FactGoal.Valid ->
        incr fired;
        if not forced then (
          incr wrong;
          printf "  wrong: head=%b facts=%d members=%d\n" head (List.length facts)
            (List.length members))
    | _ -> ());
    if mutant_says_forced members facts && not forced then incr mutant_wrong
  done;
  check
    (sprintf "random cases: valid on %d of 400, each forced in every solution (%d wrong)"
       !fired !wrong)
    (!wrong = 0 && !fired > 0);
  check
    (sprintf "mutation: the existential reading is wrong on %d case(s)" !mutant_wrong)
    (!mutant_wrong > 0)

(* foreign members over the Booleans: the first member has the group's head
   (H or none); the others may have a head p(x) or p(y) instead *)
let () =
  let rnd = Random.State.make [| 20261102 |] in
  let rand_member ~foreign =
    {
      lits =
        List.filter_map [ "x"; "y" ] ~f:(fun z ->
            if Random.State.int rnd 3 = 0 then Some (z, Random.State.bool rnd)
            else None);
      body =
        (match Random.State.int rnd 3 with
        | 0 -> Some "x"
        | 1 -> Some "y"
        | _ -> None);
      fhead =
        (if not foreign then None
         else
           match Random.State.int rnd 3 with
           | 0 -> Some "x"
           | 1 -> Some "y"
           | _ -> None);
    }
  in
  let fired = ref 0 and needs_foreign = ref 0 and wrong = ref 0 in
  let mutant_wrong = ref 0 in
  for _ = 1 to 400 do
    let head = Random.State.int rnd 3 > 0 in
    let members =
      rand_member ~foreign:false
      :: List.init (1 + Random.State.int rnd 3) ~f:(fun _ ->
          rand_member ~foreign:true)
    in
    let facts, nfacts =
      List.partition_map [ false; true ] ~f:(fun c ->
          if Random.State.bool rnd then First c else Second c)
    in
    let nfacts = List.filter nfacts ~f:(fun _ -> Random.State.bool rnd) in
    let sols = solutions ~nfacts ~head members facts in
    let forced = List.for_all sols ~f:Fn.id in
    (match rule ~foreign_heads:true ~nfacts ~head members facts with
    | Some FactGoal.Valid ->
        incr fired;
        if not forced then (
          incr wrong;
          printf "  wrong (foreign): head=%b facts=%d nfacts=%d members=%d\n"
            head (List.length facts) (List.length nfacts) (List.length members));
        (match rule ~foreign_heads:false ~nfacts ~head members facts with
        | Some FactGoal.Valid -> ()
        | _ -> incr needs_foreign)
    | _ -> ());
    if foreign_mutant_says_forced members facts && not forced then
      incr mutant_wrong
  done;
  check
    (sprintf
       "foreign members: valid on %d of 400 (%d only through a foreign member), \
        each forced in every solution (%d wrong)"
       !fired !needs_foreign !wrong)
    (!wrong = 0 && !needs_foreign > 0);
  check
    (sprintf "mutation: a foreign member without its L conjunct is wrong on %d case(s)"
       !mutant_wrong)
    (!mutant_wrong > 0)

(* the one-step existential over the integers, skolemised: phi(p) => exists y.
   y <= 0 /\ phi(y) is the goal member FN(p, y) /\ phi(p) /\ not (y <= 0) =>
   false and the foreign member FN(p, y) /\ phi(p) => phi(y); the fact clause
   p >= 1 => phi(p) and the goal clause phi(p) => p >= 1 give U and L *)
let () =
  let iv x = Logic.Term.mk_var (tv x) in
  let ii n = Logic.ExtTerm.mk_int (Z.of_int n) in
  let senv =
    Map.Poly.of_alist_exn [ (tv "p", Logic.IntTerm.SInt); (tv "y", Logic.IntTerm.SInt) ]
  in
  let fn = Logic.Term.mk_var_app fn_t [ iv "p"; iv "y" ] in
  let phi z = Logic.Term.mk_var_app p_t [ iv z ] in
  let c_goal =
    (senv, Set.Poly.empty, Set.Poly.of_list [ fn; phi "p" ], Logic.ExtTerm.leq_of (iv "y") (ii 0))
  in
  let c_step =
    (senv, Set.Poly.singleton (phi "y"), Set.Poly.of_list [ fn; phi "p" ], Logic.BoolTerm.mk_bool false)
  in
  let exi =
    Map.Poly.of_alist_exn
      [
        (fn_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
        (p_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
      ]
  in
  let s = Term.mk_var (tv "s") T_int.SInt in
  let part atom =
    (Ident.Pvar "p", Map.Poly.singleton (tv "s") T_int.SInt, Formula.mk_atom atom, [ s ])
  in
  let pos = [ part (T_int.mk_geq s (T_int.mk_int Z.one)) ] in
  let neg = [ part (T_int.mk_lt s (T_int.mk_int Z.one)) ] in
  let ask ~foreign_heads neg =
    match
      FactGoal.wgroups_of_problem ~foreign_heads ~fnpvs exi
        (Set.Poly.of_list [ c_goal; c_step ])
    with
    | [ g ] ->
        FactGoal.decide_witness ~neg ~id:None ~timeout:(Some 2000)
          (LogicOld.get_fenv ()) g pos None
    | _ -> FactGoal.Undecided
  in
  (* one result for two atoms with different inputs: FN(0, y) /\ FN(p, y) /\
     phi(0) /\ p >= 1 => false is satisfiable (FN(0) = 0, FN(p) = 1), and
     reading y as one value the witnesses give at once refuted it *)
  let senv_z = Map.Poly.set senv ~key:(tv "z") ~data:Logic.IntTerm.SInt in
  let c_shared =
    ( senv_z,
      Set.Poly.empty,
      Set.Poly.of_list
        [ Logic.Term.mk_var_app fn_t [ ii 0; iv "y" ]; fn; phi "z" ],
      Logic.BoolTerm.or_of
        [
          Logic.ExtTerm.lt_of (iv "p") (ii 1);
          Logic.ExtTerm.neq_of Logic.IntTerm.SInt (iv "z") (ii 0);
        ] )
  in
  check "one result shared by two witness atoms forms no group"
    (List.is_empty
       (FactGoal.wgroups_of_problem ~foreign_heads:true ~fnpvs exi
          (Set.Poly.singleton c_shared)));
  (* a result that feeds its own atom: FN(y, y) asks for a fixed point *)
  let c_self =
    ( senv,
      Set.Poly.empty,
      Set.Poly.singleton (Logic.Term.mk_var_app fn_t [ iv "y"; iv "y" ]),
      Logic.BoolTerm.mk_bool false )
  in
  check "a result feeding its own witness atom forms no group"
    (List.is_empty
       (FactGoal.wgroups_of_problem ~fnpvs exi (Set.Poly.singleton c_self)));
  check "one-step existential refuted through the foreign member"
    (Stdlib.( = ) (ask ~foreign_heads:true neg) FactGoal.Valid);
  check "not refuted without the goal clause's negative part"
    (not (Stdlib.( = ) (ask ~foreign_heads:true []) FactGoal.Valid));
  check "not refuted without foreign members"
    (not (Stdlib.( = ) (ask ~foreign_heads:false neg) FactGoal.Valid))

(* the find_first shape over the integers: FN(n, q) /\ (0 <= q < r => p(q))
   /\ ... => false with r = 4 fixed by the premise, split by the clausal form
   into (C1) not (0 <= q < r) and (C2) p(q); the decided positive
   [forall s. s < 4 => p(s)] covers the range *)
let () =
  let iv x = Logic.Term.mk_var (tv x) in
  let ii n = Logic.ExtTerm.mk_int (Z.of_int n) in
  let le a b = Logic.ExtTerm.leq_of a b and lt a b = Logic.ExtTerm.lt_of a b in
  let senv =
    Map.Poly.of_alist_exn
      [ (tv "n", Logic.IntTerm.SInt); (tv "r", Logic.IntTerm.SInt); (tv "q", Logic.IntTerm.SInt) ]
  in
  let fn = Logic.Term.mk_var_app fn_t [ iv "n"; iv "q" ] in
  let r_is_4 = Logic.ExtTerm.neq_of Logic.IntTerm.SInt (iv "r") (ii 4) in
  let c1 =
    ( senv,
      Set.Poly.empty,
      Set.Poly.singleton fn,
      Logic.BoolTerm.or_of
        [ r_is_4; Logic.BoolTerm.and_of [ le (ii 0) (iv "q"); lt (iv "q") (iv "r") ] ] )
  in
  let c2 =
    ( senv,
      Set.Poly.empty,
      Set.Poly.of_list [ fn; Logic.Term.mk_var_app p_t [ iv "q" ] ],
      r_is_4 )
  in
  let exi =
    Map.Poly.of_alist_exn
      [
        (fn_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
        (p_t, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]);
      ]
  in
  let groups = FactGoal.wgroups_of_problem ~fnpvs exi (Set.Poly.of_list [ c1; c2 ]) in
  let s = Term.mk_var (tv "s") T_int.SInt in
  let pos bound =
    [
      ( Ident.Pvar "p",
        Map.Poly.singleton (tv "s") T_int.SInt,
        Formula.mk_atom (T_int.mk_lt s (T_int.mk_int (Z.of_int bound))),
        [ s ] );
    ]
  in
  let ask pos =
    match groups with
    | [ g ] -> FactGoal.decide_witness ~id:None ~timeout:(Some 2000) (LogicOld.get_fenv ()) g pos None
    | _ -> FactGoal.Undecided
  in
  check "one group of two clauses" (List.length groups = 1);
  check "covered range refutes (p(s) for s < 4)"
    (Stdlib.( = ) (ask (pos 4)) FactGoal.Valid);
  check "a positive that misses q = 3 decides nothing"
    (not (Stdlib.( = ) (ask (pos 3)) FactGoal.Valid));
  check "no positive decides nothing" (not (Stdlib.( = ) (ask []) FactGoal.Valid));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
