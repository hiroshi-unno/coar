(* Does the validator's proof of a clause through instances keep its contract?
 * A candidate read back from sequence cells is a universal over a sequence's
 * positions, one per sequence, with a sentinel index [-1] at which a cell's
 * conjunct is fixed; substituted into a clause, those universals sit in the
 * premises (at negative polarity) and in the conclusion (at positive
 * polarity).  The validator first asks the clause's instantiated forms, each
 * of which must IMPLY the clause, and only then the unrewritten question.
 * What must hold, each checked below:
 *   - every form asked implies its piece once the form's fresh variables are
 *     quantified (asked of Z3; an undecided answer is reported apart);
 *   - on the composition clause [W s i t /\ W t i u => W s i u] under a
 *     two-cell sentinel candidate -- a clause the unrewritten question was not
 *     decided on -- the forms prove it valid: the premise universals are
 *     instantiated at the sentinel (an existential nested inside another
 *     included), the conclusion's universals are given fresh variables;
 *     and some form of every piece is proved by the retry of an undecided
 *     form (the explicit tactic of equivalences) alone, which the asker below
 *     also uses, so that these checks do not turn on how Z3's default
 *     strategy fares on a form;
 *     with [subst_definitions] the forms are asked with the variables their
 *     disequations define substituted away (each substituted form implies
 *     its form), and the composition is then proved with no solver asked:
 *     the simplifier closes its forms;
 *   - the same clause with the second write at another position is invalid
 *     and is not proved;
 *   - a conclusion's universal is never instantiated: on an invalid clause
 *     whose conclusion quantifies over positions, the proof says nothing;
 *   - [decide_clause] never returns a model of an instantiated form as a
 *     counterexample: its cheap refuters (the negation pinned at a form's
 *     model, then the bounded questions) are asked BEFORE the unrewritten
 *     question, and a refuter's counterexample is returned without asking it;
 *     when no refuter is satisfiable, the unrewritten question's answer is
 *     the answer, valid, counterexample or undecided; a counterexample is only
 *     ever one the clause's own negation gave;
 *   - with the equated candidates, an existential whose body singles out a
 *     value by an equation is instantiated at that value, and without them it
 *     is not.
 *   - on the frame clause [W s i t /\ 0 <= j < len s /\ j != i =>
 *     nth t j = nth s j], the witness checker's further forms
 *     ([frame_forms]: the store substituted for [t] from a disequation
 *     disjunct, reads split by index) each imply the form they come from and
 *     prove the clause; without the range premise, or with the store stated
 *     by an equation disjunct, nothing is proved.
 *
 * No benchmark can state this: the formulas are built from what a solving run
 * substitutes, so they are built here.
 *
 * Build and run with
 *   dune build test/seq_readback_inst.exe && ./_build/default/test/seq_readback_inst.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let check_valid name phi =
  match valid phi with
  | `Valid -> check name true
  | `Invalid -> check name false
  | `Undecided ->
      incr undecided;
      printf "UND  %s\n" name

(* the retry of an undecided form: the same question under the explicit
   tactic of equivalences, of which only an [unsat] is read *)
let valid_by_elimination form =
  match
    Z3Smt.Z3interface.check_sat_by_elimination ~timeout:5000 ~id:None
      (get_fenv ())
      [ Formula.nnf_of (Formula.negate form) ]
  with
  | `Unsat -> true
  | _ -> false

(* the asker the validator uses with [retry_undecided_readback_forms], less
   the budget's origin.  The retry keeps what is checked here independent of
   how Z3's default strategy fares on a form: on the composition clause's
   first form Z3 4.15.2 answers at once and Z3 5.1.0 times out at 20 s, while
   the retry decides it on both. *)
let ask form =
  if Z3Smt.Z3interface.may_not_return form then `Undecided
  else
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~fresh_solver:true
        ~id:None (get_fenv ())
        [ Formula.nnf_of (Formula.negate form) ]
    with
    | `Unsat -> `Valid
    | `Sat m -> `Invalid m
    | _ -> if valid_by_elimination form then `Valid else `Undecided

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let int n = T_int.mk_int (Z.of_int n)
let nth = T_seq.mk_nth T_int.SInt
let len = T_seq.mk_len T_int.SInt
let store = T_seq.mk_store T_int.SInt

(* The read-back of a two-cell candidate over W(s, i, t), in the shape the
   validator receives it: one universal per sequence, each ranging over the
   sequence's positions and the sentinel [-1], at which the cell of [t] makes
   its conjunct [false] and the cell of [s] leaves a fact about [i] alone. *)
let cand s i t =
  let j1 = var "j1" T_int.SInt and j2 = var "j2" T_int.SInt in
  let out j q =
    Formula.mk_and
      (Formula.neq j (int (-1)))
      (Formula.mk_or (Formula.geq j (len q)) (Formula.lt j (int 0)))
  in
  let cell j dflt f =
    Formula.eq (T_bool.mk_true ())
      (T_bool.ifte
         (Formula.eq j (int (-1)))
         (T_bool.of_formula dflt) (T_bool.of_formula f))
  in
  Formula.mk_forall [ (Ident.Tvar "j1", T_int.SInt) ]
  @@ Formula.mk_or
       (Formula.mk_forall [ (Ident.Tvar "j2", T_int.SInt) ]
       @@ Formula.or_of
            [
              Formula.eq t (store s i (int 0));
              out j2 t;
              Formula.mk_and
                (cell j2 (Formula.mk_false ()) (Formula.gt (nth t j2) (int 0)))
                (cell j1 (Formula.geq i (int 0)) (Formula.geq i (nth s j1)));
            ])
       (out j1 s)

(* every form of every piece implies its piece once its fresh variables are
   read as universals *)
let forms_imply name phi =
  List.iteri
    (Inst.pieces (Evaluator.simplify (Formula.nnf_of phi)))
    ~f:(fun k piece ->
      List.iteri (Inst.deep_forms ~equated:true piece) ~f:(fun l form ->
          let form = Lazy.force form in
          let fresh =
            Set.to_list
              (Set.diff
                 (Formula.term_sort_env_of form)
                 (Formula.term_sort_env_of piece))
          in
          check_valid
            (sprintf "%s: piece %d form %d implies its piece" name k l)
            (Formula.mk_imply (Formula.mk_forall_if_bounded fresh form) piece)))

(* with [subst_definitions], what is asked of a form is its substituted
   version, which must imply the form (and so, by the check above, its
   piece): [R(t)] implies [x != t \/ R(x)] in every model *)
let subst_forms_imply name phi =
  List.iteri
    (Inst.pieces (Evaluator.simplify (Formula.nnf_of phi)))
    ~f:(fun k piece ->
      List.iteri (Inst.deep_forms ~equated:true piece) ~f:(fun l form ->
          let form = Lazy.force form in
          let form' = Inst.substitute_form_definitions form in
          if not (phys_equal form' form) then
            let imp = Formula.mk_imply form' form in
            let name =
              sprintf "%s: piece %d form %d substituted implies the form" name
                k l
            in
            if valid_by_elimination imp then check name true
            else check_valid name imp))

(* an asker that asks no solver: a form is valid when it simplifies to
   [true], and undecided otherwise.  With [subst_definitions] the composition
   clause is proved by it, so that proof does not turn on any solver's search *)
let ask_simplifier form =
  if Formula.is_true (Evaluator.simplify form) then `Valid else `Undecided

let () =
  let s = var "s" si and t = var "t" si and u = var "u" si in
  let i = var "i" T_int.SInt in
  (* 1: the composition clause, valid under the candidate: the premises force
     t = store s i 0 and u = store t i 0 at the sentinel, and a store repeated
     at one position is the store (an out-of-range store is the identity) *)
  let comp =
    Evaluator.simplify
    @@ Formula.mk_imply (Formula.mk_and (cand s i t) (cand t i u)) (cand s i u)
  in
  forms_imply "composition" comp;
  subst_forms_imply "composition" comp;
  (* the retry alone proves the composition clause: some form of every piece
     is decided valid under the explicit tactic, whatever the default
     strategy answers *)
  check "composition: every piece proved by the retry alone"
    (List.for_all
       (Inst.pieces (Evaluator.simplify (Formula.nnf_of comp)))
       ~f:(fun piece ->
         List.exists
           (Inst.deep_forms ~equated:true (Inst.prepare_piece piece))
           ~f:(fun form -> valid_by_elimination (Lazy.force form))));
  check "composition: proved valid by its instances"
    (match Inst.prove_valid_deep ~ask comp with
    | `Valid -> true
    | `Unproved _ -> false);
  check "composition: decide_clause answers valid without the full question"
    (match
       Inst.decide_clause ~ask_form:ask
         ~ask_full:(fun () -> `Unknown "not to be asked")
         ~ask_pinned:(fun _ -> `Unknown "not to be asked")
         comp
     with
    | `Unsat -> true
    | _ -> false);
  check "composition, definitions substituted: some form is rewritten"
    (List.exists
       (Inst.pieces (Evaluator.simplify (Formula.nnf_of comp)))
       ~f:(fun piece ->
         List.exists (Inst.deep_forms ~equated:true piece) ~f:(fun form ->
             let form = Lazy.force form in
             not (phys_equal (Inst.substitute_form_definitions form) form))));
  check
    "composition, definitions substituted: proved valid by its instances, \
     no solver asked"
    (match
       Inst.prove_valid_deep ~subst_definitions:true ~ask:ask_simplifier comp
     with
    | `Valid -> true
    | `Unproved _ -> false);
  check
    "composition, definitions substituted: decide_clause answers valid \
     without the full question, no solver asked"
    (match
       Inst.decide_clause ~subst_definitions:true ~ask_form:ask_simplifier
         ~ask_full:(fun () -> `Unknown "not to be asked")
         ~ask_pinned:(fun _ -> `Unknown "not to be asked")
         comp
     with
    | `Unsat -> true
    | _ -> false);
  (* 1b: the second write at another position: invalid, and nothing may
     prove it *)
  let j = var "j" T_int.SInt in
  let wrong =
    Evaluator.simplify
    @@ Formula.mk_imply (Formula.mk_and (cand s i t) (cand t j u)) (cand s i u)
  in
  forms_imply "composition, other position" wrong;
  subst_forms_imply "composition, other position" wrong;
  check "composition, other position: not proved"
    (match Inst.prove_valid_deep ~ask wrong with
    | `Valid -> false
    | `Unproved _ -> true);
  check "composition, other position, definitions substituted: not proved"
    (match Inst.prove_valid_deep ~subst_definitions:true ~ask wrong with
    | `Valid -> false
    | `Unproved _ -> true);
  (* 2: a conclusion's universal is never instantiated.  Invalid: the premise
     fixes one position and the conclusion claims all of them; instantiating
     the conclusion's universal at the position the premise reads, as a
     premise's would be, makes it valid *)
  let head =
    Formula.mk_imply
      (Formula.gt (nth s (int 0)) (int 0))
      (Formula.mk_forall
         [ (Ident.Tvar "j", T_int.SInt) ]
         (Formula.or_of
            [
              Formula.lt j (int 0);
              Formula.geq j (len s);
              Formula.gt (nth s j) (int 0);
            ]))
  in
  forms_imply "conclusion forall" head;
  check "conclusion forall: not proved"
    (match Inst.prove_valid_deep ~ask head with
    | `Valid -> false
    | `Unproved _ -> true);
  check "conclusion forall, definitions substituted: not proved"
    (match Inst.prove_valid_deep ~subst_definitions:true ~ask head with
    | `Valid -> false
    | `Unproved _ -> true);
  (* 3: equated candidates *)
  let small =
    Formula.mk_or
      (Formula.mk_exists
         [ (Ident.Tvar "j", T_int.SInt) ]
         (Formula.mk_and
            (Formula.eq j (int (-1)))
            (Formula.gt (nth s j) (int 0))))
      (Formula.gt (nth s (int 3)) (int 0))
  in
  let small' = Inst.instantiate_int ~equated:true small in
  let reads_at_minus_one phi =
    not
      (Set.is_empty
         (Formula.filtered_terms_of phi ~f:(fun t ->
              Stdlib.( = ) t (nth s (int (-1))))))
  in
  check "equated: the existential is instantiated at -1"
    (reads_at_minus_one small');
  check "equated off: no instance at -1"
    (not (reads_at_minus_one (Inst.instantiate_int small)));
  check_valid "equated: instantiated implies original"
    (Formula.mk_imply small' small)

(* 4: the decision never reads a form's model as a counterexample.  The asks
   are stubs, so that each answer is the one the case needs: every form is
   refuted with the model "form", and the full question and the pinned check
   answer as the case says. *)
let () =
  let s = var "s" si in
  let phi =
    Formula.mk_imply
      (Formula.mk_forall
         [ (Ident.Tvar "j", T_int.SInt) ]
         (Formula.gt (nth s (var "j" T_int.SInt)) (int 0)))
      (Formula.gt (nth s (int 0)) (int 0))
  in
  let ask_form _ = `Invalid "form" in
  let decide ~full ~pinned ?bounded () =
    Inst.decide_clause ~ask_form
      ~ask_full:(fun () -> full)
      ~ask_pinned:pinned ?bounded phi
  in
  (* The refuters come first, so the full question decides only when no
     refuter is satisfiable; stubs where the full question says valid while a
     pinned negation is satisfiable would be inconsistent (a model of the
     pinned negation is a model of the clause's negation). *)
  check "decide: no refuter satisfiable, the full question's valid is the answer"
    (match decide ~full:`Unsat ~pinned:(fun _ -> `Unsat) () with
    | `Unsat -> true
    | _ -> false);
  check
    "decide: no refuter satisfiable, the full question's counterexample is the \
     answer"
    (match decide ~full:(`Sat "full") ~pinned:(fun _ -> `Unsat) () with
    | `Sat "full" -> true
    | _ -> false);
  check "decide: a refuter's counterexample is returned without the full question"
    (let asked = ref false in
     match
       Inst.decide_clause ~ask_form
         ~ask_full:(fun () ->
           asked := true;
           `Sat "full")
         ~ask_pinned:(fun _ -> `Sat "pinned")
         phi
     with
     | `Sat "pinned" -> not !asked
     | _ -> false);
  check "decide: undecided, the form's model not confirmed -> undecided"
    (match decide ~full:(`Unknown "u") ~pinned:(fun _ -> `Unsat) () with
    | `Unknown _ -> true
    | _ -> false);
  check "decide: undecided, the pinned check's model is the counterexample"
    (match
       decide ~full:(`Unknown "u")
         ~pinned:(fun m ->
           if String.equal m "form" then `Sat "pinned" else `Unsat)
         ()
     with
    | `Sat "pinned" -> true
    | _ -> false);
  check "decide: undecided, a bounded refutation is the counterexample"
    (match
       decide ~full:`Timeout
         ~pinned:(fun _ -> `Unsat)
         ~bounded:[ (fun () -> `Unsat); (fun () -> `Sat "bounded") ]
         ()
     with
    | `Sat "bounded" -> true
    | _ -> false)

(* 5: the frame constraint of a write, [W s i t /\ 0 <= j < len s /\ j != i
   => nth t j = nth s j], under the same candidate.  The candidate's
   sentinel instance says [t = store s i 0], so the form holds the disjunct
   [t != store s i 0] beside the conclusion's reads of [t]; the witness
   checker left that form undecided at 10 s.  [frame_forms] substitutes the
   store for [t] and splits the reads by index, which a solver decides.
   What must hold: every such form implies the form it came from; the frame
   clause is proved; the same clause without the range premise, and the
   clause with the premise's equation as a disjunct instead (so the store is
   NOT known to be [t] where the conclusion is false), are invalid and not
   proved. *)
let range_check_valid goal =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None (get_fenv ()) goal
  with
  | `Valid -> true
  | _ -> false

(* [hyp => concl], asked of Z3; where that is undecided -- as it is on any
   implication about [seq.store] over a sequence variable, whose expansion
   into [seq.extract] and [seq.++] this Z3 does not decide -- the same
   implication with every free sequence fixed to a literal of length 0 to 3,
   under which it does.  The second is evidence, not a proof, and its name
   says so; a counterexample of either kind fails the check. *)
let check_implies name hyp concl =
  let phi = Formula.mk_imply hyp concl in
  match valid phi with
  | `Valid -> check name true
  | `Invalid -> check name false
  | `Undecided ->
      let answers =
        List.map [ 0; 1; 2; 3 ] ~f:(fun length ->
            match PCSatCommon.SeqPin.strengthened_negation ~length [ phi ] with
            | None -> `Undecided
            | Some neg -> (
                match
                  Z3Smt.Z3interface.check_sat ~timeout:(Some 20000)
                    ~fresh_solver:true ~id:None (get_fenv ()) [ neg ]
                with
                | `Unsat -> `Valid
                | `Sat _ -> `Invalid
                | _ -> `Undecided))
      in
      if List.mem answers `Invalid ~equal:Stdlib.( = ) then check name false
      else if List.for_all answers ~f:(Stdlib.( = ) `Valid) then
        check (name ^ " (no counterexample up to length 3)") true
      else (
        incr undecided;
        printf "UND  %s\n" name)

let also =
  Inst.frame_forms ~entails:(Inst.range_entails ~check_valid:range_check_valid)

(* every frame form of every deep form of every piece implies that deep form *)
let frame_forms_imply name phi =
  List.iteri
    (Inst.pieces (Evaluator.simplify (Formula.nnf_of phi)))
    ~f:(fun k piece ->
      List.iteri (Inst.deep_forms ~equated:true piece) ~f:(fun l form ->
          let form = Lazy.force form in
          List.iteri (also form) ~f:(fun m f ->
              check_implies
                (sprintf "%s: piece %d form %d frame form %d implies the form"
                   name k l m)
                (Lazy.force f) form)))

let () =
  let s = var "s" si and t = var "t" si in
  let i = var "i" T_int.SInt and j = var "j" T_int.SInt in
  let in_range = [ Formula.leq (int 0) j; Formula.lt j (len s) ] in
  let frame premise =
    Evaluator.simplify
    @@ Formula.mk_imply
         (Formula.and_of (cand s i t :: premise))
         (Formula.eq (nth t j) (nth s j))
  in
  let good = frame (in_range @ [ Formula.neq j i ]) in
  forms_imply "frame" good;
  frame_forms_imply "frame" good;
  check "frame: proved valid by its instances and frame forms"
    (match Inst.prove_valid_deep ~also ~ask good with
    | `Valid -> true
    | `Unproved _ -> false);
  (* the sharp form: the sentinel instance alone, as the checker's form
     leaves it, with the store stated by a disequation disjunct *)
  let core =
    Formula.or_of
      [
        Formula.neq t (store s i (int 0));
        Formula.lt j (int 0);
        Formula.geq j (len s);
        Formula.eq j i;
        Formula.eq (nth t j) (nth s j);
      ]
  in
  check "frame core: a frame form is proved"
    (List.exists (also core) ~f:(fun f ->
         match ask (Lazy.force f) with `Valid -> true | _ -> false));
  List.iteri (also core) ~f:(fun m f ->
      check_implies
        (sprintf "frame core: frame form %d implies it" m)
        (Lazy.force f) core);
  (* without the range premise: an out-of-range read of the written
     sequence is not the original's, so the clause is invalid *)
  let no_range = frame [ Formula.neq j i ] in
  frame_forms_imply "frame, no range" no_range;
  check "frame, no range: not proved"
    (match Inst.prove_valid_deep ~also ~ask no_range with
    | `Valid -> false
    | `Unproved _ -> true);
  let no_range_core =
    Formula.or_of
      [
        Formula.neq t (store s i (int 0));
        Formula.eq j i;
        Formula.eq (nth t j) (nth s j);
      ]
  in
  List.iteri (also no_range_core) ~f:(fun m f ->
      check_implies
        (sprintf "frame core, no range: frame form %d implies it" m)
        (Lazy.force f) no_range_core);
  check "frame core, no range: no frame form is proved"
    (not
       (List.exists (also no_range_core) ~f:(fun f ->
            match ask (Lazy.force f) with `Valid -> true | _ -> false)));
  (* an equation as a disjunct is not substituted: [t = store s i 0 \/ ...]
     is invalid (t arbitrary where it is not the store) *)
  let eq_core =
    Formula.or_of
      [
        Formula.eq t (store s i (int 0));
        Formula.lt j (int 0);
        Formula.geq j (len s);
        Formula.eq j i;
        Formula.eq (nth t j) (nth s j);
      ]
  in
  check "frame core with an equation disjunct: no frame form is proved"
    (not
       (List.exists (also eq_core) ~f:(fun f ->
            match ask (Lazy.force f) with `Valid -> true | _ -> false)));
  List.iteri (also eq_core) ~f:(fun m f ->
      check_implies
        (sprintf
           "frame core with an equation disjunct: frame form %d implies it" m)
        (Lazy.force f) eq_core)

let () =
  printf "seq_readback_inst: %d ok, %d violations, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
