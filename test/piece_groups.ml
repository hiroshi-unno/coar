(* Does the grouping of piece forms in the zero-unknown verdict keep its
 * contract?  With [group_piece_forms] set, the first forms of consecutive
 * pieces of one clause are asked as one question: each form renamed so that
 * the premise disjuncts the pieces repeat coincide, and the disjuncts common
 * to all factored out.  What must hold, each checked below on hand-built
 * clauses whose pieces repeat a premise that the piece preparation
 * skolemizes with different fresh names in each piece:
 *   - the renaming of each form is injective, leaves the clause's own free
 *     variables alone, and maps nothing onto a free variable of the form that
 *     it leaves unrenamed; applied to the form it gives the aligned form, and
 *     its inverse gives the form back;
 *   - the aligned forms share at least the premise's disjuncts literally,
 *     and more disjuncts than the unaligned forms do;
 *   - the grouped question is equivalent to the conjunction of the aligned
 *     forms (asked of Z3; an undecided answer is reported apart and is not a
 *     pass);
 *   - [prove_valid] with the switch on answers what it answers with the switch
 *     off, on a valid clause (proved by one grouped question) and on an
 *     invalid one (exactly [`Undecided]);
 *   - with [share_piece_simplify] set as well, the forms are grouped before
 *     their last simplification and the grouped question is simplified once:
 *     that question must be equivalent (asked of Z3) to the conjunction of
 *     the per-piece simplified first forms under the same renamings, on the
 *     groups of three clauses, and [prove_valid] must answer as without it;
 *   - with [contextual_ite_extra_form] set, on a clause whose first head has
 *     an [ite] its context decides, grouped and not: the questions asked are
 *     those asked with it off (the same number of grouped questions, every
 *     one still carrying the [ite]) followed by exactly one more, without
 *     the [ite]; a proof from that one is read; wherever a question asked
 *     with it off is proved, it is proved with it on and no more questions
 *     are asked; and a clause the rewrite does not change gets none.
 *
 * Build and run with
 *   dune build test/piece_groups.exe && ./_build/default/test/piece_groups.exe *)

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

let ask phi =
  if Z3Smt.Z3interface.may_not_return phi then `Unknown "not asked"
  else
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~fresh_solver:true
        ~id:None (get_fenv ())
        [ Formula.nnf_of (Formula.negate phi) ]
    with
    | `Unsat -> `Valid
    | `Sat model -> `Invalid model
    | res -> res

let check_valid name phi =
  match ask phi with
  | `Valid -> check name true
  | `Invalid _ -> check name false
  | _ ->
      incr undecided;
      printf "UND  %s\n" name

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let t = var "t" si
let u = var "u" si
let w = var "w" si
let s = var "s" si
let v = var "v" T_int.SInt
let fsort = T_array.mk_array_sort si T_bool.SBool
let f = var "F" fsort
let g = var "G" fsort

let read a i =
  Formula.eq (T_array.mk_select si T_bool.SBool a i) (T_bool.mk_true ())

let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b

(* [forall s. F s => G s], [exists v. F (unit v ++ t)] (a premise
   existential: a positive universal in negation normal form, which the
   preparation skolemizes afresh in every piece), [F t], [F u] *)
let premise =
  Formula.and_of
    [
      Formula.mk_forall [ (Ident.Tvar "s", si) ]
        (Formula.mk_imply (read f s) (read g s));
      Formula.mk_exists [ (Ident.Tvar "v", T_int.SInt) ]
        (read f (cat (unit v) t));
      read f t;
      read f u;
    ]

let clause heads = Formula.mk_imply premise (Formula.and_of heads)
let valid_clause = clause [ read g t; read g u; Formula.mk_or (read g t) (read f w) ]
let invalid_clause = clause [ read g t; read g w; read g u ]

let pieces_of c = Inst.pieces (Evaluator.simplify (Formula.nnf_of c))

let first_form piece =
  match Inst.piece_forms piece with
  | f :: _ -> Option.value_exn (Lazy.force f)
  | [] -> failwith "no form"

let () =
  Inst.skolemize_positive_universals_before_instantiation := true;
  let nnf = Evaluator.simplify (Formula.nnf_of valid_clause) in
  let keep = Formula.tvs_of nnf in
  let ps = Inst.pieces nnf in
  check "the valid clause splits into three pieces" (List.length ps = 3);
  let forms = List.map ps ~f:first_form in
  let f1 = List.hd_exn forms in
  let ref_keys = Inst.PieceGroups.ref_keys_of ~keep f1 in
  let aligned =
    List.map forms ~f:(fun fk ->
        (fk, Inst.PieceGroups.align_with_renaming ~keep ~ref_keys fk))
  in
  List.iteri aligned ~f:(fun k (fk, (gk, pairs)) ->
      let name what = sprintf "piece %d: %s" k what in
      let srcs = List.map pairs ~f:(fun (x, _, _) -> x) in
      let tgts = List.map pairs ~f:(fun (_, y, _) -> y) in
      check (name "the renaming is injective")
        (not (List.contains_dup tgts ~compare:Ident.tvar_compare));
      check (name "the clause's own variables are not renamed")
        (List.for_all srcs ~f:(fun x -> not (Set.mem keep x)));
      let unrenamed =
        Set.filter (Formula.tvs_of fk) ~f:(fun x ->
            not (List.mem srcs x ~equal:Ident.tvar_equal))
      in
      check (name "no target is a variable the renaming leaves")
        (List.for_all tgts ~f:(fun y -> not (Set.mem unrenamed y)));
      check (name "the renaming applied gives the aligned form")
        (Stdlib.( = ) gk
           (Formula.subst
              (Map.Poly.of_alist_exn
                 (List.map pairs ~f:(fun (x, y, srt) -> (x, Term.mk_var y srt))))
              fk));
      check (name "the inverse renaming gives the form back")
        (Stdlib.( = ) fk
           (Formula.subst
              (Map.Poly.of_alist_exn
                 (List.map pairs ~f:(fun (x, y, srt) -> (y, Term.mk_var x srt))))
              gk));
      if k > 0 then
        check (name "something is renamed") (not (List.is_empty pairs)));
  let disjs = List.map forms ~f:Formula.disjuncts_list_of in
  let adisjs =
    List.map aligned ~f:(fun (_, (gk, _)) -> Formula.disjuncts_list_of gk)
  in
  let common_of ds =
    List.fold (List.tl_exn ds) ~init:(List.hd_exn ds) ~f:Inst.PieceGroups.inter
  in
  let premise_disjuncts =
    List.length (Formula.disjuncts_list_of (Formula.nnf_of (Formula.mk_neg premise)))
  in
  check "aligned: the forms share more disjuncts than unaligned"
    (List.length (common_of adisjs) > List.length (common_of disjs));
  check "aligned: the forms share at least the premise's disjuncts"
    (List.length (common_of adisjs) >= premise_disjuncts);
  let common = common_of adisjs in
  let q = Inst.PieceGroups.question common adisjs in
  let conj = Formula.and_of (List.map aligned ~f:(fun (_, (gk, _)) -> gk)) in
  check_valid "the grouped question is equivalent to the aligned conjunction"
    (Formula.mk_iff q conj);
  (* the switch on and off answer alike *)
  let run on c =
    Inst.group_piece_forms := on;
    Inst.prove_valid ~enabled:true ~already_valid:(fun _ -> false) ~ask [ c ]
  in
  let asked0 = !Inst.group_questions_asked in
  let proved0 = !Inst.group_questions_proved in
  check "valid clause, switch off: Valid"
    (Stdlib.( = ) `Valid (run false valid_clause));
  check "valid clause, switch off: no grouped question"
    (!Inst.group_questions_asked = asked0);
  check "valid clause, switch on: Valid"
    (Stdlib.( = ) `Valid (run true valid_clause));
  check "valid clause, switch on: one grouped question, proved"
    (!Inst.group_questions_asked = asked0 + 1
    && !Inst.group_questions_proved = proved0 + 1);
  check "invalid clause, switch off: Undecided"
    (Stdlib.( = ) `Undecided (run false invalid_clause));
  check "invalid clause, switch on: Undecided"
    (Stdlib.( = ) `Undecided (run true invalid_clause));
  check "invalid clause: its grouped question was not proved"
    (!Inst.group_questions_proved = proved0 + 1);
  check "invalid clause: three pieces"
    (List.length (pieces_of invalid_clause) = 3);
  (* the shared simplification against the per-piece one *)
  let third_clause =
    clause [ read g u; Formula.mk_or (read g t) (read g w); read g t ]
  in
  List.iteri [ valid_clause; invalid_clause; third_clause ] ~f:(fun i c ->
      let name what = sprintf "clause %d, shared simplify: %s" i what in
      let nnf = Evaluator.simplify (Formula.nnf_of c) in
      let keep = Formula.tvs_of nnf in
      let firsts =
        List.map (Inst.pieces nnf) ~f:(fun piece ->
            let u, forms = Inst.piece_forms_with_first piece in
            let u = Lazy.force u in
            let f =
              match forms with
              | f :: _ -> Option.value_exn (Lazy.force f)
              | [] -> failwith "no form"
            in
            (u, f))
      in
      check (name "the first form is the unsimplified one simplified")
        (List.for_all firsts ~f:(fun (u, f) ->
             Stdlib.( = ) f (Evaluator.simplify u)));
      let ref_keys =
        Inst.PieceGroups.ref_keys_of ~keep (fst (List.hd_exn firsts))
      in
      let aligned =
        List.map firsts ~f:(fun (u, f) ->
            let gu, pairs =
              Inst.PieceGroups.align_with_renaming ~keep ~ref_keys u
            in
            let rho =
              Map.Poly.of_alist_exn
                (List.map pairs ~f:(fun (x, y, srt) -> (x, Term.mk_var y srt)))
            in
            (Formula.disjuncts_list_of gu, Formula.subst rho f))
      in
      let udisjs = List.map aligned ~f:fst in
      let common =
        List.fold (List.tl_exn udisjs) ~init:(List.hd_exn udisjs)
          ~f:Inst.PieceGroups.inter
      in
      check (name "the unsimplified forms share disjuncts")
        (not (List.is_empty common));
      let shared =
        Evaluator.simplify (Inst.PieceGroups.question common udisjs)
      in
      check_valid
        (name "equivalent to the per-piece simplified forms, renamed")
        (Formula.mk_iff shared (Formula.and_of (List.map aligned ~f:snd))));
  let run_shared c =
    Inst.share_piece_simplify := true;
    let r = run true c in
    Inst.share_piece_simplify := false;
    r
  in
  let asked1 = !Inst.group_questions_asked in
  let proved1 = !Inst.group_questions_proved in
  check "valid clause, shared simplify: Valid"
    (Stdlib.( = ) `Valid (run_shared valid_clause));
  check "valid clause, shared simplify: one grouped question, proved"
    (!Inst.group_questions_asked = asked1 + 1
    && !Inst.group_questions_proved = proved1 + 1);
  check "invalid clause, shared simplify: Undecided"
    (Stdlib.( = ) `Undecided (run_shared invalid_clause));
  (* the size bound on a grouped question ([group_question_max_nodes]): past
     it the question is not asked and the pieces are asked their own forms,
     so the answers are those with the bound absent; under it nothing changes *)
  let with_bound b c =
    Inst.group_question_max_nodes := b;
    let r = run true c in
    Inst.group_question_max_nodes := None;
    r
  in
  let asked2 = !Inst.group_questions_asked in
  let skipped2 = !Inst.group_questions_skipped in
  check "bound 0, valid clause: Valid"
    (Stdlib.( = ) `Valid (with_bound (Some 0) valid_clause));
  check "bound 0, valid clause: no grouped question asked, one skipped"
    (!Inst.group_questions_asked = asked2
    && !Inst.group_questions_skipped = skipped2 + 1);
  check "bound 0, invalid clause: Undecided"
    (Stdlib.( = ) `Undecided (with_bound (Some 0) invalid_clause));
  check "bound 0, invalid clause: no grouped question asked"
    (!Inst.group_questions_asked = asked2);
  let skipped3 = !Inst.group_questions_skipped in
  check "large bound, valid clause: Valid"
    (Stdlib.( = ) `Valid (with_bound (Some 1_000_000) valid_clause));
  check "large bound, valid clause: one grouped question asked, none skipped"
    (!Inst.group_questions_asked = asked2 + 1
    && !Inst.group_questions_skipped = skipped3);
  Inst.group_piece_forms := false;
  (* the contextual-ite form as an extra form ([contextual_ite_extra_form]):
     asked after every form asked without it, the grouped question included,
     and only when those fail.  The first head carries an [ite] its context
     decides: [k < 0 \/ k >= n \/ a[k] = ite (0 <= k < n) (x + k) (a[k] + 1)],
     where the guard is entailed wherever the last disjunct matters. *)
  let ii = T_int.SInt in
  let k = var "k" ii and n = var "n" ii and x = var "x" ii in
  let a = var "a" (T_array.mk_array_sort ii ii) in
  let sel i = T_array.mk_select ii ii a i in
  let ite_head =
    Formula.or_of
      [
        Formula.lt k (T_int.zero ());
        Formula.geq k n;
        Formula.eq (sel k)
          (T_bool.ifte
             (Formula.and_of [ Formula.geq k (T_int.zero ()); Formula.lt k n ])
             (T_int.mk_add x k)
             (T_int.mk_add (sel k) (T_int.one ())));
      ]
  in
  let ctx_clause = clause [ ite_head; read g t ] in
  (* every form asked, with a stub that proves the [nth] question, and every
     question that does not mention [k] (the first piece's, [G t]): so the
     second piece, the one with the [ite], is reached *)
  let mentions_k f = Set.mem (Formula.tvs_of f) (Ident.Tvar "k") in
  let asked_with ~extra ~group ~prove_at c =
    Inst.contextual_ite_extra_form := extra;
    Inst.group_piece_forms := group;
    let asked = ref [] in
    let r =
      Inst.prove_valid ~enabled:true ~already_valid:(fun _ -> false)
        ~ask:(fun f ->
          asked := f :: !asked;
          if
            (not (mentions_k f))
            || Option.equal Int.equal (Some (List.length !asked)) prove_at
          then
            `Valid
          else `Undecided)
        [ c ]
    in
    Inst.contextual_ite_extra_form := false;
    Inst.group_piece_forms := false;
    (r, List.rev !asked)
  in
  let has_ite = Evaluator.ctx_formula_has_ite in
  List.iter [ false; true ] ~f:(fun group ->
      let tag = if group then " (grouped)" else " (not grouped)" in
      let g0 = !Inst.group_questions_asked in
      let r_off, off = asked_with ~extra:false ~group ~prove_at:None ctx_clause in
      let g1 = !Inst.group_questions_asked in
      let r_on, on = asked_with ~extra:true ~group ~prove_at:None ctx_clause in
      let g2 = !Inst.group_questions_asked in
      check ("contextual extra form: both Undecided" ^ tag)
        (Stdlib.( = ) r_off `Undecided && Stdlib.( = ) r_on `Undecided);
      check ("contextual extra form: one more question than off" ^ tag)
        (List.length on = List.length off + 1);
      check ("contextual extra form: as many grouped questions as off" ^ tag)
        (g2 - g1 = g1 - g0 && ((not group) || g1 - g0 = 1));
      check ("contextual extra form: the ite's piece is reached" ^ tag)
        (List.exists off ~f:mentions_k);
      check
        ("contextual extra form: every question about the ite's piece asked \
          off keeps the ite"
        ^ tag)
        (List.for_all off ~f:(fun f -> (not (mentions_k f)) || has_ite f));
      check
        ("contextual extra form: on, the questions before the last keep the \
          ite, the last has none"
        ^ tag)
        (List.for_all (List.drop_last_exn on) ~f:(fun f ->
             (not (mentions_k f)) || has_ite f)
        && mentions_k (List.last_exn on)
        && not (has_ite (List.last_exn on)));
      (* proved by the extra form only: on proves, off does not *)
      let at = Some (List.length off + 1) in
      let r_on, _ = asked_with ~extra:true ~group ~prove_at:at ctx_clause in
      let r_off, _ = asked_with ~extra:false ~group ~prove_at:at ctx_clause in
      check ("contextual extra form: a proof by it is read" ^ tag)
        (Stdlib.( = ) r_on `Valid && Stdlib.( = ) r_off `Undecided);
      (* proved without it, at any question about the ite's piece: on proves
         by the same question, asking no more *)
      List.iteri off ~f:(fun i f ->
          if mentions_k f then
          let at = Some (i + 1) in
          let r_off, off' = asked_with ~extra:false ~group ~prove_at:at ctx_clause in
          let r_on, on' = asked_with ~extra:true ~group ~prove_at:at ctx_clause in
          check
            (sprintf "contextual extra form: proved off at question %d, so on%s"
               (i + 1) tag)
            (Stdlib.( = ) r_off `Valid && Stdlib.( = ) r_on `Valid
            && List.length off' = List.length on'));
      (* a clause the rewrite does not change gets no extra question *)
      let _, off = asked_with ~extra:false ~group ~prove_at:None invalid_clause in
      let _, on = asked_with ~extra:true ~group ~prove_at:None invalid_clause in
      check ("contextual extra form: nothing to rewrite, nothing added" ^ tag)
        (List.length on = List.length off));
  (* [lead_forms_before_grouping]: the forms before a piece's deep ones (here
     the matched-instance forms) asked before the deep first form is built.
     The verdict is the switch-off one with the solver; a piece a lead form
     proves joins no group; and no question is asked twice.  Checked with
     consecutive and with open grouping ([group_open_pieces]), which must
     list the pieces alike: the same verdicts and, the pieces here forming
     one family, the same questions in the same order.  On the open path the
     lead stage acts only with [lead_forms_under_open_grouping], which these
     checks set unless [open_lead] is false *)
  let run ?(open_ = false) ?(open_lead = true) ~lead ~matched ~ask c =
    Inst.group_open_pieces := open_;
    Inst.lead_forms_under_open_grouping := open_lead;
    Inst.lead_forms_before_grouping := lead;
    Inst.matched_instance_forms := matched;
    Inst.group_piece_forms := true;
    let asked = ref [] in
    let r =
      Inst.prove_valid ~enabled:true ~already_valid:(fun _ -> false)
        ~ask:(fun f ->
          asked := f :: !asked;
          ask f)
        [ c ]
    in
    Inst.lead_forms_before_grouping := false;
    Inst.lead_forms_under_open_grouping := false;
    Inst.matched_instance_forms := false;
    Inst.group_piece_forms := false;
    Inst.group_open_pieces := false;
    (r, List.rev !asked)
  in
  let repeats qs =
    let rec go = function
      | [] -> 0
      | q :: rest -> (if List.mem rest q ~equal:Stdlib.( = ) then 1 else 0) + go rest
    in
    go qs
  in
  List.iter [ false; true ] ~f:(fun open_ ->
  List.iter [ false; true ] ~f:(fun matched ->
      let tag =
        (if matched then " (matched forms on" else " (matched forms off")
        ^ if open_ then ", open groups)" else ")"
      in
      List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
        ~f:(fun (name, c) ->
          let r_off, _ = run ~open_ ~lead:false ~matched ~ask c in
          let r_on, _ = run ~open_ ~lead:true ~matched ~ask c in
          check (sprintf "lead forms: %s clause, same verdict%s" name tag)
            (Stdlib.( = ) r_off r_on);
          let stub _ = `Unknown "stub" in
          let _, q_und_off = run ~open_ ~lead:false ~matched ~ask:stub c in
          let _, q_und = run ~open_ ~lead:true ~matched ~ask:stub c in
          printf "     %s%s: questions off %d (repeated %d), on %d (repeated %d)\n"
            name tag (List.length q_und_off) (repeats q_und_off)
            (List.length q_und) (repeats q_und);
          (* the lead forms are asked once: on never repeats more than off,
             and asks no more questions than off plus one grouped question
             per piece it took out of a group (none here: nothing is proved) *)
          check (sprintf "lead forms: %s clause, no question asked twice more than off%s" name tag)
            (repeats q_und <= repeats q_und_off
            && List.length q_und <= List.length q_und_off));
      (* every question proved: with lead forms there, every piece is proved
         by one before grouping and no grouped question is asked *)
      let g0 = !Inst.group_questions_asked and l0 = !Inst.lead_forms_pieces_proved in
      let r, _ = run ~open_ ~lead:true ~matched ~ask:(fun _ -> `Valid) valid_clause in
      let g1 = !Inst.group_questions_asked and l1 = !Inst.lead_forms_pieces_proved in
      let n = List.length (pieces_of valid_clause) in
      check ("lead forms: all proved, Valid" ^ tag) (Stdlib.( = ) r `Valid);
      check
        ("lead forms: pieces proved before grouping exactly when lead forms exist"
        ^ tag)
        (if matched then l1 - l0 = n && g1 = g0 else l1 = l0)))
  ;
  (* open grouping lists the pieces as consecutive grouping does: with lead
     forms on, the same verdict and as many questions, under the solver and
     when nothing is decided (the questions themselves differ in their fresh
     names from one run to the next, so they are counted, not compared) *)
  List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
    ~f:(fun (name, c) ->
      let stub _ = `Unknown "stub" in
      List.iter [ ("solver", ask); ("stub", stub) ] ~f:(fun (how, a) ->
          let r_c, q_c = run ~open_:false ~lead:true ~matched:true ~ask:a c in
          let r_o, q_o = run ~open_:true ~lead:true ~matched:true ~ask:a c in
          printf "     %s clause, %s: questions consecutive %d, open %d\n" name
            how (List.length q_c) (List.length q_o);
          check
            (sprintf "lead forms: %s clause, %s, open = consecutive" name how)
            (Stdlib.( = ) r_c r_o && List.length q_c = List.length q_o)));
  (* only the first question proved: open grouping with lead forms proves
     the first piece by its lead form and leaves it out of every group, the
     lead stage then closing; the other pieces are grouped and asked, and
     that first question is not asked again *)
  List.iter [ false; true ] ~f:(fun open_ ->
      let tag = if open_ then " (open groups)" else " (consecutive groups)" in
      let first = ref true in
      let once _ =
        if !first then (
          first := false;
          `Valid)
        else `Unknown "stub"
      in
      let l0 = !Inst.lead_forms_pieces_proved in
      let r, qs = run ~open_ ~lead:true ~matched:true ~ask:once valid_clause in
      let l1 = !Inst.lead_forms_pieces_proved in
      printf "     first question proved%s: %d questions, %d piece(s) proved by lead forms\n"
        tag (List.length qs) (l1 - l0);
      check ("lead forms: one piece proved before grouping" ^ tag)
        (l1 - l0 = 1
        && Stdlib.( = ) r `Undecided
        && (match qs with
           | q :: rest -> not (List.mem rest q ~equal:Stdlib.( = ))
           | [] -> false)));
  (* [lead_forms_for_unasked_groups], open grouping, lead stage before
     grouping on as by default: a group whose question is past the bound has
     its members proved by their lead forms, asked as a stage of their own,
     with no lead form asked before grouping; a group within the bound is
     asked its grouped question first, exactly as with the switch off *)
  let run_unasked ?open_lead ~unasked ~bound ~ask c =
    Inst.lead_forms_for_unasked_groups := unasked;
    Inst.group_question_max_nodes := bound;
    let r = run ~open_:true ?open_lead ~lead:true ~matched:true ~ask c in
    Inst.lead_forms_for_unasked_groups := false;
    Inst.group_question_max_nodes := None;
    r
  in
  let counts () =
    ( !Inst.group_questions_asked,
      !Inst.group_questions_skipped,
      !Inst.lead_forms_pieces_proved,
      !Inst.lead_forms_unasked_proved )
  in
  let n = List.length (pieces_of valid_clause) in
  let a0, s0, b0, u0 = counts () in
  let r, qs = run_unasked ~unasked:true ~bound:(Some 0) ~ask:(fun _ -> `Valid) valid_clause in
  let a1, s1, b1, u1 = counts () in
  printf "     unasked groups, past the bound: %d questions, %d skipped, %d by lead forms\n"
    (List.length qs) (s1 - s0) (u1 - u0);
  check "unasked groups: past the bound, every member proved by a lead form"
    (Stdlib.( = ) r `Valid && a1 = a0 && s1 = s0 + 1 && b1 = b0
    && u1 - u0 = n && List.length qs = n);
  let r, qs = run_unasked ~unasked:true ~bound:None ~ask:(fun _ -> `Valid) valid_clause in
  let a2, s2, b2, u2 = counts () in
  let r', qs' = run_unasked ~unasked:false ~bound:None ~ask:(fun _ -> `Valid) valid_clause in
  let a3, _, b3, _ = counts () in
  printf "     unasked groups, within the bound: %d questions (switch off, lead before grouping: %d)\n"
    (List.length qs) (List.length qs');
  check "unasked groups: within the bound, the grouped question asked first, no lead stage"
    (Stdlib.( = ) r `Valid && a2 = a1 + 1 && s2 = s1 && b2 = b1 && u2 = u1
    && List.length qs = 1);
  check "unasked groups: the switch off still runs the lead stage before grouping"
    (Stdlib.( = ) r' `Valid && a3 = a2 && b3 - b2 = n);
  (* the verdicts are the switch-off ones under the solver, and under a stub
     that decides nothing the same number of questions is asked, none twice *)
  List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
    ~f:(fun (name, c) ->
      List.iter [ Some 0; None ] ~f:(fun bound ->
          let tag = if Option.is_some bound then "past the bound" else "no bound" in
          let r_off, _ = run_unasked ~unasked:false ~bound ~ask c in
          let r_on, _ = run_unasked ~unasked:true ~bound ~ask c in
          check (sprintf "unasked groups: %s clause, %s, same verdict" name tag)
            (Stdlib.( = ) r_off r_on);
          let stub _ = `Unknown "stub" in
          let _, q_off = run_unasked ~unasked:false ~bound ~ask:stub c in
          let _, q_on = run_unasked ~unasked:true ~bound ~ask:stub c in
          printf "     unasked groups, %s clause, %s: questions off %d (repeated %d), on %d (repeated %d)\n"
            name tag (List.length q_off) (repeats q_off) (List.length q_on)
            (repeats q_on);
          check
            (sprintf "unasked groups: %s clause, %s, as many questions, none repeated more" name tag)
            (List.length q_on = List.length q_off && repeats q_on <= repeats q_off)));
  (* [lead_forms_under_open_grouping] off (its default): the open path asks
     no lead stage, so with [lead_forms_before_grouping] on it asks exactly
     what it asks with that switch off -- the same verdict, the same number of
     questions, each of the same size in the same order (the questions
     differ only in fresh names from one run to the next), the same grouped
     questions and no piece proved before grouping -- under the solver, a
     stub deciding nothing, every question proved and only the first
     proved, within and past the grouping bound *)
  let sizes qs = List.map qs ~f:Formula.ast_size in
  let first_only () =
    let first = ref true in
    fun _ ->
      if !first then (
        first := false;
        `Valid)
      else `Unknown "stub"
  in
  List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
    ~f:(fun (name, c) ->
      List.iter [ None; Some 0 ] ~f:(fun bound ->
          List.iter
            [ ("solver", fun () -> ask);
              ("stub", fun () _ -> `Unknown "stub");
              ("all proved", fun () _ -> `Valid);
              ("first proved", first_only) ]
            ~f:(fun (how, mk) ->
              let tag =
                sprintf "%s clause, %s, %s" name how
                  (if Option.is_some bound then "past the bound" else "no bound")
              in
              Inst.group_question_max_nodes := bound;
              let counts () =
                ( !Inst.group_questions_asked,
                  !Inst.group_questions_skipped,
                  !Inst.lead_forms_pieces_proved,
                  !Inst.lead_forms_unasked_proved )
              in
              let a0, s0, b0, u0 = counts () in
              let r_dev, q_dev =
                run ~open_:true ~open_lead:false ~lead:false ~matched:true
                  ~ask:(mk ()) c
              in
              let a1, s1, b1, u1 = counts () in
              let r_def, q_def =
                run ~open_:true ~open_lead:false ~lead:true ~matched:true
                  ~ask:(mk ()) c
              in
              let a2, s2, b2, u2 = counts () in
              Inst.group_question_max_nodes := None;
              printf "     open lead stage off, %s: questions %d (lead before grouping off %d)\n"
                tag (List.length q_def) (List.length q_dev);
              check
                (sprintf "open lead stage off: %s, the questions of the open path without a lead stage" tag)
                (Stdlib.( = ) r_dev r_def
                && List.equal Int.equal (sizes q_dev) (sizes q_def)
                && a2 - a1 = a1 - a0 && s2 - s1 = s1 - s0
                && b2 = b1 && b1 = b0 && u2 = u1 && u1 = u0))));
  (* [lead_forms_for_unasked_groups] acts alike whether or not
     [lead_forms_under_open_grouping] is set *)
  List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
    ~f:(fun (name, c) ->
      List.iter [ Some 0; None ] ~f:(fun bound ->
          let tag = if Option.is_some bound then "past the bound" else "no bound" in
          List.iter
            [ ("solver", ask); ("stub", fun _ -> `Unknown "stub") ]
            ~f:(fun (how, a) ->
              let r_on, q_on =
                run_unasked ~open_lead:true ~unasked:true ~bound ~ask:a c
              in
              let r_off, q_off =
                run_unasked ~open_lead:false ~unasked:true ~bound ~ask:a c
              in
              check
                (sprintf "unasked groups: %s clause, %s, %s, independent of the open lead stage"
                   name tag how)
                (Stdlib.( = ) r_on r_off
                && List.equal Int.equal (sizes q_on) (sizes q_off)))));
  (* [lead_forms_open_min_nodes], open grouping: a group whose grouped
     question is past the bound is not asked and its members are asked their
     lead forms as a stage of their own; a group at or within the bound is
     asked as with the switch off; and while the bound is set no lead stage
     is asked before grouping, whether or not
     [lead_forms_under_open_grouping] is.  The bound is put just below and
     exactly at the size of the clause's grouped question, so the gate is
     seen to lead exactly the group past it. *)
  let run_gate ?(open_lead = false) ~gate ~ask c =
    Inst.lead_forms_open_min_nodes := gate;
    let r = run ~open_:true ~open_lead ~lead:true ~matched:true ~ask c in
    Inst.lead_forms_open_min_nodes := None;
    r
  in
  let counts () =
    ( !Inst.group_questions_asked,
      !Inst.lead_forms_open_gated_groups,
      !Inst.lead_forms_pieces_proved,
      !Inst.lead_forms_unasked_proved )
  in
  let n = List.length (pieces_of valid_clause) in
  (* the grouped question, asked alone when every question is proved *)
  let a0, g0, b0, u0 = counts () in
  let r, qs = run_gate ~gate:None ~ask:(fun _ -> `Valid) valid_clause in
  let a1, g1, b1, u1 = counts () in
  check "lead gate: off, one grouped question proves the clause"
    (Stdlib.( = ) r `Valid && List.length qs = 1 && a1 = a0 + 1 && g1 = g0
    && b1 = b0 && u1 = u0);
  let size = match qs with [ q ] -> Formula.ast_size q | _ -> 0 in
  printf "     lead gate: the grouped question has %d nodes over %d pieces\n" size n;
  (* just below the size: the group is led, its question not asked *)
  let r, qs = run_gate ~gate:(Some (size - 1)) ~ask:(fun _ -> `Valid) valid_clause in
  let a2, g2, b2, u2 = counts () in
  printf "     lead gate past the bound: %d questions, %d group(s) led, %d by lead forms\n"
    (List.length qs) (g2 - g1) (u2 - u1);
  check "lead gate: past the bound, the group led and every member proved by a lead form"
    (Stdlib.( = ) r `Valid && a2 = a1 && g2 = g1 + 1 && b2 = b1
    && u2 - u1 = n && List.length qs = n);
  (* at the size: the group is within the bound and asked as when off *)
  let r, qs = run_gate ~gate:(Some size) ~ask:(fun _ -> `Valid) valid_clause in
  let a3, g3, b3, u3 = counts () in
  check "lead gate: at the bound, the grouped question asked, nothing led"
    (Stdlib.( = ) r `Valid && List.length qs = 1 && a3 = a2 + 1 && g3 = g2
    && b3 = b2 && u3 = u2);
  (* with the gate set, the open lead stage before grouping is not read *)
  let r, qs =
    run_gate ~open_lead:true ~gate:(Some size) ~ask:(fun _ -> `Valid) valid_clause
  in
  let a4, g4, b4, u4 = counts () in
  check "lead gate: set, no lead stage before grouping even with the open lead switch"
    (Stdlib.( = ) r `Valid && List.length qs = 1 && a4 = a3 + 1 && g4 = g3
    && b4 = b3 && u4 = u3);
  (* the verdicts are the switch-off ones, under the solver, a stub deciding
     nothing and every question proved; when nothing is decided a gated run
     asks no question twice more than off and at most off's questions (the
     grouped question is the one it leaves out); and a bound the question is
     within asks exactly off's questions, also when only the first question
     is proved *)
  List.iter [ ("valid", valid_clause); ("invalid", invalid_clause) ]
    ~f:(fun (name, c) ->
      List.iter
        [ ("solver", fun () -> ask);
          ("stub", fun () _ -> `Unknown "stub");
          ("all proved", fun () _ -> `Valid);
          ("first proved", first_only) ]
        ~f:(fun (how, mk) ->
          let r_off, q_off = run_gate ~gate:None ~ask:(mk ()) c in
          let r_past, q_past = run_gate ~gate:(Some 0) ~ask:(mk ()) c in
          let r_within, q_within = run_gate ~gate:(Some Int.max_value) ~ask:(mk ()) c in
          printf "     lead gate, %s clause, %s: questions off %d, past %d, within %d\n"
            name how (List.length q_off) (List.length q_past) (List.length q_within);
          if not (String.equal how "first proved") then
            check (sprintf "lead gate: %s clause, %s, same verdict" name how)
              (Stdlib.( = ) r_off r_past && Stdlib.( = ) r_off r_within);
          if String.equal how "stub" then
            check
              (sprintf "lead gate: %s clause, %s, past the bound no question repeated more, no more asked" name how)
              (repeats q_past <= repeats q_off
              && List.length q_past <= List.length q_off);
          check
            (sprintf "lead gate: %s clause, %s, within the bound the questions of off" name how)
            (Stdlib.( = ) r_off r_within
            && List.equal Int.equal (sizes q_off) (sizes q_within))));
  printf "piece_groups: %d ok, %d failed, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
