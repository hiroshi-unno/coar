(* Does the extended forward application of hypotheses
 * ([PCSatCommon.LemmaApplication.extended], behind
 * [zero_unknown.lemmas (Lemmas route Extended_route)]) keep its contract?
 *
 * The contract is [prove]'s: [true] only when the piece is valid, given a
 * [valid] (and an [outcome]) that answers [true] ([`Valid]) only on valid
 * formulas.  The extended route adds four steps, each of which must be exact
 * or must only choose which questions are asked:
 *   - [goal_pieces]: the conjunction of the pieces is equivalent to the
 *     formula (asked of Z3), only the disjunct holding a witness goal is
 *     split, and a formula without one is returned whole;
 *   - [case_questions]: the disjunction of the cases, with the fresh
 *     variables closed existentially, is equivalent to the disjunct;
 *   - [index_cases]: for each candidate, the disjunction of its three cases
 *     is equivalent to the disjunct (the fresh variable left free);
 *   - [fact_tiers]: every selection is a sub-list of the facts, and the
 *     last is the facts themselves;
 *   - [extension_candidates]: [h ++ [b]] is offered for a goal that reads its
 *     binder at a non-zero index as [b], before the element read at [0].
 * End to end, a miniature of a loop step whose witness extends the
 * invariant's history by one item: premises [len h = n + 1], [h[0] = 0],
 * [forall k. 0 <= k < n => h[k + 1] = h[k] + 1], [h[n] = a], [b = a + 1];
 * goal [exists g. len g = n + 2 /\ g[0] = 0 /\ g[n + 1] = b /\ forall k.
 * 0 <= k < n + 1 => g[k + 1] = g[k] + 1] (witness [h ++ [b]]) is proved
 * with the route extended (also as a conjunct of a piece, which is proved
 * conjunct by conjunct), and is not with it off (no candidate is built);
 * its twin with [b = a + 2] is not proved, alone or as a conjunct; with two
 * sequence laws ahead of the goal among the premises (the witness existential
 * a top-level disjunct, so nothing is split), the goal's hypothesis is still
 * tried first, the step proved and its twin not; a lying oracle proves the twin
 * (mutation), so the checks can fail.
 *
 * Build and run with
 *   dune build test/lemma_application_ext.exe && ./_build/default/test/lemma_application_ext.exe *)

open Core
open Ast
open Ast.LogicOld
module LA = PCSatCommon.LemmaApplication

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
let si = T_seq.SSeq isrt
let int n = T_int.mk_int (Z.of_int n)
let ivar n = Term.mk_var (Ident.Tvar n) isrt
let svar n = Term.mk_var (Ident.Tvar n) si
let cat a b = T_seq.mk_concat isrt a b
let unit e = T_seq.mk_unit isrt e
let len s = T_seq.mk_len isrt s
let nth s i = T_seq.mk_nth isrt s i
let between lo x hi = Formula.and_of [ Formula.leq lo x; Formula.lt x hi ]

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      Map.Poly.empty phi
  with
  | `Valid -> true
  | _ -> false

let outcome phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      Map.Poly.empty phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Unknown

let equivalent a b = valid (Formula.mk_iff a b)
let h = svar "h"
let n = ivar "n"
let a = ivar "a"
let b = ivar "b"

let chain s upto =
  let k = ivar "k" in
  Formula.mk_forall
    [ (Ident.Tvar "k", isrt) ]
    (Formula.mk_imply
       (between (int 0) k upto)
       (Formula.eq (nth s (T_int.mk_add k (int 1))) (T_int.mk_add (nth s k) (int 1))))

let goal =
  let g = svar "g" in
  Formula.mk_exists
    [ (Ident.Tvar "g", si) ]
    (Formula.and_of
       [
         Formula.eq (len g) (T_int.mk_add n (int 2));
         Formula.eq (nth g (int 0)) (int 0);
         Formula.eq (nth g (T_int.mk_add n (int 1))) b;
         chain g (T_int.mk_add n (int 1));
       ])

let step ~step_by =
  Formula.mk_imply
    (Formula.and_of
       [
         Formula.geq n (int 0);
         Formula.eq (len h) (T_int.mk_add n (int 1));
         Formula.eq (nth h (int 0)) (int 0);
         chain h n;
         Formula.eq (nth h n) a;
         Formula.eq b (T_int.mk_add a (int step_by));
       ])
    goal

let prove ?(extended = true) ?(valid = valid) ?(outcome = outcome)
    ?(trace = fun (_ : string lazy_t) -> ()) phi =
  LA.extended := extended;
  let r = LA.prove ~trace ~outcome ~usable:(fun _ -> true) ~valid phi in
  LA.extended := false;
  r

(* two laws over sequences, true in every model, put among the premises
   ahead of the goal: hypotheses of the negation (universals binding a
   sequence) that refute nothing here *)
let laws =
  let s = svar "s" and t = svar "t" in
  [
    Formula.mk_forall
      [ (Ident.Tvar "s", si); (Ident.Tvar "t", si) ]
      (Formula.eq (len (cat s t)) (T_int.mk_add (len s) (len t)));
    Formula.mk_forall
      [ (Ident.Tvar "s", si); (Ident.Tvar "t", si) ]
      (Formula.geq (len (cat s t)) (len s));
  ]

(* [step] with [laws] first among its premises: its witness existential is
   already a top-level disjunct, so [goal_pieces] splits nothing *)
let step_with_laws ~step_by =
  Formula.mk_imply
    (Formula.and_of
       (laws
       @ [
           Formula.geq n (int 0);
           Formula.eq (len h) (T_int.mk_add n (int 1));
           Formula.eq (nth h (int 0)) (int 0);
           chain h n;
           Formula.eq (nth h n) a;
           Formula.eq b (T_int.mk_add a (int step_by));
         ]))
    goal

(* the binder counts of the hypotheses the extended route tries, in order
   (the trace after its "goal pieces" line; the plain route's come before) *)
let extended_hyp_order phi =
  let lines = ref [] in
  let trace l = lines := Lazy.force l :: !lines in
  let r = prove ~trace phi in
  let after =
    List.drop_while (List.rev !lines) ~f:(fun l ->
        not (String.is_substring l ~substring:"goal pieces"))
  in
  ( r,
    List.filter_map after ~f:(fun l ->
        match
          String.chop_prefix l ~prefix:"lemma application: a hypothesis over "
        with
        | Some rest -> Some (String.prefix rest 1)
        | None -> None) )

let () =
  (* goal_pieces *)
  let p = ivar "p" and q = ivar "q" in
  let phi =
    Formula.or_of
      [
        Formula.and_of [ Formula.gt p (int 0); Formula.gt q (int 0) ];
        Formula.and_of
          [
            Formula.eq p q;
            Formula.mk_exists
              [ (Ident.Tvar "g", si) ]
              (Formula.eq (len (svar "g")) p);
          ];
      ]
  in
  let pieces = LA.goal_pieces phi in
  check "goal_pieces: two pieces, the witness goal's disjunct split"
    (List.length pieces = 2);
  check "goal_pieces: the conjunction of the pieces is equivalent"
    (equivalent phi (Formula.and_of pieces));
  let plain =
    Formula.or_of
      [ Formula.and_of [ Formula.gt p (int 0); Formula.gt q (int 0) ]; Formula.eq p q ]
  in
  check "goal_pieces: no witness goal, the formula whole"
    (match LA.goal_pieces plain with [ x ] -> phys_equal x plain | _ -> false);
  (* case_questions *)
  let k = ivar "kk" in
  let e =
    Formula.mk_exists
      [ (Ident.Tvar "kk", isrt) ]
      (Formula.and_of
         [
           between (int 0) k n;
           Formula.or_of
             [
               Formula.neq (nth h k) (int 1);
               Formula.lt (nth h (T_int.mk_add k (int 1))) (int 0);
               Formula.gt k (int 5);
             ];
         ])
  in
  let fresh, cases = LA.case_questions e in
  check "case_questions: three cases, one fresh variable"
    (List.length cases = 3 && List.length fresh = 1);
  let closed =
    Formula.mk_exists
      (List.map fresh ~f:(fun v -> (v, isrt)))
      (Formula.or_of cases)
  in
  check "case_questions: the cases are equivalent to the disjunct"
    (equivalent e closed);
  (* index_cases *)
  let kv = ivar "kf" in
  let e2 =
    Formula.and_of
      [
        between (int 0) kv (T_int.mk_add n (int 2));
        Formula.neq (nth (cat h (unit b)) kv) (int 7);
      ]
  in
  let ics = LA.index_cases ~fresh:[ Ident.Tvar "kf" ] e2 in
  check "index_cases: one candidate of three cases"
    (match ics with [ c ] -> List.length c = 3 | _ -> false);
  check "index_cases: each candidate's cases are equivalent to the disjunct"
    (List.for_all ics ~f:(fun c -> equivalent e2 (Formula.or_of c)));
  (* fact_tiers *)
  let facts =
    [ Formula.eq (len h) n; chain h n; chain (svar "other") n; Formula.gt a (int 0) ]
  in
  let tiers = LA.fact_tiers ~focus:(Set.Poly.singleton (Ident.Tvar "h")) facts e2 in
  check "fact_tiers: every selection a sub-list of the facts, the last the facts"
    (List.for_all tiers ~f:(fun t ->
         List.for_all t ~f:(fun f -> List.mem facts f ~equal:phys_equal))
    && match List.last tiers with
       | Some t -> List.equal phys_equal t facts
       | None -> false);
  check "fact_tiers: the first selection leaves out the unrelated chain"
    (match tiers with
    | t :: _ -> List.length t = 3
    | [] -> false);
  (* extension_candidates *)
  let g = Ident.Tvar "g" in
  let body =
    Formula.and_of
      [
        Formula.eq (nth (svar "g") (int 0)) (int 0);
        Formula.eq (nth (svar "g") (T_int.mk_add n (int 1))) b;
      ]
  in
  let cands =
    LA.extension_candidates
      ~free:(fun v -> not (Ident.tvar_equal v g))
      ~fact_phi:(Formula.eq (len h) n) g isrt body
  in
  check "extension_candidates: h ++ [b] first, then h ++ [0]"
    (List.equal Stdlib.( = ) cands [ cat h (unit b); cat h (unit (int 0)) ]);
  (* end to end *)
  check "step: proved with the route extended" (prove (step ~step_by:1));
  check "step: not proved with it off"
    (not (prove ~extended:false (step ~step_by:1)));
  check "step: proved as a conjunct of a piece"
    (prove (Formula.and_of [ Formula.geq (int 1) (int 0); step ~step_by:1 ]));
  check "step: twin (b = a + 2) not proved" (not (prove (step ~step_by:2)));
  check "step: twin as a conjunct of a piece not proved"
    (not (prove (Formula.and_of [ Formula.geq (int 1) (int 0); step ~step_by:2 ])));
  (* a witness existential that is already a top-level disjunct is the
     piece's goal: tried before the laws ahead of it *)
  let r, order = extended_hyp_order (step_with_laws ~step_by:1) in
  check "goal first: proved with laws ahead of the goal" r;
  check "goal first: the goal's hypothesis (one binder) is tried first"
    (match order with "1" :: _ -> true | _ -> false);
  check "goal first: twin (b = a + 2) not proved"
    (not (prove (step_with_laws ~step_by:2)));
  check "mutation: a lying oracle proves the twin"
    (prove ~valid:(fun _ -> true) ~outcome:(fun _ -> `Valid) (step ~step_by:2));
  (* the goal-first probe ([LA.goal_first_probe]): a short extended pass
     before the plain route, on a piece whose goal only the last
     witness-disjunct rule finds *)
  let probe ?(cap = 16) phi =
    let lines = ref [] in
    let trace l = lines := Lazy.force l :: !lines in
    let before = Atomic.get LA.questions_asked in
    LA.goal_first_probe := Some cap;
    let r =
      Exn.protect
        ~f:(fun () -> prove ~trace phi)
        ~finally:(fun () -> LA.goal_first_probe := None)
    in
    let has sub =
      List.exists !lines ~f:(fun l -> String.is_substring l ~substring:sub)
    in
    (r, Atomic.get LA.questions_asked - before, has)
  in
  let r, asked, has = probe (step_with_laws ~step_by:1) in
  check "probe: proved with laws ahead of the goal" r;
  check "probe: proved by the probe" (has "goal-first probe proved the piece");
  check "probe: within its 16 questions" (asked <= 16);
  let r, _, has = probe (step_with_laws ~step_by:2) in
  check "probe: twin (b = a + 2) not proved" (not r);
  check "probe: twin left by the probe, then the other routes"
    (has "goal-first probe left the piece");
  let r, _, has = probe ~cap:0 (step_with_laws ~step_by:1) in
  check "probe at 0 questions: left, then proved by the full route"
    (r && has "goal-first probe left the piece");
  let r, _, has = probe (step ~step_by:1) in
  check "probe: the step without laws proved" r;
  ignore has;
  (* a piece with no witness goal: the rule finds nothing, no probe *)
  let r, _, has =
    probe
      (Formula.mk_imply
         (Formula.and_of
            [ Formula.geq n (int 0); Formula.eq b (T_int.mk_add a (int 1)) ])
         (Formula.gt b a))
  in
  check "probe: a piece with no witness goal proved as before" r;
  check "probe: not tried where no goal came from the rule"
    (not (has "goal-first probe"));
  let _, _, has =
    let lines = ref [] in
    let trace l = lines := Lazy.force l :: !lines in
    let r = prove ~trace (step_with_laws ~step_by:1) in
    ( r,
      0,
      fun sub ->
        List.exists !lines ~f:(fun l -> String.is_substring l ~substring:sub) )
  in
  check "probe: off by default" (not (has "goal-first probe"));
  check "mutation: a lying oracle proves the twin in the probe"
    (LA.goal_first_probe := Some 16;
     Exn.protect
       ~f:(fun () ->
         prove ~valid:(fun _ -> true) ~outcome:(fun _ -> `Valid)
           (step_with_laws ~step_by:2))
       ~finally:(fun () -> LA.goal_first_probe := None));
  let policy =
    LA.
      {
        extended = true;
        goal_first_probe = Some 7;
        offer_read_maps = true;
        offer_map_lengths = false;
        retry_with_laws = true;
        keep_after_fact = false;
        index_universals = true;
        trace_disjuncts = false;
        skip_redundant = true;
        partial_index_instances = false;
        extract_reads = true;
        fork_unreturning = false;
        remember_outcomes = true;
      }
  in
  LA.set_policy policy;
  check "policy: all configured fields installed together"
    (Option.value_map (LA.configured_policy ()) ~default:false ~f:(fun p ->
         Poly.equal p policy));
  check "policy: child inherits the complete record"
    (Poly.equal (Domain.join (Domain.spawn LA.configured_policy)) (Some policy));
  check "policy: child update does not change parent"
    (let child =
       Domain.spawn (fun () ->
           LA.set_policy { policy with extended = false; offer_read_maps = false })
     in
     Domain.join child;
     Poly.equal (LA.configured_policy ()) (Some policy));
  LA.with_extended false (fun () ->
      check "policy: nested extended override preserves siblings"
        ((not (LA.extended_enabled ())) && LA.offer_read_maps_enabled ())) ;
  check "policy: nested extended override restores"
    (LA.extended_enabled () && LA.offer_read_maps_enabled ());
  LA.question_cap_override := None;
  (try LA.with_question_cap_override (Some 3) (fun () -> raise Exit)
   with Exit -> ());
  check "policy: exceptional question-cap override restores"
    (Option.is_none (LA.current_question_cap_override ()));
  let counters =
    LA.
      [ questions_asked; pieces_tried; pieces_proved; read_map_offers;
        map_length_offers; law_retries; questions_reused; instances_skipped;
        outcomes_remembered ]
  in
  let before = List.map counters ~f:Atomic.get in
  let workers =
    List.init 8 ~f:(fun _ ->
        Domain.spawn (fun () ->
            for _ = 1 to 2_500 do
              List.iter counters ~f:Atomic.incr
            done))
  in
  List.iter workers ~f:Domain.join;
  check "diagnostic counters: exact concurrent aggregate"
    (List.for_all2_exn counters before ~f:(fun counter old ->
         Atomic.get counter - old = 20_000));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
