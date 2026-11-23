(* Does the alpha-normalised key of a validity question identify exactly the
 * questions that differ by a renaming of their variables?
 *
 * The predicate eliminator records the answer of each validity question it
 * asks.  [ValidKey.alpha] keys a question up to the order of its disjuncts,
 * the order of each quantifier block and an injective renaming of its
 * variables, free and bound; validity is a property of the universal
 * closure, which none of those changes.  Checked here:
 *   - two alpha-variants, disjuncts listed in another order and the names
 *     chosen so that sorting by name would order them differently, get one
 *     key (and the order-only key [ValidKey.plain] tells them apart, so the
 *     case is not vacuous);
 *   - two questions that are not variants get two keys: one identifying two
 *     variables, one changing a variable's sort, one changing which variable
 *     is bound;
 *   - the key is stable: renaming a question in several ways, and keying the
 *     disjunction of a key again, gives the same key.
 *
 * And the eliminator's caps on the sequence-axiom fallback: with
 * [seq_axiom_fallback_once] a repeat under no more budget asks none; with
 * [seq_axiom_fallback_after_refusal_only] only a question the solver is not
 * asked natively ([may_not_return]) gets the fallback, so a native question
 * left undecided (under a resource limit of 1) stays undecided -- a proof
 * lost, never another decided answer -- and a refused one is still proved;
 * with [seq_axiom_fallback_charge_build] a spent budget asks no solver; and
 * [pvar_elim_seq_axiom_fallback_budget_ms]'s per-domain base replaces the
 * process-wide budget (raised or lowered, under the cap), is restored on
 * return and on raise, is not seen by another domain, and never switches an
 * off fallback on.
 *
 * Build and run with
 *   dune build test/valid_key.exe && ./_build/default/test/valid_key.exe *)

open Core
open Ast
open Ast.LogicOld
module VK = Preprocessing.PvarEliminator.ValidKey
module SC = Preprocessing.PvarEliminator.SeqAxiomCap

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let tv n = Ident.Tvar n
let vi n = Term.mk_var (tv n) T_int.SInt
let vr n = Term.mk_var (tv n) T_real.SReal
let gt a b = Formula.mk_atom (T_int.mk_gt a b)
let eq a b = Formula.eq a b
let key phi = VK.alpha phi
let same a b = Stdlib.( = ) (key a) (key b)

(* forall i. x + i > y  \/  z = 0  \/  x > z *)
let q x y z i =
  Formula.or_of
    [
      Formula.mk_forall
        [ (tv i, T_int.SInt) ]
        (gt (T_int.mk_add (vi x) (vi i)) (vi y));
      eq (vi z) (T_int.zero ());
      gt (vi x) (vi z);
    ]

(* the same question with its disjuncts listed in another order *)
let q_rev x y z i =
  Formula.or_of
    [
      gt (vi x) (vi z);
      eq (vi z) (T_int.zero ());
      Formula.mk_forall
        [ (tv i, T_int.SInt) ]
        (gt (T_int.mk_add (vi x) (vi i)) (vi y));
    ]

(* forall a b. a > b \/ c > a, a block of two *)
let blk a b c =
  Formula.mk_forall
    [ (tv a, T_int.SInt); (tv b, T_int.SInt) ]
    (Formula.or_of [ gt (vi a) (vi b); gt (vi c) (vi a) ])

let check_boolean_alias_scope () =
  let alias s = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar s) [] []) in
  let law name rhs = Formula.mk_forall [Ident.Tvar name,T_bool.SBool]
      (Formula.mk_iff (alias name) (alias rhs)) in
  let invalid = law "bound_b" "#ab1" in
  let valid = law "bound_c" "bound_c" in
  check "Boolean alias scope: reserved free name uses plain key"
    Stdlib.(VK.alpha invalid = VK.plain invalid);
  check "Boolean alias scope: true and false questions cannot share key"
    Stdlib.(VK.alpha invalid <> VK.alpha valid);
  let reserved_free = law "bound_b" "#af1" in
  check "Boolean alias scope: free-normalization prefix also uses plain key"
    Stdlib.(VK.alpha reserved_free = VK.plain reserved_free)

let () =
  check_boolean_alias_scope ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--boolean-scope-only") then (
    printf "%d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let p1 = q "x" "y" "z" "i" and p2 = q_rev "c" "b" "a" "k" in
  check "alpha-variants (renamed, reordered) share one key" (same p1 p2);
  check "the order-only key tells the same two apart (not vacuous)"
    (not (Stdlib.( = ) (VK.plain p1) (VK.plain p2)));
  check "a renaming that swaps two names shares the key"
    (same (q "x" "y" "z" "i") (q "z" "y" "x" "i"));
  check "a block listed in another order shares the key"
    (same (blk "a" "b" "c")
       (Formula.mk_forall
          [ (tv "q", T_int.SInt); (tv "p", T_int.SInt) ]
          (Formula.or_of [ gt (vi "p") (vi "q"); gt (vi "r") (vi "p") ])));
  check "identifying two free variables gives another key"
    (not (same (q "x" "y" "z" "i") (q "x" "x" "z" "i")));
  check "a different sort gives another key"
    (not
       (same
          (Formula.or_of [ eq (vi "x") (vi "y"); gt (vi "x") (vi "w") ])
          (Formula.or_of [ eq (vr "x") (vr "y"); gt (vi "x") (vi "w") ])));
  check "binding another variable gives another key"
    (not
       (same
          (Formula.mk_forall [ (tv "u", T_int.SInt) ] (gt (vi "u") (vi "v")))
          (Formula.mk_forall [ (tv "v", T_int.SInt) ] (gt (vi "u") (vi "v")))));
  check "a different formula gives another key"
    (not (same p1 (blk "a" "b" "c")));
  let k = key p1 in
  check "the key is stable under several renamings"
    (List.for_all
       [ q "y" "z" "x" "j"; q_rev "x1" "x2" "x3" "x4"; q "v10" "v2" "v1" "i" ]
       ~f:(fun p -> Stdlib.( = ) (key p) k));
  check "keying a key's disjunction gives the key again"
    (Stdlib.( = ) (key (Formula.or_of k)) k);
  (* the elimination's cap on the sequence-axiom fallback
     ([preprocessor.elimination.questions.seq_axiom_fallback.cap_ms] and
     [pvar_elim_seq_axiom_fallback_once]) *)
  let for_ask ?(cap = None) ?(once = false) ?(global = Some 500)
      ?(valid_timeout = 5000) ?(reask_timeout = 500) reask =
    SC.for_ask ~cap ~once ~global ~valid_timeout ~reask_timeout ~reask
  in
  let ( =? ) a b = Option.equal Int.equal a b in
  check "fallback cap: both switches off leave the budget (first ask, repeat)"
    (for_ask false =? None && for_ask true =? None);
  check "fallback cap: the configured cap is passed on (first ask, repeat)"
    (for_ask ~cap:(Some 0) false =? Some 0
    && for_ask ~cap:(Some 200) true =? Some 200);
  check "fallback once: a first ask gets the configured cap"
    (for_ask ~once:true false =? None
    && for_ask ~once:true ~cap:(Some 200) false =? Some 200);
  check "fallback once: a repeat under the default budgets asks no fallback"
    (for_ask ~once:true true =? Some 0);
  check "fallback once: a repeat whose fallback budget would be larger asks"
    (for_ask ~once:true ~global:(Some 2000) ~valid_timeout:300
       ~reask_timeout:1000 true
    =? None);
  check "fallback once: a repeat with an equal budget does not ask"
    (for_ask ~once:true ~global:(Some 2000) ~valid_timeout:1000
       ~reask_timeout:1000 true
    =? Some 0);
  check "fallback once: with the fallback off process-wide, the cap is kept"
    (for_ask ~once:true ~global:None true =? None);
  (* the per-domain cap reaches [with_seq_axiom_fallback]: one undecided
     question over a sequence, asked with each cap, counted by the fallback's
     own counter *)
  let module Z = Z3Smt.Z3interface in
  Z.set_seq_axiom_fallback 200;
  let outer : Z.seq_axiom_policy =
    { fallback_ms = Some 200; defined_functions = false; extensionality = false }
  in
  let inner : Z.seq_axiom_policy =
    { fallback_ms = None; defined_functions = true; extensionality = true }
  in
  Z.with_seq_axiom_policy outer (fun () ->
      check "sequence-axiom policy owns all three values"
        (Z.effective_seq_axiom_fallback_budget () =? Some 200
        && not (Z.seq_axiom_defined_functions_on ())
        && not (Z.seq_axiom_extensionality_on ()));
      Z.with_seq_axiom_policy inner (fun () ->
          check "nested sequence-axiom policy may turn fallback off"
            (Option.is_none (Z.effective_seq_axiom_fallback_budget ())
            && Z.seq_axiom_defined_functions_on ()
            && Z.seq_axiom_extensionality_on ()));
      check "sequence-axiom policy restores outer values"
        (Z.effective_seq_axiom_fallback_budget () =? Some 200);
      check "sequence-axiom policy reaches child domains"
        (Stdlib.Domain.join
           (Stdlib.Domain.spawn (fun () ->
                Z.effective_seq_axiom_fallback_budget () =? Some 200))));
  let s = Ident.Tvar "s" in
  let seq_phi =
    Formula.mk_forall
      [ (s, T_seq.SSeq T_int.SInt) ]
      (Formula.mk_atom
         (T_int.mk_geq
            (T_seq.mk_len T_int.SInt (Term.mk_var s (T_seq.SSeq T_int.SInt)))
            (T_int.zero ())))
  in
  let asks cap =
    let before = Atomic.get Z.seq_axiom_asked in
    ignore
      (Z.with_seq_axiom_fallback_cap cap (fun () ->
           Z.with_seq_axiom_fallback ~caller_timeout:(Some 5000) ~id:None
             (get_fenv ()) seq_phi (`Unknown "test")));
    Atomic.get Z.seq_axiom_asked - before
  in
  check "fallback cap: no cap asks the fallback" (asks None = 1);
  check "fallback cap: Some 0 asks no fallback" (asks (Some 0) = 0);
  check "fallback cap: Some 50 asks it" (asks (Some 50) = 1);
  check "fallback cap: the budget under a cap is the smaller one, restored after"
    (Z.with_seq_axiom_fallback_cap (Some 50)
       Z.effective_seq_axiom_fallback_budget
     =? Some 50
    && Z.with_seq_axiom_fallback_cap (Some 1000)
         Z.effective_seq_axiom_fallback_budget
       =? Some 200
    && Z.effective_seq_axiom_fallback_budget () =? Some 200);
  (* [pvar_elim_seq_axiom_fallback_budget_ms]: a per-domain base replaces the
     process-wide budget (raised or lowered), the cap still applying over it,
     and both are restored after *)
  let base b f = Z.with_seq_axiom_fallback_base b f in
  check "fallback base: raises the budget"
    (base (Some 2000) Z.effective_seq_axiom_fallback_budget =? Some 2000
    && base (Some 2000) Z.seq_axiom_fallback_base_budget =? Some 2000);
  check "fallback base: lowers the budget"
    (base (Some 50) Z.effective_seq_axiom_fallback_budget =? Some 50);
  check "fallback base: None keeps the process-wide budget"
    (base None Z.effective_seq_axiom_fallback_budget =? Some 200);
  check "fallback base: a cap applies over a raised base"
    (base (Some 2000) (fun () ->
         Z.with_seq_axiom_fallback_cap (Some 700)
           Z.effective_seq_axiom_fallback_budget)
     =? Some 700);
  check "fallback base: restored after"
    (Z.effective_seq_axiom_fallback_budget () =? Some 200
    && Z.seq_axiom_fallback_base_budget () =? Some 200);
  check "fallback base: restored after a raise"
    ((try base (Some 2000) (fun () -> failwith "inside") with Failure _ -> None)
     =? None
    && Z.seq_axiom_fallback_base_budget () =? Some 200);
  check "fallback base: per domain (another domain keeps the process-wide one)"
    (base (Some 2000) (fun () ->
         Stdlib.Domain.join
           (Stdlib.Domain.spawn Z.effective_seq_axiom_fallback_budget))
     =? Some 200);
  check "fallback base: never switches an off fallback on"
    (let saved = Atomic.get Z.seq_axiom_fallback_budget in
     Atomic.set Z.seq_axiom_fallback_budget None;
     let r =
       Exn.protect
         ~f:(fun () ->
           let before = Atomic.get Z.seq_axiom_asked in
           let b = base (Some 2000) Z.effective_seq_axiom_fallback_budget in
           ignore
             (base (Some 2000) (fun () ->
                  Z.with_seq_axiom_fallback ~caller_timeout:(Some 5000)
                    ~id:None (get_fenv ()) seq_phi (`Unknown "test")));
           b =? None && Atomic.get Z.seq_axiom_asked - before = 0)
         ~finally:(fun () -> Atomic.set Z.seq_axiom_fallback_budget saved)
     in
     r && Z.effective_seq_axiom_fallback_budget () =? Some 200);
  check "fallback base: a raised base asks the fallback"
    (let before = Atomic.get Z.seq_axiom_asked in
     ignore
       (base (Some 2000) (fun () ->
            Z.with_seq_axiom_fallback ~caller_timeout:(Some 5000) ~id:None
              (get_fenv ()) seq_phi (`Unknown "test")));
     Atomic.get Z.seq_axiom_asked - before = 1);
  check "fallback once: the elimination reads the replaced budget"
    (* the process-wide 200 ms gives the repeat no larger budget than the
       first ask (200 both times), the replaced 2000 ms does (1000 > 300) *)
    (base (Some 2000) (fun () ->
         SC.for_ask ~cap:None ~once:true
           ~global:(Z.seq_axiom_fallback_base_budget ())
           ~valid_timeout:300 ~reask_timeout:1000 ~reask:true)
     =? None
    && SC.for_ask ~cap:None ~once:true
         ~global:(Z.seq_axiom_fallback_base_budget ())
         ~valid_timeout:300 ~reask_timeout:1000 ~reask:true
       =? Some 0);
  (* [pvar_elim_seq_axiom_fallback_after_refusal_only]: the cap for the
     question actually put *)
  let for_branch ?(on = true) ~refused cap =
    SC.for_branch ~after_refusal_only:on ~refused cap
  in
  check "after refusal only, off: the cap is passed on, refused or not"
    (List.for_all [ None; Some 0; Some 200 ] ~f:(fun c ->
         for_branch ~on:false ~refused:true c =? c
         && for_branch ~on:false ~refused:false c =? c));
  check "after refusal only: a refused question keeps its cap"
    (List.for_all [ None; Some 0; Some 200 ] ~f:(fun c ->
         for_branch ~refused:true c =? c));
  check "after refusal only: a question the solver is asked gets no fallback"
    (List.for_all [ None; Some 0; Some 200 ] ~f:(fun c ->
         for_branch ~refused:false c =? Some 0));
  check "after refusal only: the refused shape is the one [may_not_return] names"
    (Z.may_not_return seq_phi);
  check "after refusal only: the cap reaches the fallback (refused 1, asked 0)"
    (asks (for_branch ~refused:true None) = 1
    && asks (for_branch ~refused:false None) = 0);
  (* end to end, through the eliminator's own [check_valid]: a question the
     solver is asked and leaves undecided (here under a resource limit of 1,
     which no question survives) is proved by the fallback with the switch
     off and stays undecided with it on -- a lost proof, which keeps the
     clause, never a different decided answer -- while a refused question is
     proved by the fallback either way *)
  let module E (Sw : sig
    val on : bool
  end) =
    Preprocessing.PvarEliminator.Make
      ((val Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 0
        let resolution_complete_max_clauses = Int.max_value
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = false
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = false
        let condense_pure_min_side_size = None
        let condense_pure_unknown_free_resolvents = false
        let condense_pure_max_checks = 20_000
        let condense_pure_shape_candidates = false
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
        let condense_pure_memo_failures = false
        let condense_pure_max_search_nodes = None
        let split_seq_reads = false
        let valid_timeout = 5000
        let valid_rlimit = Some 1
        let seq_axiom_rlimit = None
        let valid_fresh_quantified = false
        let valid_memo = true
        let valid_memo_reasks = 4
        let valid_memo_reask_timeout = 500
        let valid_memo_reask_max_disjuncts = Int.max_value
        let valid_warm_reask_ms = None
        let valid_memo_alpha = false
        let valid_defer_pure_min_disjuncts = None
        let seq_axiom_fallback_ms = None
        let seq_axiom_fallback_once = false
        let seq_axiom_fallback_after_refusal_only = Sw.on
        let seq_axiom_fallback_charge_build = false
        let split_seq_prefix_over_concat = false
        let guarded_length_only_sequences = false
        let fork_refused_ms = None
        let cvc5_retry_ms = None
        let cvc5_retry_when_no_unknown_left = false
        let subsume_clauses = false
        let tautology_test = false
        let assign_before_cnf = false
        let merge_definitions = false
      end)
  in
  let module Off = E (struct
    let on = false
  end) in
  let module On = E (struct
    let on = true
  end) in
  let sq = T_seq.SSeq T_int.SInt in
  let sv n = Term.mk_var (Ident.Tvar n) sq in
  (* free sequences, so not refused:
     0 <= i < len a => nth (a ++ b) i = nth a i *)
  let i = vi "i" in
  let native_phi =
    Formula.mk_imply
      (Formula.and_of
         [
           Formula.mk_atom (T_int.mk_leq (T_int.zero ()) i);
           Formula.mk_atom (T_int.mk_lt i (T_seq.mk_len T_int.SInt (sv "a")));
         ])
      (Formula.mk_atom
         (T_bool.mk_eq
            (T_seq.mk_nth T_int.SInt
               (T_seq.mk_concat T_int.SInt (sv "a") (sv "b"))
               i)
            (T_seq.mk_nth T_int.SInt (sv "a") i)))
  in
  let show = function
    | `Valid -> "valid"
    | `Invalid -> "invalid"
    | `Unknown -> "undecided"
  in
  let answer f phi =
    let before = Atomic.get Z.seq_axiom_asked in
    let r = f phi in
    (r, Atomic.get Z.seq_axiom_asked - before)
  in
  let is_valid = function `Valid -> true | _ -> false in
  let is_unknown = function `Unknown -> true | _ -> false in
  check "end to end: the native question is not refused"
    (not (Z.may_not_return native_phi));
  let r_off, n_off = answer Off.check_valid native_phi in
  let r_on, n_on = answer On.check_valid native_phi in
  check
    (sprintf
       "end to end, native undecided: off asks the fallback (%d, %s), on \
        asks none (%d, %s)"
       n_off (show r_off) n_on (show r_on))
    (n_off = 1 && is_valid r_off && n_on = 0 && is_unknown r_on);
  let r_on2, n_on2 = answer On.check_valid native_phi in
  check "end to end, native undecided: on, the re-ask asks no fallback either"
    (n_on2 = 0 && is_unknown r_on2);
  let r_off', n_off' = answer Off.check_valid seq_phi in
  let r_on', n_on' = answer On.check_valid seq_phi in
  check
    (sprintf "end to end, refused: both ask the fallback (%d, %d) and prove"
       n_off' n_on')
    (n_off' = 1 && n_on' = 1 && is_valid r_off' && is_valid r_on');
  (* [pvar_elim_seq_axiom_fallback_charge_build]: the build counts against
     the fallback's budget, and a spent budget asks no solver *)
  let ax ?(charge = false) timeout =
    Z.with_seq_axiom_charge_build charge (fun () ->
        Z.prove_valid_by_seq_axioms ~timeout ~id:None (get_fenv ()) seq_phi)
  in
  let proved = function Z.SeqAxProved -> true | _ -> false in
  check "charge build: off, the question is proved" (proved (ax 5000));
  check "charge build: on, a question built within its budget is proved"
    (proved (ax ~charge:true 5000));
  let spent_before = Atomic.get Z.seq_axiom_build_spent in
  check "charge build: on, a spent budget asks no solver and proves nothing"
    (match ax ~charge:true 0 with
    | Z.SeqAxNotProved r -> String.is_substring r ~substring:"budget spent"
    | _ -> false);
  check "charge build: the spent ask is counted once"
    (Atomic.get Z.seq_axiom_build_spent - spent_before = 1);
  check "charge build: the setting is restored after"
    (not (Stdlib.Domain.DLS.get Z.seq_axiom_charge_build_key));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
