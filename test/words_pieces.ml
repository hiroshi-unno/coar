(* Does the words route of the predicate eliminator keep its contract with
   [pvar_elim_words_keep_proved] (keep the pieces it proved) and
   [matched_skip_spent_searches] (skip the substitution searches a spent
   instance budget discards)?

   (a) [SeqInstantiation.pieces_with_residual] returns exactly [pieces phi]
       (same formulas, same order), and for every flag vector a formula
       equivalent, asked of Z3, to the conjunction of the flagged pieces -- on
       random And/Or trees over linear integer atoms, large enough to reach
       [max_pieces], under the four settings of [pointwise_concat_candidates]
       and [uncapped_conjunction_pieces]; a mutant residual that drops a
       flagged piece is caught (so the check is not vacuous).
   (b) [SeqInstantiation.words_by_pieces] on word questions: a conjunction of
       word-valid conjuncts is [`Proved]; one with an invalid conjunct leaves
       a rest equivalent to that conjunct, which Z3 refutes (never proved);
       a wordless valid conjunct is left as the rest, proved natively; none
       proved gives [`Ask_whole]; a shared premise is written once in the
       rest.  Over random mixes of valid and invalid word conjuncts: whenever
       the question is invalid, the outcome is never [`Proved] and the rest is
       refuted by Z3; whenever it is [`Proved] or the rest is valid, no
       conjunct is invalid.
   (c) the eliminator's own [check_valid] with [words_first] and
       [words_keep_proved] on answers a valid question with a word-proved and
       a natively proved piece [`Valid], and an invalid one never [`Valid].
   (d) [SeqInstantiation.matched_instance_form] with
       [skip_spent_budget_searches] on builds the same formula, drawing the
       same fresh names, as with it off -- one and two rounds, [keep_scalar],
       small and large [per_pass] -- on formulas with many matching
       existentials, and the skip fires on them (so the check is not
       vacuous); and the words route asks the same forms and gives the same
       outcomes with it on and off on the questions of (b).

   Prints one line per violation and a tally; exits 1 on any violation.
     dune build test/words_pieces.exe && ./_build/default/test/words_pieces.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface
module SI = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let fenv () = get_fenv ()

let valid phi =
  match Zi.check_valid ~timeout:(Some 10000) ~id:None (fenv ()) phi with
  | `Valid -> true
  | _ -> false

let refuted phi =
  match
    Zi.check_sat ~timeout:(Some 10000) ~id:None (fenv ()) [ Formula.negate phi ]
  with
  | `Sat _ -> true
  | _ -> false

let equivalent a b = valid (Formula.mk_iff a b)

(* ---------- (a) pieces_with_residual ---------- *)

let iv n = Term.mk_var (Ident.Tvar (sprintf "wp%d" n)) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

let random_atom () =
  let a = iv (Random.int 3) and c = i (Random.int 7 - 3) in
  match Random.int 3 with
  | 0 -> Formula.mk_atom (T_int.mk_geq a c)
  | 1 -> Formula.mk_atom (T_int.mk_lt a c)
  | _ -> Formula.eq a c

let rec random_formula depth =
  if depth = 0 || Random.int 5 = 0 then random_atom ()
  else
    let p = random_formula (depth - 1) and q = random_formula (depth - 1) in
    if Random.bool () then Formula.mk_and p q else Formula.mk_or p q

let flagged ps flags =
  Formula.and_of
    (List.filter_map (List.zip_exn ps flags) ~f:(fun (p, f) ->
         if f then Some p else None))

let () =
  Random.init 20261013;
  let caught = ref 0 and formulas = ref 0 and reached_cap = ref 0 in
  List.iter [ (false, false); (true, false); (false, true); (true, true) ]
    ~f:(fun (pw, unc) ->
      SI.pointwise_concat_candidates := pw;
      SI.uncapped_conjunction_pieces := unc;
      for k = 1 to 60 do
        let phi = random_formula (3 + (k mod 6)) in
        incr formulas;
        let ps, residual = SI.pieces_with_residual phi in
        check
          (sprintf "a: pieces equal (pw %b, unc %b, #%d)" pw unc k)
          (Stdlib.( = ) ps (SI.pieces phi));
        let n = List.length ps in
        if n >= SI.max_pieces / 2 then incr reached_cap;
        let vectors =
          List.init n ~f:(fun j -> List.init n ~f:(fun j' -> j = j'))
          |> List.filter ~f:(fun _ -> Random.int 4 = 0)
        in
        let vectors =
          List.init n ~f:(fun _ -> true)
          :: List.init n ~f:(fun _ -> false)
          :: List.init 4 ~f:(fun _ -> List.init n ~f:(fun _ -> Random.bool ()))
          @ vectors
        in
        List.iter vectors ~f:(fun flags ->
            check
              (sprintf "a: residual equivalent (pw %b, unc %b, #%d)" pw unc k)
              (equivalent (residual flags) (flagged ps flags));
            (* the mutant: one flagged piece dropped *)
            match List.findi flags ~f:(fun _ f -> f) with
            | Some (j, _) ->
                let flags' = List.mapi flags ~f:(fun j' f -> f && j' <> j) in
                if not (equivalent (flagged ps flags') (flagged ps flags)) then
                  incr caught
            | None -> ())
      done);
  SI.pointwise_concat_candidates := false;
  SI.uncapped_conjunction_pieces := false;
  check "a: the mutant is caught somewhere" (!caught > 0);
  check "a: some formula reaches half the piece bound" (!reached_cap > 0);
  printf "words_pieces: (a) %d formulas, %d piece lists of at least %d, mutant caught %d times\n%!"
    !formulas !reached_cap (SI.max_pieces / 2) !caught

(* ---------- (b) words_by_pieces ---------- *)

let x = Ident.Tvar "x"
let v t = Term.mk_var t T_int.SInt
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let eq a b = Formula.eq a b
let s_ = Ident.Tvar "s"

let key () =
  T_seq.mk_nth T_int.SInt (Term.mk_var s_ (T_seq.mk_seq_sort T_int.SInt)) (i 0)

let bounded8 t = Formula.and_of [ geq t (i 0); lt t (i 256) ]

let imply prem goal =
  Formula.mk_neg
    (Formula.and_of (Formula.conjuncts_list_of prem @ [ Formula.negate goal ]))

let asked = ref []

let ask c =
  asked := c :: !asked;
  Zi.set_int_to_bv_range true;
  Exn.protect
    ~f:(fun () -> Zi.check_valid_by_words ~timeout:(Some 10000) ~id:None (fenv ()) c)
    ~finally:(fun () -> Zi.set_int_to_bv_range false)

let prem = Formula.and_of [ bounded8 (key ()); eq (bv 8 (key ())) (bv 8 (i 5)) ]

(* word-valid conjuncts: proved through their words, by [ask] *)
let good n = imply prem (eq (key ()) (i 5)) |> fun g ->
  if n = 0 then g
  else imply (bounded8 (key ())) (eq (ubv 8 (bv 8 (key ()))) (key ()))

(* invalid conjuncts: the key is 5, not 5 + n *)
let bad_ n = imply prem (eq (key ()) (i (5 + n)))
let wordless = imply (geq (v x) (i 3)) (geq (v x) (i 2))
let wordless_bad = imply (geq (v x) (i 2)) (geq (v x) (i 3))

let outcome phi = SI.words_by_pieces ~two_rounds_first:true ~ask phi

let () =
  let show = function
    | `Proved -> "proved"
    | `Ask_whole -> "none proved"
    | `Rest p -> "rest " ^ Formula.str_of p
  in
  let r = outcome (Formula.and_of [ good 0; good 1 ]) in
  check ("b: valid conjunction proved: " ^ show r) (Poly.equal r `Proved);
  (match outcome (Formula.and_of [ good 0; bad_ 1; good 1 ]) with
  | `Rest psi ->
      check "b: rest of one bad conjunct is that conjunct" (equivalent psi (bad_ 1));
      check "b: that rest is refuted" (refuted psi)
  | r -> check ("b: one bad conjunct leaves a rest: " ^ show r) false);
  (match outcome (Formula.and_of [ good 0; wordless ]) with
  | `Rest psi ->
      check "b: a wordless conjunct is the rest" (equivalent psi wordless);
      check "b: and is valid natively" (valid psi)
  | r -> check ("b: a wordless conjunct leaves a rest: " ^ show r) false);
  let r = outcome (Formula.and_of [ bad_ 1; wordless_bad ]) in
  check ("b: none proved: " ^ show r) (Poly.equal r `Ask_whole);
  (* a shared premise, written once in the rest *)
  let premise = Formula.negate prem in
  let goals = [ eq (key ()) (i 5); eq (key ()) (i 6); eq (key ()) (i 5) ] in
  let shared = Formula.mk_or premise (Formula.and_of goals) in
  (match outcome shared with
  | `Rest psi ->
      check "b: shared premise: rest equivalent to its bad piece"
        (equivalent psi (Formula.mk_or premise (List.nth_exn goals 1)));
      check "b: shared premise: rest refuted" (refuted psi);
      check "b: shared premise: the rest is no larger than the question"
        (Formula.ast_size psi <= Formula.ast_size shared)
  | r -> check ("b: shared premise leaves a rest: " ^ show r) false);
  (* random mixes: an invalid question is never proved, its rest refuted *)
  Random.init 7;
  let invalid_seen = ref 0 in
  for k = 1 to 40 do
    let conj =
      List.init (1 + Random.int 5) ~f:(fun _ ->
          match Random.int 5 with
          | 0 -> bad_ (1 + Random.int 3)
          | 1 -> wordless
          | 2 -> wordless_bad
          | n -> good (n - 3))
    in
    let phi = Formula.and_of conj in
    let is_invalid = refuted phi in
    if is_invalid then incr invalid_seen;
    match outcome phi with
    | `Proved ->
        check (sprintf "b: random #%d proved only when valid" k) (not is_invalid)
    | `Rest psi ->
        check (sprintf "b: random #%d rest refuted exactly when invalid" k)
          (Bool.equal (refuted psi) is_invalid)
    | `Ask_whole -> ()
  done;
  check "b: some random question is invalid" (!invalid_seen > 0);
  printf "words_pieces: (b) done, %d invalid random questions\n%!" !invalid_seen

(* ---------- (c) through the eliminator's check_valid ---------- *)

module E =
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
      let split_seq_reads = true
      let valid_timeout = 5000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      let valid_memo = false
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_fresh_quantified = false
      let valid_defer_pure_min_disjuncts = None
      let seq_axiom_fallback_ms = Some 0
      let seq_axiom_fallback_once = false
      let seq_axiom_fallback_after_refusal_only = false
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

let () =
  let module P = Preprocessing.PvarEliminator in
  E.id () := Some 7511;
  Atomic.set P.words_first true;
  List.iter [ false; true ] ~f:(fun keep ->
      Atomic.set P.words_keep_proved keep;
      let r = E.check_valid (Formula.and_of [ good 0; wordless; good 1 ]) in
      check (sprintf "c: keep %b: a valid question is valid" keep) (Poly.equal r `Valid);
      List.iter
        [
          Formula.and_of [ good 0; bad_ 1 ];
          Formula.and_of [ good 0; wordless_bad; good 1 ];
          Formula.mk_or (Formula.negate prem)
            (Formula.and_of [ eq (key ()) (i 5); eq (key ()) (i 7) ]);
        ]
        ~f:(fun phi ->
          check
            (sprintf "c: keep %b: an invalid question is never valid" keep)
            (not (Poly.equal (E.check_valid phi) `Valid))));
  Atomic.set P.words_keep_proved false;
  Atomic.set P.words_first false;
  printf "words_pieces: (c) done\n%!"

(* ---------- (d) skip_spent_budget_searches builds the same forms ---------- *)

(* a formula's text with every generated name ([#prefix<digits>]) renamed
   by its first occurrence, so that two runs drawing different fresh names
   compare equal when their formulas are the same up to those names *)
let normalise text =
  let re = Str.regexp "#[A-Za-z_]*[0-9]+" in
  let seen = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun t ->
      let m = Str.matched_string t in
      match Hashtbl.find seen m with
      | Some k -> k
      | None ->
          let k = sprintf "#g%d" (Hashtbl.length seen) in
          Hashtbl.set seen ~key:m ~data:k;
          k)
    text

let () =
  let questions =
    [
      Formula.and_of [ good 0; good 1 ];
      Formula.and_of [ good 0; bad_ 1; good 1 ];
      Formula.and_of [ good 0; wordless ];
      Formula.mk_or (Formula.negate prem)
        (Formula.and_of [ eq (key ()) (i 5); eq (key ()) (i 6); eq (key ()) (i 5) ]);
    ]
  in
  let run share f =
    SI.skip_spent_budget_searches := share;
    asked := [];
    let r = f () in
    SI.skip_spent_budget_searches := false;
    (r, List.rev_map !asked ~f:(fun c -> normalise (Formula.str_of c)))
  in
  List.iteri questions ~f:(fun k phi ->
      let (r0, a0), (r1, a1) =
        ( run false (fun () -> outcome phi),
          run true (fun () -> outcome phi) )
      in
      let same_outcome =
        match (r0, r1) with
        | `Proved, `Proved | `Ask_whole, `Ask_whole -> true
        | `Rest p, `Rest q ->
            String.equal (normalise (Formula.str_of p)) (normalise (Formula.str_of q))
        | _ -> false
      in
      check (sprintf "d: #%d same outcome (words_by_pieces)" k) same_outcome;
      check
        (sprintf "d: #%d same questions (%d against %d)" k (List.length a0)
           (List.length a1))
        (List.equal String.equal a0 a1);
      let (b0, c0), (b1, c1) =
        ( run false (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask phi),
          run true (fun () -> SI.valid_by_word_forms ~two_rounds_first:true ~ask phi) )
      in
      check (sprintf "d: #%d same outcome (valid_by_word_forms)" k) (Bool.equal b0 b1);
      check (sprintf "d: #%d same questions (valid_by_word_forms)" k)
        (List.equal String.equal c0 c1));
  printf "words_pieces: (d) done\n%!"

(* many existentials whose patterns [nth s j] match the ground reads
   [nth s 0 .. nth s 4] of the piece: each finds substitutions, so a small
   [per_pass] is spent after the first few *)
let () =
  let si = T_seq.mk_seq_sort T_int.SInt in
  let s = Term.mk_var (Ident.Tvar "mif_s") si in
  let nth t = T_seq.mk_nth T_int.SInt s t in
  let reads = Formula.and_of (List.init 5 ~f:(fun k -> geq (nth (i k)) (i 0))) in
  let ex k =
    let j = Ident.Tvar (sprintf "mif_j%d" k) in
    let jt = Term.mk_var j T_int.SInt in
    let inner =
      let j' = Ident.Tvar (sprintf "mif_jj%d" k) in
      Formula.exists [ (j', T_int.SInt) ]
        (eq (nth (Term.mk_var j' T_int.SInt)) (T_int.mk_add jt (i k)))
    in
    Formula.exists [ (j, T_int.SInt) ]
      (Formula.and_of [ eq (nth jt) (i k); inner ])
  in
  let piece = Formula.mk_or (Formula.negate reads) (Formula.or_of (List.init 12 ~f:ex)) in
  let build ~skip ~rounds ~keep_scalar ~per_pass =
    SI.skip_spent_budget_searches := skip;
    let before = Atomic.get Ident.tvar_count in
    let f = SI.matched_instance_form ~rounds ~keep_scalar ~per_pass piece in
    SI.skip_spent_budget_searches := false;
    (f, Atomic.get Ident.tvar_count - before, before)
  in
  let skipped0 = !SI.skipped_spent_searches in
  List.iter [ 1; 2 ] ~f:(fun rounds ->
      List.iter [ false; true ] ~f:(fun keep_scalar ->
          List.iter [ 1; 3; 64 ] ~f:(fun per_pass ->
              let off, d_off, start = build ~skip:false ~rounds ~keep_scalar ~per_pass in
              (* the same fresh names: the counter put back where the run
                 with the switch off started *)
              Atomic.set Ident.tvar_count start;
              let on, d_on, _ = build ~skip:true ~rounds ~keep_scalar ~per_pass in
              let name =
                sprintf "d: matched form (rounds %d, keep_scalar %b, per_pass %d)"
                  rounds keep_scalar per_pass
              in
              check (name ^ ": same formula") (Stdlib.( = ) off on);
              check (name ^ ": same fresh-name draws") (d_off = d_on))));
  check "d: the skip fired" (!SI.skipped_spent_searches > skipped0);
  printf "words_pieces: (d) matched forms: %d searches skipped\n%!"
    (!SI.skipped_spent_searches - skipped0)

let () =
  printf "words_pieces: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
