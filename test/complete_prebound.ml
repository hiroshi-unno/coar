(* Do the size tests of the predicate eliminator's complete elimination
 * ([preprocessor.resolution_complete_prebound],
 * [preprocessor.resolution_complete_early_exit]) abandon exactly when the
 * test applied after each step is built does?
 *
 * The complete elimination resolves every remaining unknown away with the
 * growth threshold lifted and keeps the result only if no unknown is left and
 * the clause set never had more than [m] clauses.  Without either switch the
 * bound is tested after each step is built, every resolvent's simplification
 * (a validity question) included.  The prebound predicts a step's size as the
 * clauses not mentioning the unknown plus [pc * nc] and abandons before
 * building it; the early exit stops a step as soon as the clause set built so
 * far passes [m].
 *
 * The clause sets are a family F(a, b, c) over two unknowns:
 *   x = i => P x                 i = 1..a
 *   P y => Q (y, j)              j = 1..b
 *   Q (z, w) => z + w <= 100 + k k = 1..c
 * with the resolution threshold at 0, so no ordinary elimination applies and
 * the complete one is tried.  It resolves P first (a * b < b * c): its a * b
 * resolvents each keep an application of Q and are all distinct, so there the
 * prediction is exact (c + a * b).  It then resolves Q: the a * b * c
 * resolvents are ground and valid, and simplification drops every one, so the
 * prediction (a * b * c) is too large and the attempt is kept with no clause.
 * For every bound [m] the three settings are compared:
 *   - early exit: the same outcome and the same clause set as the build, for
 *     every [m], with no more simplifications;
 *   - prebound: the same outcome wherever the prediction of the deciding step
 *     is exact ([m] below c + a * b, where P's step decides, or at least
 *     a * b * c), with no simplification of the abandoned step; for
 *     c + a * b <= m < a * b * c, where Q's resolvents are dropped, it abandons
 *     an attempt the build keeps, which is the documented direction of its
 *     inexactness (never the converse: it never keeps what the build abandons).
 * A bound on the resolvents one step builds ([complete_max_resolvents]) is
 * checked on F(2, 3, 3): it abandons at the step that passes it, before
 * normalising that step, and changes nothing when every step is within it.
 * The pure prediction [CompletePrebound] is also checked against these
 * counts, and on its own against steps whose clauses repeat the unknown.  Simplification asks Z3 about small ground or linear formulas.
 *
 * Build and run with
 *   dune build test/complete_prebound.exe && ./_build/default/test/complete_prebound.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

type outcome =
  [ `Kept
  | `Left_unknown
  | `Abandoned of [ `Built | `Prebound | `Early_exit | `Budget | `Resolvents ] ]
  option

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let p = Ident.Pvar "P"
let q = Ident.Pvar "Q"

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lint; lbool ]);
      (Ident.Tvar "Q", Logic.Sort.mk_fun [ lint; lint; lbool ]);
    ]

let senv names =
  Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, lint)))

let papp x = Atom.mk_pvar_app p [ int_s ] [ x ]
let qapp x y = Atom.mk_pvar_app q [ int_s; int_s ] [ x; y ]

let family a b c : ClauseOld.t Set.Poly.t =
  Set.Poly.of_list
  @@ List.init a ~f:(fun i ->
      ( senv [ "x" ],
        Set.Poly.singleton (papp (v "x")),
        Set.Poly.empty,
        Formula.neq (v "x") (num (i + 1)) ))
  @ List.init b ~f:(fun j ->
      ( senv [ "y" ],
        Set.Poly.singleton (qapp (v "y") (num (j + 1))),
        Set.Poly.singleton (papp (v "y")),
        Formula.mk_false () ))
  @ List.init c ~f:(fun k ->
      ( senv [ "z"; "w" ],
        Set.Poly.empty,
        Set.Poly.singleton (qapp (v "z") (v "w")),
        Formula.leq (T_int.mk_add (v "z") (v "w")) (num (100 + k + 1)) ))

let tag : outcome -> string = function
  | None -> "none"
  | Some `Kept -> "kept"
  | Some `Left_unknown -> "left-unknown"
  | Some (`Abandoned `Built) -> "abandoned(built)"
  | Some (`Abandoned `Prebound) -> "abandoned(prebound)"
  | Some (`Abandoned `Early_exit) -> "abandoned(early-exit)"
  | Some (`Abandoned `Budget) -> "abandoned(budget)"
  | Some (`Abandoned `Resolvents) -> "abandoned(resolvents)"

let abandoned : outcome -> bool = function
  | Some (`Abandoned _) -> true
  | _ -> false

(* run one setting; the outcome, the result and the number of
   simplifications *)
(* the normalisations of the last [run], read after it returns *)
let last_normalised = ref 0
let domain_state_isolated = ref None

let run ~max_clauses ?(prebound = false) ?(early_exit = false) ?budget cls =
  let module E =
    PE.Make
      ((val Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 0
        let resolution_complete_max_clauses = max_clauses
        let resolution_complete_prebound = prebound
        let resolution_complete_early_exit = early_exit
        let resolution_complete_budget_ms = budget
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
        let valid_rlimit = None
        let seq_axiom_rlimit = None
        let valid_fresh_quantified = false
        let valid_memo = false
        let valid_memo_reasks = 4
        let valid_memo_reask_timeout = 500
        let valid_memo_reask_max_disjuncts = Int.max_value
        let valid_warm_reask_ms = None
        let valid_memo_alpha = false
        let valid_defer_pure_min_disjuncts = None
        let seq_axiom_fallback_ms = None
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
  in
  E.complete_outcome () := None;
  E.resolvents_simplified () := 0;
  E.resolvents_normalised () := 0;
  if Option.is_none !domain_state_isolated then (
    let domains =
      List.init 8 ~f:(fun i ->
          Domain.spawn (fun () ->
              E.complete_outcome () := Some `Left_unknown;
              E.resolvents_simplified () := 100 + i;
              E.resolvents_normalised () := 200 + i;
              ( !(E.complete_outcome ()),
                !(E.resolvents_simplified ()),
                !(E.resolvents_normalised ()) )))
    in
    let children = List.map domains ~f:Domain.join in
    domain_state_isolated :=
      Some
        (List.for_alli children ~f:(fun i (outcome, simplified, normalised) ->
             Stdlib.( = ) outcome (Some `Left_unknown)
             && simplified = 100 + i && normalised = 200 + i)
        && Option.is_none !(E.complete_outcome ())
        && !(E.resolvents_simplified ()) = 0
        && !(E.resolvents_normalised ()) = 0));
  let eliminable = Set.Poly.of_list [ p; q ] in
  let efuv = Qelim.elim_free_univ_vars_old Map.Poly.empty exi_senv in
  let res = E.elim_pvars_by_resolution efuv exi_senv eliminable cls in
  last_normalised := !(E.resolvents_normalised ());
  ((!(E.complete_outcome ()) :> outcome), res, !(E.resolvents_simplified ()))

(* The prediction counts the resolvents a step builds when a clause applies
   the unknown several times: each occurrence is resolved against every
   one-occurrence clause of the other side, so a body with [k] occurrences
   against [pl] definitions gives [pl ^ k] resolvents, which the product of the
   occurrence counts ([2 * 32 = 64] below) underestimates exponentially. *)
let () =
  let r = PE.CompletePrebound.resolvents in
  check "two definitions, one body with 32 occurrences: 2^32 resolvents"
    (r ~pos:[ 1; 1 ] ~neg:[ 32 ] = 1 lsl 32);
  check "one definition, bodies with 3 and 1 occurrences: 2 resolvents"
    (r ~pos:[ 1 ] ~neg:[ 3; 1 ] = 2);
  check "a disjunctive head (2) and a definition, two bodies: 4 + 2"
    (r ~pos:[ 2; 1 ] ~neg:[ 1; 1 ] = 6);
  check "linear: the product of the occurrence counts"
    (r ~pos:[ 1; 1; 1 ] ~neg:[ 1; 1 ] = 6);
  check "saturates" (r ~pos:[ 1; 1 ] ~neg:[ 100 ] = Int.max_value);
  check "saturates through rest"
    (PE.CompletePrebound.predicted ~rest:5 ~pos:[ 1; 1 ] ~neg:[ 100 ]
    = Int.max_value)

let () =
  List.iter
    [ (2, 3, 3); (2, 4, 3); (3, 3, 4) ]
    ~f:(fun (a, b, c) ->
      let cls = family a b c in
      let n0 = a + b + c and n1 = c + (a * b) and n2 = a * b * c in
      let name = sprintf "F(%d,%d,%d)" a b c in
      check (sprintf "%s: %d clauses" name n0) (Set.length cls = n0);
      check
        (sprintf "%s: P's step predicted %d = rest %d + %d * %d" name n1 c a b)
        (PE.CompletePrebound.predicted ~rest:c ~pos:(List.init a ~f:(fun _ -> 1))
           ~neg:(List.init b ~f:(fun _ -> 1))
        = n1);
      check
        (sprintf "%s: Q's step predicted %d = rest 0 + %d * %d" name n2 (a * b)
           c)
        (PE.CompletePrebound.predicted ~rest:0
           ~pos:(List.init (a * b) ~f:(fun _ -> 1))
           ~neg:(List.init c ~f:(fun _ -> 1))
        = n2);
      let build_as_expected = ref true and agree_e = ref true in
      let agree_p = ref true and fewer = ref true in
      let p_exact_region = ref true and p_direction = ref true in
      let p_nothing_built = ref true in
      for m = 1 to n2 + 2 do
        let o_off, r_off, s_off = run ~max_clauses:m cls in
        let o_e, r_e, s_e = run ~max_clauses:m ~early_exit:true cls in
        let o_p, r_p, s_p = run ~max_clauses:m ~prebound:true cls in
        (* the build's own outcome, from the counts *)
        let expected_off = if m < n1 then "abandoned(built)" else "kept" in
        if not (String.equal (tag o_off) expected_off) then (
          build_as_expected := false;
          printf "  m=%d: build gave %s, expected %s\n" m (tag o_off)
            expected_off);
        let same_result r =
          if abandoned o_off then phys_equal r cls
          else Set.length r = Set.length r_off
        in
        (* early exit: same outcome, same clause set *)
        if not (Bool.equal (abandoned o_off) (abandoned o_e) && same_result r_e)
        then (
          agree_e := false;
          printf "  m=%d: early exit %s, build %s\n" m (tag o_e) (tag o_off));
        if s_e > s_off || s_p > s_off then fewer := false;
        (* prebound *)
        if m < n1 || m >= n2 then (
          if
            not (Bool.equal (abandoned o_off) (abandoned o_p) && same_result r_p)
          then (
            p_exact_region := false;
            printf "  m=%d: prebound %s, build %s\n" m (tag o_p) (tag o_off));
          (* abandoned at P's step by the prediction: nothing of it built *)
          if m >= n0 && m < n1 && s_p <> 0 then p_nothing_built := false)
        else if not (abandoned o_p && phys_equal r_p cls) then
          p_direction := false;
        (* never keeps what the build abandons *)
        if abandoned o_off && not (abandoned o_p) then p_direction := false;
        if not (Bool.equal (abandoned o_off) (abandoned o_p)) then
          agree_p := false
      done;
      check
        (sprintf
           "%s: the build abandons exactly for m < %d and keeps no clause \
            otherwise"
           name n1)
        !build_as_expected;
      check
        (sprintf "%s: early exit agrees with the build for m = 1..%d" name
           (n2 + 2))
        !agree_e;
      check
        (sprintf
           "%s: prebound agrees with the build where the prediction is exact \
            (m < %d or m >= %d)"
           name n1 n2)
        !p_exact_region;
      check
        (sprintf
           "%s: prebound abandons P's step without simplifying a resolvent (%d \
            <= m < %d)"
           name n0 n1)
        !p_nothing_built;
      check
        (sprintf
           "%s: for %d <= m < %d the prebound abandons what the build keeps \
            (Q's resolvents are dropped), never the converse"
           name n1 n2)
        (!p_direction && not !agree_p);
      check
        (sprintf "%s: neither switch simplifies more than the build" name)
        !fewer;
      (* the early exit stops P's step at the resolvent that passes the bound:
         at m = n0 the clause set starts at c and passes n0 at the
         (a + b + 1)-th resolvent kept, of the a * b the build simplifies *)
      let _, _, s_off = run ~max_clauses:n0 cls in
      let _, _, s_e = run ~max_clauses:n0 ~early_exit:true cls in
      check
        (sprintf
           "%s: at m = %d the early exit simplifies %d of the build's %d \
            (expected %d of %d)"
           name n0 s_e s_off
           (Int.min (a * b) (a + b + 1))
           (a * b))
        (s_off = a * b && s_e = Int.min (a * b) (a + b + 1)));
  (* a spent budget abandons as a size bound does, putting the clauses back *)
  let cls = family 2 3 3 in
  let o, r, s = run ~max_clauses:1000 ~budget:0 cls in
  check
    (sprintf "budget 0 ms: %s, the input returned, %d simplified" (tag o) s)
    (Stdlib.( = ) o (Some (`Abandoned `Budget)) && phys_equal r cls);
  let o, _, _ = run ~max_clauses:1000 ~budget:600000 cls in
  check (sprintf "budget 600 s: %s" (tag o)) (Stdlib.( = ) o (Some `Kept));
  (* a budget that runs out while the resolvents are normalised stops there:
     the normalisation of a step runs over every resolvent before the size
     guard is first called, so the budget is also read before each one *)
  let big = family 6 12 12 in
  let o0, _, _ = run ~max_clauses:100000 ~budget:600000 big in
  let all = !last_normalised in
  let t0 = Core_unix.gettimeofday () in
  let o1, r1, _ = run ~max_clauses:100000 ~budget:1 big in
  let dt = Core_unix.gettimeofday () -. t0 in
  let part = !last_normalised in
  check
    (sprintf "budget 1 ms on a large step: %s after %d of %d normalisations, under the first step's 72 (%.3f s; unbounded: %s)"
       (tag o1) part all dt (tag o0))
    (Stdlib.( = ) o1 (Some (`Abandoned `Budget)) && phys_equal r1 big && part < all
     (* eliminating [p] first resolves its 6 facts with its 12 uses: without
        the per-resolvent read, the whole first step is normalised *)
     && part < 6 * 12);
  (* [complete_max_resolvents]: F(2,3,3) resolves P (6 resolvents) and then
     Q (18, all dropped by simplification, so the clause bound never fires);
     a bound on the resolvents one step builds abandons at the step that
     passes it, before any of that step's resolvents is normalised, and puts
     the input back, and a bound the steps stay within changes nothing *)
  let cls = family 2 3 3 in
  let with_bound n f =
    Atomic.set PE.complete_max_resolvents n;
    Exn.protect ~f ~finally:(fun () -> Atomic.set PE.complete_max_resolvents None)
  in
  let o, r, _ = with_bound (Some 18) (fun () -> run ~max_clauses:1000 cls) in
  check
    (sprintf "max_resolvents 18 on F(2,3,3): %s, %d clauses" (tag o)
       (Set.length r))
    (Stdlib.( = ) o (Some `Kept));
  let o, r, _ = with_bound (Some 17) (fun () -> run ~max_clauses:1000 cls) in
  let n17 = !last_normalised in
  check
    (sprintf
       "max_resolvents 17 on F(2,3,3): %s, the input returned, %d normalised \
        (P's 6 only)"
       (tag o) n17)
    (Stdlib.( = ) o (Some (`Abandoned `Resolvents)) && phys_equal r cls
    && n17 = 6);
  let o, r, _ = with_bound (Some 5) (fun () -> run ~max_clauses:1000 cls) in
  let n5 = !last_normalised in
  check
    (sprintf
       "max_resolvents 5 on F(2,3,3): %s, the input returned, %d normalised"
       (tag o) n5)
    (Stdlib.( = ) o (Some (`Abandoned `Resolvents)) && phys_equal r cls
    && n5 = 0);
  (* One [PvarEliminator.Make] module is shared by parallel solver domains.
     Its per-elimination state must therefore follow the domain rather than
     the functor instance. *)
  check "complete-elimination state is domain-local"
    (Option.value !domain_state_isolated ~default:false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
