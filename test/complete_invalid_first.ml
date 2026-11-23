(* Does the complete elimination's short pass ([preprocessor.elimination.complete]'s
 * [invalid_first_ms], [PvarEliminator.InvalidFirst]) abandon a step only where
 * the early exit abandons it, and leave every kept attempt as it was?
 *
 * (1) [ClauseOld.validity_question] is the question [ClauseOld.simplify]
 *     asks: on hand clauses and every oracle answer, [`Dropped] means [None]
 *     with nothing asked, [`Kept] [Some _] with nothing asked, [`Ask q] exactly
 *     the one question [q], [None] exactly on [`Valid], and a kept clause has
 *     the input's environment and atoms.
 * (2) [InvalidFirst.lower_bound] counts distinct triples not held by the
 *     clauses outside the step: duplicates and triples of outside clauses
 *     are not counted; two mutants (no deduplication, outside clauses not
 *     excluded) over-count and are caught.
 * (3) On the family F(a, b, c) of test/complete_prebound.ml, for every bound
 *     m, the early exit with and without the pass: the same outcome and the
 *     same clause set, never more full simplifications with it, and for
 *     a + b + c <= m < c + a * b (where P's step is abandoned) none at all:
 *     P's resolvents' questions are invalid at once, so the short pass alone
 *     abandons the step.
 * (4) On a family G(a, b, c) whose second step (Q's) has a * b * c
 *     resolvents with pairwise different atoms (each carries the premises
 *     S(200+i), S(100+j), S(k) of an unknown S resolved last) and a
 *     question that is valid but not decided by simplification, so every
 *     resolvent is dropped and the step builds no clause: for every bound m
 *     the same outcome and clause set as the early exit, and for
 *     c + 2 + a * b <= m < 2 + a * b * c the step is kept.  A pass that counted every
 *     asked resolvent as kept would abandon Q's step there.
 *
 *   dune build test/complete_invalid_first.exe && ./_build/default/test/complete_invalid_first.exe *)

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
let s_pv = Ident.Pvar "S"

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lint; lbool ]);
      (Ident.Tvar "Q", Logic.Sort.mk_fun [ lint; lint; lbool ]);
      (Ident.Tvar "S", Logic.Sort.mk_fun [ lint; lbool ]);
    ]

let senv names =
  Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, lint)))

let papp x = Atom.mk_pvar_app p [ int_s ] [ x ]
let qapp x y = Atom.mk_pvar_app q [ int_s; int_s ] [ x; y ]
let sapp x = Atom.mk_pvar_app s_pv [ int_s ] [ x ]

(* G(a, b, c): P(x) <= S(200+i) for x >= i; Q(y, j) <= P(y) /\ S(100+j);
   (z + w + u >= 2 - k) \/ u < 0 <= Q(z, w) /\ S(k); S(x) for x < 0 and for
   x >= 0.  P (a * b resolvents) is resolved first, then Q, then S, whose
   pc * nc is the largest.  Q's resolvents
   x < i \/ x + j + u >= 2 - k \/ u < 0 <= S(200+i) /\ S(100+j) /\ S(k)
   have ground atoms, pairwise different, so their whole pure part is the
   question, which is valid (x >= i >= 1, j >= 1, u >= 0) and needs two
   variables combined *)
let family_g a b c : ClauseOld.t Set.Poly.t =
  Set.Poly.of_list
  @@ List.init a ~f:(fun i ->
      ( senv [ "x" ],
        Set.Poly.singleton (papp (v "x")),
        Set.Poly.singleton (sapp (num (200 + i + 1))),
        Formula.lt (v "x") (num (i + 1)) ))
  @ List.init b ~f:(fun j ->
      ( senv [ "y" ],
        Set.Poly.singleton (qapp (v "y") (num (j + 1))),
        Set.Poly.of_list [ papp (v "y"); sapp (num (100 + j + 1)) ],
        Formula.mk_false () ))
  @ List.init c ~f:(fun k ->
      ( senv [ "z"; "w"; "u" ],
        Set.Poly.empty,
        Set.Poly.of_list [ qapp (v "z") (v "w"); sapp (num (k + 1)) ],
        Formula.or_of
          [
            Formula.geq
              (T_int.mk_add (T_int.mk_add (v "z") (v "w")) (v "u"))
              (num (2 - (k + 1)));
            Formula.lt (v "u") (num 0);
          ] ))
  @ [
      (senv [ "x" ], Set.Poly.singleton (sapp (v "x")), Set.Poly.empty,
       Formula.geq (v "x") (num 0));
      (senv [ "x" ], Set.Poly.singleton (sapp (v "x")), Set.Poly.empty,
       Formula.lt (v "x") (num 0));
    ]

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

let run ~max_clauses ?(prebound = false) ?(early_exit = false) ?budget ?invalid_first cls =
  Atomic.set PE.invalid_first_ms invalid_first;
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
  let eliminable = Set.Poly.of_list [ p; q; s_pv ] in
  let efuv = Qelim.elim_free_univ_vars_old Map.Poly.empty exi_senv in
  let res = E.elim_pvars_by_resolution efuv exi_senv eliminable cls in
  last_normalised := !(E.resolvents_normalised ());
  ((!(E.complete_outcome ()) :> outcome), res, !(E.resolvents_simplified ()))


(* (1) the question *)
let () =
  let unknowns = Set.Poly.of_list [ Ident.Tvar "P"; Ident.Tvar "Q" ] in
  let clauses =
    [
      (senv [ "x" ], Set.Poly.singleton (papp (v "x")), Set.Poly.empty,
       Formula.neq (v "x") (num 1));
      (senv [ "x"; "z" ], Set.Poly.singleton (papp (v "x")), Set.Poly.empty,
       Formula.or_of [ Formula.neq (v "x") (num 1); Formula.gt (v "z") (num 3) ]);
      (senv [ "z" ], Set.Poly.empty, Set.Poly.empty, Formula.gt (v "z") (num 3));
      (senv [ "x" ], Set.Poly.singleton (papp (v "x")),
       Set.Poly.singleton (papp (v "x")), Formula.mk_false ());
    ]
  in
  List.iteri clauses ~f:(fun i cl ->
      List.iter [ `Valid; `Invalid; `Unknown ] ~f:(fun answer ->
          let asked = ref [] in
          let check_valid phi =
            asked := phi :: !asked;
            answer
          in
          let r = ClauseOld.simplify unknowns check_valid cl in
          let triple_kept =
            match r with
            | None -> true
            | Some c ->
                Stdlib.( = ) (PE.InvalidFirst.triple c) (PE.InvalidFirst.triple cl)
          in
          let name = sprintf "clause %d, answer %s" i
              (match answer with `Valid -> "valid" | `Invalid -> "invalid" | `Unknown -> "unknown") in
          check (name ^ ": a kept clause keeps its triple") triple_kept;
          match ClauseOld.validity_question unknowns cl with
          | `Dropped ->
              check (name ^ ": dropped, nothing asked")
                (Option.is_none r && List.is_empty !asked)
          | `Kept ->
              check (name ^ ": kept, nothing asked")
                (Option.is_some r && List.is_empty !asked)
          | `Ask q ->
              check (name ^ ": the one question asked")
                (match !asked with [ q' ] -> Stdlib.( = ) q q' | _ -> false);
              check (name ^ ": dropped exactly on valid")
                (Bool.equal (Option.is_none r)
                   (match answer with `Valid -> true | _ -> false))))

(* (2) the count *)
let () =
  let cl x k = (senv [ x ], Set.Poly.singleton (qapp (v x) (num k)), Set.Poly.empty,
                Formula.mk_true ()) in
  let r1 = cl "a" 1 and r2 = cl "b" 2 and r3 = cl "c" 3 in
  let r1' = (fun (s, p, n, _) -> (s, p, n, Formula.gt (v "a") (num 0))) r1 in
  let rest = [ cl "d" 4 ] in
  let rest_triples = List.map rest ~f:PE.InvalidFirst.triple in
  let lb certain = PE.InvalidFirst.lower_bound ~rest_size:1 ~rest_triples ~certain in
  check "three distinct resolvents count three" (lb [ r1; r2; r3 ] = 4);
  check "a resolvent with the triple of another counts once" (lb [ r1; r1'; r2 ] = 3);
  check "a resolvent with an outside clause's triple is not counted"
    (lb [ r1; cl "d" 4 ] = 2);
  let mutant_nodedup certain = 1 + List.length certain in
  let mutant_norest certain =
    PE.InvalidFirst.lower_bound ~rest_size:1 ~rest_triples:[] ~certain
  in
  check "mutant without deduplication over-counts (caught)"
    (mutant_nodedup [ r1; r1'; r2 ] <> lb [ r1; r1'; r2 ]);
  check "mutant counting outside triples over-counts (caught)"
    (mutant_norest [ r1; cl "d" 4 ] <> lb [ r1; cl "d" 4 ])

(* (3) the family *)
let () =
  List.iter
    [ (2, 3, 3); (2, 4, 3); (3, 3, 4) ]
    ~f:(fun (a, b, c) ->
      let cls = family a b c in
      let n0 = a + b + c and n1 = c + (a * b) and n2 = a * b * c in
      let name = sprintf "F(%d,%d,%d)" a b c in
      let agree = ref true and fewer = ref true and none = ref true in
      for m = 1 to n2 + 2 do
        let o_e, r_e, s_e = run ~max_clauses:m ~early_exit:true cls in
        let o_i, r_i, s_i =
          run ~max_clauses:m ~early_exit:true ~invalid_first:200 cls
        in
        let same =
          Bool.equal (abandoned o_e) (abandoned o_i)
          && (if abandoned o_e then phys_equal r_i cls
              else Set.length r_i = Set.length r_e)
        in
        if not same then (
          agree := false;
          printf "  m=%d: invalid-first %s, early exit %s\n" m (tag o_i) (tag o_e));
        if s_i > s_e then fewer := false;
        if m >= n0 && m < n1 && s_i <> 0 then (
          none := false;
          printf "  m=%d: %d full simplifications\n" m s_i)
      done;
      check (sprintf "%s: the same outcome and clause set as the early exit, m = 1..%d" name (n2 + 2)) !agree;
      check (sprintf "%s: never more full simplifications" name) !fewer;
      check
        (sprintf "%s: P's step abandoned by the short pass alone (%d <= m < %d)" name n0 n1)
        !none)

(* (4) the family with valid resolvents *)
let () =
  List.iter
    [ (2, 4, 4); (2, 3, 4) ]
    ~f:(fun (a, b, c) ->
      let cls = family_g a b c in
      let n1 = c + 2 + (a * b) and n2 = 2 + (a * b * c) in
      let name = sprintf "G(%d,%d,%d)" a b c in
      let agree = ref true and fewer = ref true and kept = ref true in
      for m = 1 to n2 + 2 do
        let o_e, r_e, s_e = run ~max_clauses:m ~early_exit:true cls in
        let o_i, r_i, s_i =
          run ~max_clauses:m ~early_exit:true ~invalid_first:200 cls
        in
        let same =
          Bool.equal (abandoned o_e) (abandoned o_i)
          && (if abandoned o_e then phys_equal r_i cls
              else Set.length r_i = Set.length r_e)
        in
        if not same then (
          agree := false;
          printf "  m=%d: invalid-first %s, early exit %s\n" m (tag o_i) (tag o_e));
        if s_i > s_e then fewer := false;
        if m >= n1 && m < n2 && abandoned o_i then (
          kept := false;
          printf "  m=%d: abandoned (%s)\n" m (tag o_i))
      done;
      check (sprintf "%s: the same outcome and clause set as the early exit, m = 1..%d" name (n2 + 2)) !agree;
      check (sprintf "%s: never more full simplifications" name) !fewer;
      check
        (sprintf "%s: Q's step, whose resolvents are all dropped, kept (%d <= m < %d)" name n1 n2)
        !kept);
  Atomic.set PE.invalid_first_ms None;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
