(* The two refinements of the single-constructor split of clause variables.
 *
 * (a) [Evaluator.cancel_seq_concat_equations], behind the preprocessor's
 * [cancel_seq_concat_equations]: is every rewritten formula equivalent to its
 * input in every model?  Asked of Z3 as the validity of [phi <=> f(phi)], on
 * hand cases (a common prefix, a common suffix, both, a full cancellation in an
 * equation and in a disequation, empty sequences inside a chain, a chain
 * nested to the left, an atom under a quantifier) and on random equations
 * between two chains over a small pool of sequence variables and unit
 * sequences, built with a shared prefix and suffix so that the rewrite fires.
 * Also: an atom with nothing in common comes back physically unchanged, and a
 * full cancellation gives [true] / [false].
 *
 * (b) [Evaluator.split_single_cons_free_vars ~selected_only:true], behind
 * [split_single_cons_selected_only]: a variable the clause only passes whole
 * is left alone, a variable read through a selector is split, a field is split
 * only when it is itself read through a selector, and the result is equivalent
 * to the input (asked of Z3 as in test/split_clause_vars.ml, with marker
 * equations linking each split variable to its constructor term).
 *
 * Both switches are off in the shipped configuration and in [Config.make].
 *
 * Build and run with
 *   dune build test/ssv_refine.exe && ./_build/default/test/ssv_refine.exe *)

open Core
open Ast
open Ast.LogicOld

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

let report name phi =
  match valid phi with
  | `Valid ->
      incr ok;
      printf "ok   %s\n" name
  | `Invalid ->
      incr bad;
      printf "FAIL %s: %s\n" name (Formula.str_of phi)
  | `Undecided ->
      incr undecided;
      printf "UNDECIDED %s\n" name

let iv name = Ident.Tvar name
let se = T_int.SInt
let seq_sort = T_seq.SSeq se
let sv name = Term.mk_var (iv name) seq_sort
let unit n = T_seq.mk_unit se (T_int.from_int n)
let ( ++ ) = T_seq.mk_concat se
let empty = T_seq.mk_empty se
let cancel = Evaluator.cancel_seq_concat_equations

let equivalent name phi =
  let out = cancel phi in
  report (name ^ ": equivalent") (Formula.mk_iff phi out);
  out

let () =
  let a = sv "a" and b = sv "b" and c = sv "c" and x = sv "x" and y = sv "y" in
  (* prefix *)
  let out = equivalent "prefix" (Formula.eq (a ++ x) (a ++ y)) in
  check "prefix: x = y"
    (Stdlib.( = ) out (Formula.eq x y));
  (* suffix *)
  let out = equivalent "suffix" (Formula.eq (x ++ c) (y ++ c)) in
  check "suffix: x = y" (Stdlib.( = ) out (Formula.eq x y));
  (* both, left-nested chains and an empty sequence inside *)
  ignore
    (equivalent "both ends, nested, empties"
       (Formula.eq ((a ++ empty) ++ (x ++ (b ++ c))) (a ++ ((y ++ b) ++ c))));
  (* the map_ext shape *)
  let out =
    equivalent "chain against chain" (Formula.eq (a ++ x) ((a ++ b) ++ c))
  in
  check "chain against chain: x = b ++ c" (Stdlib.( = ) out (Formula.eq x (b ++ c)));
  (* disequation *)
  ignore (equivalent "disequation" (Formula.neq (a ++ x ++ c) (a ++ y ++ c)));
  (* full cancellation *)
  let out = equivalent "full, equation" (Formula.eq (a ++ b) (a ++ b)) in
  check "full, equation: true" (Formula.is_true out);
  let out = equivalent "full, disequation" (Formula.neq (a ++ b) (a ++ b)) in
  check "full, disequation: false" (Formula.is_false out);
  (* one side emptied *)
  ignore (equivalent "one side emptied" (Formula.eq (a ++ x) a));
  (* units *)
  ignore
    (equivalent "units" (Formula.eq (unit 1 ++ x ++ unit 2) (unit 1 ++ y ++ unit 2)));
  (* different units stay *)
  let phi = Formula.eq (unit 1 ++ x) (unit 2 ++ y) in
  check "different first operands: physically unchanged"
    (Stdlib.( == ) (cancel phi) phi);
  (* under a quantifier *)
  ignore
    (equivalent "under a quantifier"
       (Formula.mk_exists [ (iv "x", seq_sort) ]
          (Formula.and_of
             [ Formula.eq (a ++ x) ((a ++ b) ++ c); Formula.neq x empty ])));
  (* nothing to cancel *)
  let phi = Formula.eq (a ++ x) (y ++ b) in
  check "nothing in common: physically unchanged" (Stdlib.( == ) (cancel phi) phi);
  (* random equations with a shared prefix and suffix *)
  let pool = [| sv "a"; sv "b"; sv "c"; sv "x"; sv "y"; unit 0; unit 1; empty |] in
  let rnd = Random.State.make [| 20261004 |] in
  let chain n =
    List.init n ~f:(fun _ -> pool.(Random.State.int rnd (Array.length pool)))
  in
  (* a random association of the operands, so nested chains are exercised *)
  let rec build = function
    | [] -> empty
    | [ t ] -> t
    | ts ->
        let k = 1 + Random.State.int rnd (List.length ts - 1) in
        let l, r = List.split_n ts k in
        build l ++ build r
  in
  let fired = ref 0 in
  for i = 1 to 60 do
    let p = chain (Random.State.int rnd 3) and s = chain (Random.State.int rnd 3) in
    let l = chain (Random.State.int rnd 3) and r = chain (Random.State.int rnd 3) in
    let lhs = build (p @ l @ s) and rhs = build (p @ r @ s) in
    let phi =
      if Random.State.bool rnd then Formula.eq lhs rhs else Formula.neq lhs rhs
    in
    let out = cancel phi in
    if not (Stdlib.( == ) out phi) then incr fired;
    match valid (Formula.mk_iff phi out) with
    | `Valid -> incr ok
    | `Invalid ->
        incr bad;
        printf "FAIL random %d: %s  ~>  %s\n" i (Formula.str_of phi)
          (Formula.str_of out)
    | `Undecided ->
        incr undecided;
        printf "UNDECIDED random %d\n" i
  done;
  printf "random: 60 cases, rewrite fired on %d\n" !fired;
  check "random: the rewrite fired on some" (!fired > 10)

(* (b) *)
let mk_single name cons sels =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons cons
       ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt)))

let pair_dt = mk_single "P2" "p2" [ ("p2.0", T_int.SInt); ("p2.1", T_int.SInt) ]
let pair_sort = T_dt.SDT pair_dt
let nest_dt = mk_single "N2" "n2" [ ("n2.0", pair_sort); ("n2.1", T_int.SInt) ]
let nest_sort = T_dt.SDT nest_dt
let sel dt name t = T_dt.mk_sel dt name t
let var name sort = Term.mk_var (iv name) sort
let split = Evaluator.split_single_cons_free_vars ~selected_only:true
let marker v = iv ("marker_" ^ Ident.name_of_tvar v)

let () =
  let u = var "u" pair_sort and v = var "v" pair_sort and w = var "w" nest_sort in
  let pv = Ident.Pvar "P" in
  let senv =
    Map.Poly.of_alist_exn
      [ (iv "u", pair_sort); (iv "v", pair_sort); (iv "w", nest_sort) ]
  in
  (* u read through a selector; v passed whole; w read only at n2.1, its pair
     field passed whole *)
  let phi =
    Formula.or_of
      [
        Formula.gt (sel pair_dt "p2.0" u) (T_int.from_int 0);
        Formula.mk_atom (Atom.mk_pvar_app pv [ pair_sort; pair_sort ] [ v; sel nest_dt "n2.0" w ]);
        Formula.eq (sel nest_dt "n2.1" w) (sel pair_dt "p2.1" u);
      ]
  in
  let marked =
    Formula.and_of
      (phi
      :: List.map [ (iv "u", pair_sort); (iv "v", pair_sort); (iv "w", nest_sort) ]
           ~f:(fun (x, s) -> Formula.eq (Term.mk_var x s) (Term.mk_var (marker x) s)))
  in
  let senv', out, n = split senv marked in
  check "selected only: two variables split (u, w)" (n = 2);
  check "selected only: v left whole" (Map.Poly.mem senv' (iv "v"));
  check "selected only: u and w gone" (not (Map.Poly.mem senv' (iv "u") || Map.Poly.mem senv' (iv "w")));
  check "selected only: w's pair field kept whole (one pair-sorted field)"
    (Map.Poly.count senv' ~f:(Stdlib.( = ) pair_sort) = 2);
  let term_of x =
    List.find_map (Set.to_list (Formula.atoms_of out |> fst)) ~f:(function
      | Atom.App (Predicate.Psym T_bool.Eq, [ t; Term.Var (m, _, _) ], _)
        when Ident.tvar_equal m (marker x) ->
          Some t
      | _ -> None)
  in
  (match (term_of (iv "u"), term_of (iv "w")) with
  | Some tu, Some tw ->
      report "selected only: equivalent"
        (Formula.mk_imply
           (Formula.and_of [ Formula.eq u tu; Formula.eq w tw ])
           (Formula.mk_iff marked out))
  | _ -> check "selected only: replacement terms found" false);
  (* nested read: the field read through a selector is split too *)
  let phi2 = Formula.gt (sel pair_dt "p2.0" (sel nest_dt "n2.0" w)) (T_int.from_int 0) in
  let senv2', _, _ = split (Map.Poly.of_alist_exn [ (iv "w", nest_sort) ]) phi2 in
  check "selected only: a field read through a selector is split"
    (Map.Poly.for_all senv2' ~f:(Stdlib.( = ) T_int.SInt));
  (* nothing read: untouched *)
  let phi3 = Formula.mk_atom (Atom.mk_pvar_app pv [ pair_sort ] [ v ]) in
  let senv3 = Map.Poly.of_alist_exn [ (iv "v", pair_sort) ] in
  let senv3', out3, n3 = split senv3 phi3 in
  check "selected only: a whole-only variable is untouched"
    (n3 = 0 && Stdlib.( == ) out3 phi3 && Map.Poly.equal Stdlib.( = ) senv3 senv3');
  (* the switches *)
  (match
     Preprocessing.Preprocessor.Config.of_yojson
       (Yojson.Safe.from_file "config/pcsat/preprocessor/enable.json")
   with
  | Ok cfg ->
      (* the decided defaults (2026-11-04): the selected split on, kept outside the upper-bound probe; the
         sequence-concatenation cancellation off, since it alone caused a confirmed Thrust loss *)
      check "switches: the shipped configuration reads the split as selected and outside the probe, the cancellation off"
        ((match cfg.clauses.split_single_cons with
          | Split_single_cons { selected_only; outside_upper_bound_probe; _ } ->
              selected_only && outside_upper_bound_probe
          | No_single_cons_split -> false)
        && not cfg.clauses.cancel_seq_concat_equations)
  | Error e -> check ("switches: configuration loads (" ^ e ^ ")") false);
  (* Config.make pins the split off: the engines that convert through it (MuCyc, MuStrat, ...) need preprocessing
     to collapse a predicate-free residual to a constant, which the split can prevent *)
  let cfg = Preprocessing.Preprocessor.Config.make true false 4 0 true in
  check "switches: Config.make leaves both off"
    ((match cfg.clauses.split_single_cons with
          | Split_single_cons { selected_only; _ } -> not selected_only
          | No_single_cons_split -> true)
    && not cfg.clauses.cancel_seq_concat_equations);
  printf "\nssv_refine: %d ok, %d FAILED, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
