(* Does [PCSatCommon.WordRanges] (behind the preprocessor's
   [word_range_invariants]) keep its contract?

   Checked here, on hand-written clause sets over one unknown [P(w, k)] whose
   fact puts [w] in [[0, 2^64)] and [k] at 0:
   (a) the widths are those of the problem's [int_to_bv]s, and the candidates
       are the integer positions of the ordinary unknowns only;
   (b) with a step that keeps [w] and increments [k] below 64, both ranges are
       inductive; with a step that increments [w] unguarded, the range of [w]
       is dropped and the range of [k] kept; [w]'s range is kept only because
       the body's range is assumed (a step [P(w, k) => P(w, k + 1)] guarded
       by [k < 64] alone keeps it);
   (c) a pure part that applies an unknown gives no range at all;
   (d) the strengthened clause has [not R(t)] for each body atom and is
       implied by the clause (asked of Z3, the unknown read as a free Boolean
       function);
   (e) the strengthened solution, applied to values in range, agrees with the
       solution, and out of range is false.

   Build and run with
     dune build test/word_ranges.exe && ./_build/default/test/word_ranges.exe *)
open Core
open Ast
open Common.Combinator
open Ast.LogicOld
module W = PCSatCommon.WordRanges

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let p = Ident.Pvar "P"
let sorts = [ T_int.SInt; T_int.SInt ]
let w = Ident.Tvar "w"
let k = Ident.Tvar "k"
let v x = Term.mk_var x T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let two64 = T_int.mk_int Z.(shift_left one 64)
let app ts = Atom.mk_pvar_app p sorts ts

let senv =
  Map.Poly.of_alist_exn
    [
      (w, Logic.ExtTerm.of_old_sort T_int.SInt);
      (k, Logic.ExtTerm.of_old_sort T_int.SInt);
    ]

(* a clause [phi \/ heads \/ not bodies] *)
let cl ps ns phi : ClauseOld.t =
  (senv, Set.Poly.of_list ps, Set.Poly.of_list ns, phi)

(* the fact: 0 <= w < 2^64 /\ bit 0 of int_to_bv 64 w is 0 => P(w, 0); the
   bit read is there only to give the problem an int_to_bv *)
let fact =
  cl
    [ app [ v w; i 0 ] ]
    []
    (Formula.or_of
       [
         Formula.mk_atom (T_int.mk_lt (v w) (i 0));
         Formula.mk_atom (T_int.mk_geq (v w) two64);
         Formula.neq
           (T_bv.mk_bvand ~size:(Some 64)
              (T_irb.mk_int_to_bv ~size:(Some 64) (v w))
              (T_bv.bvone ~size:(Some 64) ()))
           (T_bv.bvzero ~size:(Some 64) ());
       ])

(* P(w, k) /\ k < 64 => P(w', k + 1) *)
let step w' =
  cl
    [ app [ w'; T_int.mk_add (v k) (i 1) ] ]
    [ app [ v w; v k ] ]
    (Formula.mk_atom (T_int.mk_geq (v k) (i 64)))

let goal =
  cl [] [ app [ v w; v k ] ] (Formula.mk_atom (T_int.mk_lt (v k) (i 64)))

let fenv () = get_fenv ()

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let kept_of clauses =
  let ws = W.widths_of (List.map clauses ~f:(fun (_, _, _, phi) -> phi)) in
  let cands = W.candidates ~is_ord:(fun _ -> true) ws clauses in
  W.infer ~valid ~cands clauses

let has kept pos = List.exists kept ~f:(fun (_, j, n) -> j = pos && n = 64)

let () =
  (* (a) *)
  let keep = [ fact; step (v w); goal ] in
  check "widths are [64]"
    (List.equal Int.equal
       (W.widths_of (List.map keep ~f:(fun (_, _, _, phi) -> phi)))
       [ 64 ]);
  check "two candidates for an ordinary unknown"
    (List.length (W.candidates ~is_ord:(fun _ -> true) [ 64 ] keep) = 2);
  check "no candidate for an unknown of another kind"
    (List.is_empty (W.candidates ~is_ord:(fun _ -> false) [ 64 ] keep));
  (* (b) *)
  let kept = kept_of keep in
  check "keeping step: both ranges inductive" (has kept 0 && has kept 1);
  let kept2 = kept_of [ fact; step (T_int.mk_add (v w) (i 1)); goal ] in
  check "incrementing step: w's range dropped, k's kept"
    ((not (has kept2 0)) && has kept2 1);
  (* (c) *)
  let impure = cl [] [] (Formula.mk_atom (app [ v w; v k ])) in
  check "a pure part applying an unknown gives nothing"
    (List.is_empty (kept_of [ fact; step (v w); impure ]));
  (* (d) *)
  let s = W.strengthen_clause kept (step (v w)) in
  let _, _, _, phi' = s in
  check "strengthened clause: two body ranges added"
    (List.length (Formula.disjuncts_list_of phi') >= 3);
  (* the clause implies its strengthening, the unknown read as a free
     Boolean function [f] *)
  let f = Ident.Tvar "f" in
  let fapp ts =
    Formula.eq
      (Term.mk_fvar_app f [ T_int.SInt; T_int.SInt ] T_bool.SBool ts)
      (T_bool.mk_true ())
  in
  let to_f (_, ps, ns, phi) =
    let atom a =
      match W.pvar_args a with
      | Some (_, _, ts) -> fapp ts
      | None -> assert false
    in
    Formula.or_of
      (phi
      :: (List.map (Set.to_list ps) ~f:atom
         @ List.map (Set.to_list ns) ~f:(atom >> Formula.mk_neg)))
  in
  check "the clause implies its strengthening"
    (valid (Formula.mk_imply (to_f (step (v w))) (to_f s)));
  check "the strengthening does not imply the clause"
    (not (valid (Formula.mk_imply (to_f s) (to_f (step (v w))))));
  (* (e): P := fun w k. k <= 64 *)
  let exi_senv =
    Map.Poly.singleton (Ident.pvar_to_tvar p)
      (Logic.Sort.mk_fun
         [
           Logic.ExtTerm.of_old_sort T_int.SInt;
           Logic.ExtTerm.of_old_sort T_int.SInt;
           Logic.ExtTerm.SBool;
         ])
  in
  let sol =
    Map.Poly.singleton (Ident.pvar_to_tvar p)
      (Logic.Term.mk_lambda
         [
           (w, Logic.ExtTerm.of_old_sort T_int.SInt);
           (k, Logic.ExtTerm.of_old_sort T_int.SInt);
         ]
         (Logic.ExtTerm.of_old_formula
            (Formula.mk_atom (T_int.mk_leq (v k) (i 64)))))
  in
  let sol' = W.strengthen_solution kept exi_senv sol in
  let at t a b =
    let term =
      Logic.Term.beta_reduction
        (Logic.Term.mk_apps
           (Map.Poly.find_exn t (Ident.pvar_to_tvar p))
           [ Logic.ExtTerm.of_old_term a; Logic.ExtTerm.of_old_term b ])
    in
    Evaluator.simplify
      (Logic.ExtTerm.to_old_fml Map.Poly.empty Map.Poly.empty term)
  in
  List.iter
    [
      (i 5, i 3, true);
      (i 5, i 70, false);
      (i (-1), i 3, false);
      (two64, i 3, false);
      (T_int.mk_int Z.(pred (shift_left one 64)), i 64, true);
    ]
    ~f:(fun (a, b, expect) ->
      let r = at sol' a b in
      check
        (sprintf "strengthened solution at (%s, %s) is %b (got %s)"
           (Term.str_of a) (Term.str_of b) expect (Formula.str_of r))
        (if expect then Formula.is_true r else Formula.is_false r));
  printf "word_ranges: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
