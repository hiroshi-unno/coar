(* Does replacing a piece's positive universals by fresh free variables, before
 * the sequence instantiation of the zero-unknown verdict, make the terms built
 * from those variables candidate witnesses, and change nothing with the switch
 * off or where there is no such universal?  The sequence instantiation offers
 * as a witness of a sequence existential only terms that mention no enclosing
 * binder, so a conclusion
 *   forall sab sbc. (A(sab) /\ A(sbc) /\ law) => exists s. len s >= 42,
 *   law = forall l1 l3. A(l1) /\ A(l3) => A(l1 ++ l3),   A(x) = len x >= 1
 * never has [sab ++ sbc] tried for [s]: [sab] and [sbc] are bound, so neither
 * they nor the law's instance at them (which would write [sab ++ sbc] for the
 * second pass) are candidates.  Checked below, with every form the verdict
 * would ask recorded and nothing asked of a solver:
 *   - switch on: some form holds the goal's instance at the concatenation of
 *     two fresh free variables (the renamed [sab] and [sbc]);
 *   - switch off: no form does, and the plain form is exactly the plain
 *     instantiation of the piece as built without the switch;
 *   - a clause with no positive universal is left as it is by the rewrite,
 *     and its plain form is the same with the switch on and off;
 *   - the rewrite leaves a universal under an existential alone.
 *
 * Build and run with
 *   dune build test/seq_skolem_positive.exe && ./_build/default/test/seq_skolem_positive.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let si = T_seq.SSeq T_int.SInt
let var n = Term.mk_var (Ident.Tvar n) si
let int n = T_int.mk_int (Z.of_int n)
let cat a b = T_seq.mk_concat T_int.SInt a b
let len = T_seq.mk_len T_int.SInt
let a x = Formula.geq (len x) (int 1)

let forall ns body =
  Formula.mk_forall (List.map ns ~f:(fun n -> (Ident.Tvar n, si))) body

let exists ns body =
  Formula.mk_exists (List.map ns ~f:(fun n -> (Ident.Tvar n, si))) body

let law =
  forall [ "l1"; "l3" ]
    (Formula.mk_imply
       (Formula.mk_and (a (var "l1")) (a (var "l3")))
       (a (cat (var "l1") (var "l3"))))

let goal = exists [ "s" ] (Formula.geq (len (var "s")) (int 42))

let clause =
  forall [ "sab"; "sbc" ]
    (Formula.mk_imply
       (Formula.and_of [ a (var "sab"); a (var "sbc"); law ])
       goal)

(* a clause whose only universal is a premise's (negative), and a positive
   existential over free sequences *)
let clause_no_pos =
  Formula.mk_imply (Formula.and_of [ a (var "t"); a (var "u"); law ]) goal

(* every form [prove_valid] asks, in order; none is proved *)
let forms_asked ~switch c =
  Inst.skolemize_positive_universals_before_instantiation := switch;
  let asked = ref [] in
  let r =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.skolemize_positive_universals_before_instantiation := false;
  (r, List.rev !asked)

let original_names = [ "sab"; "sbc"; "l1"; "l3"; "s"; "t"; "u" ]

(* whether [phi] has an atom mentioning 42 (the goal's) that holds a
   concatenation of two distinct variables, neither an original name *)
let goal_at_fresh_concat phi =
  let pos, neg = Formula.atoms_of phi in
  List.exists
    (Set.to_list (Set.union pos neg))
    ~f:(fun at ->
      let f = Formula.mk_atom at in
      let terms = Formula.filtered_terms_of f ~f:(fun _ -> true) in
      Set.exists terms ~f:(fun t -> Stdlib.( = ) t (int 42))
      && Set.exists terms ~f:(function
        | Term.FunApp
            ( T_seq.SqConcat _,
              [ Term.Var (Ident.Tvar x, _, _); Term.Var (Ident.Tvar y, _, _) ],
              _ ) ->
            String.(x <> y)
            && (not (List.mem original_names x ~equal:String.equal))
            && not (List.mem original_names y ~equal:String.equal)
        | _ -> false))

let plain_of c =
  let piece = Ast.Evaluator.simplify (Formula.nnf_of c) in
  Inst.right_nest_concats (Inst.instantiate piece)

let () =
  let r_on, on = forms_asked ~switch:true clause in
  let r_off, off = forms_asked ~switch:false clause in
  check "on: answer is Undecided (nothing proved)"
    (Stdlib.( = ) r_on `Undecided);
  check "off: answer is Undecided (nothing proved)"
    (Stdlib.( = ) r_off `Undecided);
  check "on: some form instantiates s at the fresh sab ++ sbc"
    (List.exists on ~f:goal_at_fresh_concat);
  check "off: no form instantiates s at a concatenation of two variables"
    (not (List.exists off ~f:goal_at_fresh_concat));
  check "off: the plain form is the piece's plain instantiation"
    (match List.last off with
    | Some f -> Stdlib.( = ) f (plain_of clause)
    | None -> false);
  check "off: as many forms as the piece has without the switch"
    (List.length off
    = 1
      + List.length
          (Inst.deep_forms (Ast.Evaluator.simplify (Formula.nnf_of clause))));
  let piece_no_pos = Ast.Evaluator.simplify (Formula.nnf_of clause_no_pos) in
  check "no positive universal: the rewrite leaves the piece as it is"
    (Stdlib.( = )
       (Inst.skolemize_positive_universals piece_no_pos)
       piece_no_pos);
  let _, on2 = forms_asked ~switch:true clause_no_pos in
  let _, off2 = forms_asked ~switch:false clause_no_pos in
  check "no positive universal: the plain form is the same on and off"
    (Stdlib.( = ) (List.last on2) (List.last off2));
  check
    "no positive universal: the plain form is the piece's plain instantiation"
    (Stdlib.( = ) (List.last on2) (Some (plain_of clause_no_pos)));
  let under_ex =
    exists [ "w" ] (forall [ "z" ] (Formula.eq (var "w") (var "z")))
  in
  check "a universal under an existential is left alone"
    (Stdlib.( = ) (Inst.skolemize_positive_universals under_ex) under_ex);
  printf "seq_skolem_positive: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
