(* Are the two switchable candidate rules of the zero-unknown verdict's
 * sequence instantiation offered exactly where their shape is there, and is
 * nothing changed with their switches off?
 *
 * The prepend rule ([SeqInstantiation.prepend_unit_candidates]): in
 *   len ((x11 ++ [x10]) ++ [x9]) != 3 \/ nth [x4] k0 != x4
 *     \/ exists s e1 e2. len ((s ++ [e1]) ++ [e2]) >= 3 /\ nth s 0 = e1
 * matching [s ++ [e1] ++ [e2]] against the clause term leaves [x11] for [s],
 * and the step's item [x4] prepended to it, [[x4] ++ x11], is offered first
 * (a singleton the match consumed, [x10] or [x9], after it).
 *
 * The pointwise-concatenation rule ([pointwise_concat_candidates]): in
 *   (exists k. 0 <= k < len x1 /\ nth x1 k != 10 * nth x0 k + len z)
 *     \/ (exists k. 0 <= k < 1 /\ nth [x26] k != 10 * nth [y] k)
 *     \/ exists s. len s = len (x1 ++ [x26])
 *          /\ forall k. k < 0 \/ k >= len (x1 ++ [x26])
 *                       \/ nth (x1 ++ [x26]) k = 10 * nth s k
 * the goal holds at [x0 ++ [y]], which the piece never writes; it is
 * offered, nothing is offered when the element premise is missing, and with
 * [y] bound by a premise's universal it is a candidate only once that
 * universal is skolemized.  With the switch set, a disjunction whose
 * distribution would exceed the piece bound is split along one side.
 *
 * Nothing is asked of a solver: every form the verdict would ask is recorded
 * by a stub.
 *
 * Build and run with
 *   dune build test/seq_prepend_pointwise.exe && ./_build/default/test/seq_prepend_pointwise.exe *)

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

let se = T_int.SInt
let si = T_seq.SSeq se
let svar n = Term.mk_var (Ident.Tvar n) si
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let cat a b = T_seq.mk_concat se a b
let unit e = T_seq.mk_unit se e
let len s = T_seq.mk_len se s
let nth s k = T_seq.mk_nth se s k
let ten t = T_int.mk_mul (int 10) t
let mentions f t = not (Set.is_empty (Formula.filtered_terms_of f ~f:(Stdlib.( = ) t)))

(* [f] printed with its fresh names numbered by first occurrence: the integer
   instantiation draws fresh names, so two runs name alike forms apart *)
let canon f =
  let re = Str.regexp "#tvar[0-9]+" in
  let seen = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun s ->
      let v = Str.matched_string s in
      let n =
        Hashtbl.find_or_add seen v ~default:(fun () -> Hashtbl.length seen)
      in
      sprintf "#f%d" n)
    (Formula.str_of f)

(* every instance built for the binder [v] and every form [prove_valid] asks,
   with the prepend switch, the pointwise switch and skolemization as given *)
let run ?(prepend = false) ?(pointwise = false) ?(skolem = false) v c =
  Inst.prepend_unit_candidates := prepend;
  Inst.pointwise_concat_candidates := pointwise;
  Inst.skolemize_positive_universals_before_instantiation := skolem;
  let instances = ref [] in
  Inst.census :=
    Some
      (fun step choices is ->
        if
          String.equal step "seq"
          && List.exists choices ~f:(fun (x, _) -> Ident.tvar_equal x v)
        then instances := is @ !instances);
  let asked = ref [] in
  let _ =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.prepend_unit_candidates := false;
  Inst.pointwise_concat_candidates := false;
  Inst.skolemize_positive_universals_before_instantiation := false;
  Inst.census := None;
  (!instances, List.rev !asked)

(* the prepend rule *)
let () =
  let x11 = svar "x11" and x10 = ivar "x10" and x9 = ivar "x9"
  and x4 = ivar "x4" and k0 = ivar "k0" in
  let s = Ident.Tvar "s" and e1 = Ident.Tvar "e1" and e2 = Ident.Tvar "e2" in
  let sv = Term.mk_var s si
  and e1v = Term.mk_var e1 T_int.SInt
  and e2v = Term.mk_var e2 T_int.SInt in
  let body =
    Formula.mk_and
      (Formula.geq (len (cat (cat sv (unit e1v)) (unit e2v))) (int 3))
      (Formula.eq (nth sv (int 0)) e1v)
  in
  let goal =
    Formula.mk_exists [ (s, si); (e1, T_int.SInt); (e2, T_int.SInt) ] body
  in
  let premises =
    [
      Formula.neq (len (cat (cat x11 (unit x10)) (unit x9))) (int 3);
      Formula.neq (nth (unit x4) k0) x4;
    ]
  in
  let piece = Formula.or_of (premises @ [ goal ]) in
  let cands = Inst.prepend_unit_candidates_for ~whole:piece s se body in
  let want = cat (unit x4) x11 in
  check "prepend: [x4] ++ x11 is offered first"
    (match cands with t :: _ -> Stdlib.( = ) t want | [] -> false);
  check "prepend: a consumed singleton is offered after it"
    (List.mem cands (cat (unit x10) x11) ~equal:Stdlib.( = ));
  check "prepend: at most the bound"
    (List.length cands <= Inst.max_prepend_unit_candidates);
  let short = Formula.or_of [ Formula.neq (len x11) (int 3); goal ] in
  check "prepend: no clause term to match, nothing offered"
    (List.is_empty (Inst.prepend_unit_candidates_for ~whole:short s se body));
  let on, _ = run ~prepend:true s piece in
  let off, _ = run s piece in
  check "prepend on: s is instantiated at [x4] ++ x11"
    (List.exists on ~f:(fun f -> mentions f want));
  check "prepend off: no instance at [x4] ++ x11"
    ((not (List.is_empty off)) && not (List.exists off ~f:(fun f -> mentions f want)));
  let _, on2 = run ~prepend:true s short in
  let _, off2 = run s short in
  check "prepend: no match, the forms are the same on and off"
    (List.equal Stdlib.( = ) on2 off2)

(* the pointwise-concatenation rule *)
let () =
  let x0 = svar "x0" and x1 = svar "x1" and x26 = ivar "x26" in
  (* a third sequence in the premise's atom, so that [x0] and [x1] are not
     partners (whose variants would offer [x0 ++ [y]] with the switch off) *)
  let z = svar "z" in
  let y = Ident.Tvar "y" in
  let yv = Term.mk_var y T_int.SInt in
  let k = Ident.Tvar "k" and s = Ident.Tvar "s" in
  let kv = Term.mk_var k T_int.SInt and sv = Term.mk_var s si in
  let w = cat x1 (unit x26) in
  let in_range lo hi = Formula.mk_and (Formula.leq lo kv) (Formula.lt kv hi) in
  let prem1 =
    Formula.mk_exists [ (k, T_int.SInt) ]
      (Formula.mk_and (in_range (int 0) (len x1))
         (Formula.neq (nth x1 kv) (T_int.mk_add (ten (nth x0 kv)) (len z))))
  in
  let prem2 =
    Formula.mk_exists [ (k, T_int.SInt) ]
      (Formula.mk_and (in_range (int 0) (int 1))
         (Formula.neq (nth (unit x26) kv) (ten (nth (unit yv) kv))))
  in
  let body =
    Formula.mk_and
      (Formula.eq (len sv) (len w))
      (Formula.mk_forall [ (k, T_int.SInt) ]
         (Formula.or_of
            [
              Formula.lt kv (int 0);
              Formula.geq kv (len w);
              Formula.eq (nth w kv) (ten (nth sv kv));
            ]))
  in
  let goal = Formula.mk_exists [ (s, si) ] body in
  let piece = Formula.or_of [ prem1; prem2; goal ] in
  let want = cat x0 (unit yv) in
  let cands = Inst.pointwise_concat_candidates_for ~whole:piece s se body in
  check "pointwise: x0 ++ [y] is offered"
    (List.mem cands want ~equal:Stdlib.( = ));
  check "pointwise: at most the bound"
    (List.length cands <= Inst.max_pointwise_concat_candidates);
  let no_elem = Formula.or_of [ prem1; goal ] in
  check "pointwise: no element premise, nothing offered"
    (List.is_empty
       (Inst.pointwise_concat_candidates_for ~whole:no_elem s se body));
  let on, _ = run ~pointwise:true s piece in
  let off, _ = run s piece in
  check "pointwise on: s is instantiated at x0 ++ [y]"
    (List.exists on ~f:(fun f -> mentions f want));
  check "pointwise off: no instance at x0 ++ [y]"
    ((not (List.is_empty off)) && not (List.exists off ~f:(fun f -> mentions f want)));
  (* the item bound by a premise's universal: [forall y. prem2] *)
  let bound_piece =
    Formula.or_of [ prem1; Formula.mk_forall [ (y, T_int.SInt) ] prem2; goal ]
  in
  let x0_then_unit f =
    not
      (Set.is_empty
         (Formula.filtered_terms_of f ~f:(function
           | Term.FunApp
               (T_seq.SqConcat _, [ a; Term.FunApp (T_seq.SqUnit _, _, _) ], _)
             ->
               Stdlib.( = ) a x0
           | _ -> false)))
  in
  let nosk, _ = run ~pointwise:true s bound_piece in
  let sk, _ = run ~pointwise:true ~skolem:true s bound_piece in
  check "pointwise, item under a universal, not skolemized: no x0 ++ [_]"
    (not (List.exists nosk ~f:x0_then_unit));
  check "pointwise, item under a universal, skolemized: x0 ++ [c] offered"
    (List.exists sk ~f:x0_then_unit);
  let _, on2 = run ~pointwise:true s no_elem in
  let _, off2 = run s no_elem in
  check "pointwise: no match, the forms are the same on and off (up to fresh names)"
    (List.equal String.equal (List.map on2 ~f:canon) (List.map off2 ~f:canon))

(* the one-sided split beyond the piece bound *)
let () =
  let a i = Formula.eq (ivar (sprintf "a%d" i)) (int 0) in
  let b i = Formula.eq (ivar (sprintf "b%d" i)) (int 0) in
  let g i = Formula.eq (ivar (sprintf "g%d" i)) (int 0) in
  let phi =
    Formula.or_of
      (Formula.and_of (List.init 5 ~f:g)
      :: List.init 4 ~f:(fun i -> Formula.mk_and (a i) (b i)))
  in
  let atoms f = Set.Poly.of_list (List.map (Inst.atoms_anywhere f) ~f:Atom.str_of) in
  let off = Inst.pieces phi in
  Inst.pointwise_concat_candidates := true;
  let on = Inst.pieces phi in
  Inst.pointwise_concat_candidates := false;
  check "split off: 80 > 64, kept whole" (List.length off = 1);
  check "split on: more than one piece, at most the bound"
    (List.length on > 1 && List.length on <= Inst.max_pieces);
  check "split on: every piece a disjunction of the formula's atoms"
    (List.for_all on ~f:(fun p -> Set.is_subset (atoms p) ~of_:(atoms phi)));
  let key f = List.hd_exn (Set.to_list (atoms f)) in
  check "split on: every goal conjunct stands alone in some piece"
    (List.for_all (List.init 5 ~f:Fn.id) ~f:(fun i ->
         List.exists on ~f:(fun p ->
             List.for_all (List.init 5 ~f:Fn.id) ~f:(fun j ->
                 Bool.equal (i = j) (Set.mem (atoms p) (key (g j)))))))

let () =
  printf "seq_prepend_pointwise: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
