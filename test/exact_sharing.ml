(* Do the two exact speedups of the zero-unknown verdict's sequence
 * instantiation change nothing but the work done?
 *   - [instantiate_int_skolem_by_structure]: the integer step keys the fresh
 *     variables of a universal by its structure instead of its printed form;
 *     every piece's deep form (unsimplified, and the integer step alone, on
 *     both rounds) is the same formula with the switch on and off, from the
 *     same fresh-name counter, over pieces of three premise families with
 *     goals at every sequence and at an unnamed one, nested universals and
 *     existentials included.
 *   - [intern_piece_disjuncts]: with [replay_piece_names] and
 *     [group_open_pieces], the questions [PieceGroups.prove] asks (each one
 *     recorded) are the same formulas in the same order with interning on and
 *     off, and it answers the same, on the valid interleaving, on one with an
 *     invalid piece and on 12 random interleavings; and with interning on, a
 *     later member's common disjuncts are physically the first member's (the
 *     mechanism: the comparisons after the first are physical).
 *
 * Build and run with
 *   dune build test/exact_sharing.exe && ./_build/default/test/exact_sharing.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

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

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let fsort = T_array.mk_array_sort si T_bool.SBool
let isort = T_array.mk_array_sort T_int.SInt T_bool.SBool
let read a i = Formula.eq (T_array.mk_select si T_bool.SBool a i) (T_bool.mk_true ())
let iread a i = Formula.eq (T_array.mk_select T_int.SInt T_bool.SBool a i) (T_bool.mk_true ())
let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b
let nth s i = T_seq.mk_nth T_int.SInt s i
let seqs = Array.init 4 ~f:(fun i -> var (sprintf "t%d" i) si)

(* family [k]: a universal law [forall s. F_k s => G_k s], a universal over
   integers that reads the sequences at a position (an integer existential in
   the premise's negation, so the integer step instantiates it), a premise
   existential and the facts [F_k t_i]; a goal [G_k t_i] is valid beside it
   and [G_k w] is not *)
let fam k =
  let f = var (sprintf "F%d" k) fsort and g = var (sprintf "G%d" k) fsort in
  let h = var (sprintf "H%d" k) isort in
  let s = var "s" si and v = var "v" T_int.SInt and j = var "j" T_int.SInt in
  let premise =
    Formula.and_of
      ([
         Formula.mk_forall [ (Ident.Tvar "s", si) ]
           (Formula.mk_imply (read f s) (read g s));
         Formula.mk_forall
           [ (Ident.Tvar "j", T_int.SInt) ]
           (Formula.mk_imply
              (Formula.eq (nth seqs.(1) j) (T_int.mk_int (Z.of_int k)))
              (Formula.mk_forall [ (Ident.Tvar "s", si) ]
                 (Formula.mk_imply (read f (cat s seqs.(2))) (iread h j))));
         Formula.mk_exists [ (Ident.Tvar "v", T_int.SInt) ]
           (read f (cat (unit v) seqs.(0)));
       ]
      @ Array.to_list (Array.map seqs ~f:(read f)))
  in
  let piece goal =
    Evaluator.simplify (Formula.nnf_of (Formula.mk_imply premise goal))
  in
  ( (fun i ->
      piece
        (read g seqs.(i mod Array.length seqs))),
    piece (read g (var "w" si)) )

(* [f ()] with the fresh-name counter set to [c] first *)
let from_counter c f =
  Atomic.set Ident.tvar_count c;
  f ()

(* ---- the read-over-concatenation rewrite keeping unchanged nodes ---- *)

let () =
  let st = Random.State.make [| 5 |] in
  let ivars = Array.init 3 ~f:(fun i -> var (sprintf "k%d" i) T_int.SInt) in
  let rec seq d =
    match Random.State.int st (if d <= 0 then 2 else 5) with
    | 0 -> seqs.(Random.State.int st 4)
    | 1 -> unit (int_ (d - 1))
    | _ -> cat (seq (d - 1)) (seq (d - 1))
  and int_ d =
    match Random.State.int st (if d <= 0 then 2 else 6) with
    | 0 -> ivars.(Random.State.int st 3)
    | 1 -> T_int.mk_int (Z.of_int (Random.State.int st 3))
    | 2 -> nth (seq (d - 1)) (int_ (d - 1))
    | 3 -> T_bool.ifte (form (d - 1)) (int_ (d - 1)) (int_ (d - 1))
    | 4 ->
        let x = Ident.Tvar (sprintf "l%d" (Random.State.int st 100)) in
        Term.mk_let_term x T_int.SInt (int_ (d - 1))
          (T_int.mk_add (Term.mk_var x T_int.SInt) (int_ (d - 1)))
    | _ -> T_int.mk_add (int_ (d - 1)) (int_ (d - 1))
  and form d =
    match Random.State.int st (if d <= 0 then 1 else 6) with
    | 0 -> Formula.leq (int_ (d - 1)) (int_ (d - 1))
    | 1 -> Formula.mk_and (form (d - 1)) (form (d - 1))
    | 2 -> Formula.mk_or (form (d - 1)) (form (d - 1))
    | 3 -> Formula.mk_neg (form (d - 1))
    | 4 ->
        Formula.mk_forall [ (Ident.Tvar "k0", T_int.SInt) ] (form (d - 1))
    | _ -> Formula.eq (seq (d - 1)) (seq (d - 1))
  in
  let differ = ref 0 and changed = ref 0 and kept = ref 0 and fresh = ref 0 in
  for _ = 1 to 3000 do
    let phi = form 5 in
    let a = Evaluator.rewrite_seq_read_over_concat_rebuilt phi
    and b = Evaluator.rewrite_seq_read_over_concat_sharing phi in
    if not (Stdlib.( = ) a b) then incr differ;
    if Stdlib.( = ) a phi then (
      incr kept;
      if not (phys_equal b phi) then incr fresh)
    else incr changed
  done;
  check
    (sprintf "read split: sharing equals rebuilt on 3000 random formulas (%d rewritten)"
       !changed)
    (!differ = 0 && !changed > 100);
  check
    (sprintf "read split: the %d formulas with nothing to rewrite come back physically" !kept)
    (!fresh = 0 && !kept > 100)

(* ---- the integer step's skolem key ---- *)

let () =
  Inst.skolemize_positive_universals_before_instantiation := true;
  let pieces =
    List.concat_map [ 0; 1; 2 ] ~f:(fun k ->
        let valid, invalid = fam k in
        invalid :: List.init 6 ~f:valid)
  in
  let c0 = Atomic.get Ident.tvar_count + 1000 in
  let same = ref 0 and differ = ref 0 and nontrivial = ref 0 in
  List.iter pieces ~f:(fun p ->
      let deep by =
        Inst.instantiate_int_skolem_by_structure := by;
        from_counter c0 (fun () ->
            ( Inst.instantiate_deep_unsimplified p,
              Inst.instantiate_int ~equated:true ~nested:true p,
              Inst.instantiate_int p ))
      in
      let a = deep false and b = deep true in
      Inst.instantiate_int_skolem_by_structure := true;
      let (d, _, _) = a in
      if not (Stdlib.( = ) (Formula.disjuncts_list_of d) [ p ]) then incr nontrivial;
      if Stdlib.( = ) a b then incr same else incr differ);
  check
    (sprintf "skolem key: %d pieces' deep forms and integer steps the same either way"
       (List.length pieces))
    (!differ = 0 && !same = List.length pieces);
  check "skolem key: the deep forms instantiate something" (!nontrivial > 0)

(* ---- interning the pieces' disjuncts ---- *)

let run ~intern ps =
  Inst.replay_piece_names := true;
  Inst.group_open_pieces := true;
  Inst.intern_piece_disjuncts := intern;
  let asked = ref [] in
  let recording phi =
    asked := phi :: !asked;
    ask phi
  in
  let keep = Set.Poly.union_list (List.map ps ~f:Formula.tvs_of) in
  let c0 = 50_000_000 in
  let r =
    from_counter c0 (fun () -> Inst.PieceGroups.prove ~ask:recording ~keep ps)
  in
  Inst.replay_piece_names := false;
  Inst.group_open_pieces := false;
  Inst.intern_piece_disjuncts := true;
  (r, List.rev !asked)

let () =
  Inst.share_piece_simplify := true;
  let valid0, invalid0 = fam 0 and valid1, _ = fam 1 in
  let interleaved = List.concat (List.init 4 ~f:(fun i -> [ valid0 i; valid1 i ])) in
  let compare_runs name ps =
    let r_off, q_off = run ~intern:false ps and r_on, q_on = run ~intern:true ps in
    let _, q_off2 = run ~intern:false ps in
    check (sprintf "intern: %s: two runs with it off ask the same (the control)" name)
      (Stdlib.( = ) q_off q_off2);
    check (sprintf "intern: %s: the same answer" name) (Bool.equal r_off r_on);
    check
      (sprintf "intern: %s: the same %d questions in the same order" name
         (List.length q_off))
      (List.length q_off > 0 && Stdlib.( = ) q_off q_on);
    r_on
  in
  check "intern: the valid interleaving is proved"
    (compare_runs "valid interleaving" interleaved);
  check "intern: not proved with an invalid piece"
    (not
       (compare_runs "with an invalid piece"
          (List.take interleaved 5 @ [ invalid0 ] @ List.drop interleaved 5)));
  Random.init 11;
  let differ = ref 0 in
  for n = 1 to 12 do
    let ps =
      List.init (2 + Random.int 7) ~f:(fun i ->
          match Random.int 5 with
          | 0 -> invalid0
          | 1 | 2 -> valid0 i
          | _ -> valid1 i)
    in
    let r_off, q_off = run ~intern:false ps and r_on, q_on = run ~intern:true ps in
    if not (Bool.equal r_off r_on && Stdlib.( = ) q_off q_on) then (
      incr differ;
      printf "  random interleaving %d differs\n" n)
  done;
  check "intern: 12 random interleavings ask and answer the same" (!differ = 0);
  (* the mechanism: two first forms of one family interned through one table
     share their equal disjuncts physically *)
  let module G = Inst.PieceGroups in
  let interned = Hashtbl.PolyDeep.create () in
  let scope = Ident.fresh_replay_scope () in
  let entries p =
    let u, _ =
      Ident.with_replayed_fresh_names ~scope (fun () -> Inst.piece_forms_with_first p)
    in
    List.map (Formula.disjuncts_list_of (Lazy.force u)) ~f:(fun d ->
        Hashtbl.find_or_add interned d ~default:(fun () -> G.entry d))
  in
  let a = entries (valid0 0) and b = entries (valid0 1) in
  let common = G.inter_entries a b in
  check "intern: the common disjuncts of two members are physically one"
    (List.length common > 1
    && List.for_all common ~f:(fun e -> List.exists b ~f:(fun e' -> phys_equal e e')));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
