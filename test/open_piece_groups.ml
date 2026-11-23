(* Do the two grouping switches of the zero-unknown verdict keep their
 * contracts?
 *   - [Ident.with_replayed_fresh_names]: the unprefixed names drawn inside
 *     one call are pairwise distinct and not spelled like the process's own
 *     generated names; two calls with one scope draw the same names in the
 *     same order; the process-global counter does not move inside a call;
 *     a prefixed draw inside a call is the ordinary one; an inner call
 *     replaces the outer replay and the outer one resumes after it; outside
 *     every call the ordinary names come back.
 *   - [PieceGroups.inter_minus_entries xs ys] is
 *     [(inter_entries xs ys, minus_entries ys (inter_entries xs ys))] on
 *     random lists of formulas with repetitions.
 *   - [replay_piece_names] ([zero_unknown.pieces.grouping.replay_names]): the
 *     first forms of two pieces that share a premise whose preparation draws
 *     fresh names differ without it and share that premise's disjuncts
 *     literally with it.
 *   - [group_open_pieces] ([zero_unknown.pieces.grouping.mode (Open)]): on pieces
 *     of two premise families interleaved, the consecutive grouping asks no
 *     grouped question and the open one asks one per family, each proved;
 *     every combination of the two switches answers [`Valid] on the valid
 *     list and is never [`Valid] on a list with an invalid piece (asked of
 *     Z3); and on random interleavings of valid and invalid pieces, no
 *     combination answers [`Valid] unless every piece is valid, and each
 *     answers as the switches-off grouping does.
 *
 * Build and run with
 *   dune build test/open_piece_groups.exe && ./_build/default/test/open_piece_groups.exe *)

open Core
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

(* ---- the replayed fresh names ---- *)

let () =
  (* drawn in order: [List.init] does not promise the order of its calls *)
  let draw n =
    let acc = ref [] in
    for _ = 1 to n do
      acc := Ident.mk_fresh_tvar () :: !acc
    done;
    List.rev !acc
  in
  let before = Atomic.get Ident.tvar_count in
  let scope = Ident.fresh_replay_scope () in
  let after_scope = Atomic.get Ident.tvar_count in
  let a = Ident.with_replayed_fresh_names ~scope (fun () -> draw 100) in
  let b = Ident.with_replayed_fresh_names ~scope (fun () -> draw 100) in
  check "replay: the names of one call are pairwise distinct"
    (not (List.contains_dup a ~compare:Ident.tvar_compare));
  check "replay: two calls with one scope draw the same names"
    (List.equal Ident.tvar_equal a b);
  check "replay: the global counter does not move inside a call"
    (Atomic.get Ident.tvar_count = after_scope && after_scope = before + 1);
  check "replay: no replayed name is spelled as a generated one"
    (List.for_all a ~f:(fun x -> not (Ident.is_generated_tvar x)));
  let prefixed =
    Ident.with_replayed_fresh_names ~scope (fun () ->
        Ident.mk_fresh_tvar ~prefix:(Some "#p") ())
  in
  check "replay: a prefixed draw is the ordinary one"
    (String.is_prefix (Ident.name_of_tvar prefixed) ~prefix:"#p"
    && Atomic.get Ident.tvar_count = after_scope + 1);
  let scope2 = Ident.fresh_replay_scope () in
  let outer1, inner, outer2 =
    Ident.with_replayed_fresh_names ~scope (fun () ->
        let o1 = draw 2 in
        let i = Ident.with_replayed_fresh_names ~scope:scope2 (fun () -> draw 2) in
        let o2 = draw 2 in
        (o1, i, o2))
  in
  check "replay: an inner call draws from its own scope"
    (List.for_all inner ~f:(fun x ->
         String.is_prefix (Ident.name_of_tvar x) ~prefix:scope2));
  check "replay: the outer call resumes after the inner one"
    (List.equal Ident.tvar_equal (outer1 @ outer2) (List.take a 4));
  let plain = Ident.mk_fresh_tvar () in
  check "replay: outside every call the ordinary names come back"
    (Ident.is_generated_tvar plain);
  check "replay: the scopes are distinct and not generated names"
    ((not (String.equal scope scope2))
    && not (Ident.is_generated_tvar (Ident.Tvar scope)))

(* ---- the one-pass intersection and residue ---- *)

let () =
  let atoms =
    Array.init 6 ~f:(fun i ->
        Formula.mk_atom
          (T_int.mk_geq
             (Term.mk_var (Ident.Tvar (sprintf "x%d" (i mod 3))) T_int.SInt)
             (T_int.mk_int (Z.of_int i))))
  in
  let random_list () =
    List.init (Random.int 9) ~f:(fun _ -> atoms.(Random.int (Array.length atoms)))
  in
  let module G = Inst.PieceGroups in
  let disagreements = ref 0 in
  Random.init 7;
  for _ = 1 to 3000 do
    (* fresh entries for each list, as the grouping builds them *)
    let xs = G.entries_of (random_list ()) and ys = G.entries_of (random_list ()) in
    let inter, rest = G.inter_minus_entries xs ys in
    let inter' = G.inter_entries xs ys in
    let rest' = G.minus_entries ys inter' in
    if
      not
        (Stdlib.( = ) (G.formulas_of inter) (G.formulas_of inter')
        && Stdlib.( = ) (G.formulas_of rest) (G.formulas_of rest')
        && List.for_all inter ~f:(fun e -> List.exists xs ~f:(fun x -> phys_equal x e)))
    then incr disagreements
  done;
  check "inter_minus_entries = (inter_entries, minus_entries) on 3000 random lists"
    (!disagreements = 0)

(* ---- the grouping over two interleaved premise families ---- *)

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let fsort = T_array.mk_array_sort si T_bool.SBool
let read a i = Formula.eq (T_array.mk_select si T_bool.SBool a i) (T_bool.mk_true ())
let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b
let seqs = Array.init 4 ~f:(fun i -> var (sprintf "t%d" i) si)

(* family [k]: [forall s. F_k s => G_k s], [exists v. F_k (unit v ++ t0)] (a
   premise existential, a positive universal in negation normal form, which
   the preparation skolemizes afresh in every piece) and [F_k t_i] for every
   [i]; a goal [G_k t_i] is valid beside it and [G_k w] is not *)
let fam k =
  let f = var (sprintf "F%d" k) fsort and g = var (sprintf "G%d" k) fsort in
  let s = var "s" si and v = var "v" T_int.SInt in
  let premise =
    Formula.and_of
      ([
         Formula.mk_forall [ (Ident.Tvar "s", si) ]
           (Formula.mk_imply (read f s) (read g s));
         Formula.mk_exists [ (Ident.Tvar "v", T_int.SInt) ]
           (read f (cat (unit v) seqs.(0)));
       ]
      @ Array.to_list (Array.map seqs ~f:(read f)))
  in
  let piece goal =
    Evaluator.simplify (Formula.nnf_of (Formula.mk_imply premise goal))
  in
  ( (fun i -> piece (read g seqs.(i mod Array.length seqs))),
    piece (read g (var "w" si)) )

let run ~replay ~open_ ps =
  Inst.replay_piece_names := replay;
  Inst.group_open_pieces := open_;
  let keep =
    Set.Poly.union_list (List.map ps ~f:Formula.tvs_of)
  in
  let asked0 = !Inst.group_questions_asked
  and proved0 = !Inst.group_questions_proved in
  let r = Inst.PieceGroups.prove ~ask ~keep ps in
  let r' = r in
  Inst.replay_piece_names := false;
  Inst.group_open_pieces := false;
  (r', !Inst.group_questions_asked - asked0, !Inst.group_questions_proved - proved0)

let () =
  Inst.skolemize_positive_universals_before_instantiation := true;
  Inst.share_piece_simplify := true;
  let valid0, invalid0 = fam 0 and valid1, _ = fam 1 in
  (* the first forms of two pieces of family 0, without and with replay *)
  let first_forms replay =
    let scope = Ident.fresh_replay_scope () in
    List.map [ valid0 0; valid0 1 ] ~f:(fun p ->
        let build () =
          let u, _ = Inst.piece_forms_with_first p in
          Lazy.force u
        in
        if replay then Ident.with_replayed_fresh_names ~scope build else build ())
  in
  let shared fs =
    match List.map fs ~f:Formula.disjuncts_list_of with
    | [ a; b ] -> List.length (Inst.PieceGroups.inter a b)
    | _ -> 0
  in
  let off = first_forms false and on = first_forms true in
  check "replay off: the premise's skolem names differ between pieces"
    (shared off < shared on);
  check "replay on: the two first forms share all but their goal disjuncts"
    (let a = Formula.disjuncts_list_of (List.hd_exn on) in
     shared on >= List.length a - 4);
  (* interleaved families, every piece valid *)
  let interleaved = List.concat (List.init 4 ~f:(fun i -> [ valid0 i; valid1 i ])) in
  (* the pieces are quantified over sequences, which the solver is not asked
     about directly; [valid0 i] and [valid1 i] are valid by construction
     ([G_k t_i] follows from [F_k t_i] and the universal) and [invalid0] is
     not ([G_k w] at a [w] none of the facts names) *)
  let settings =
    [ (false, false); (true, false); (false, true); (true, true) ]
  in
  List.iter settings ~f:(fun (replay, open_) ->
      let name what = sprintf "replay=%b open=%b: %s" replay open_ what in
      let r, asked, proved = run ~replay ~open_ interleaved in
      check (name "the valid interleaving is proved") r;
      if open_ then
        check (name "one grouped question per family, each proved")
          (asked = 2 && proved = 2)
      else check (name "no grouped question over interleaved families") (asked = 0));
  (* an invalid piece among them *)
  let with_invalid = List.take interleaved 5 @ [ invalid0 ] @ List.drop interleaved 5 in
  List.iter settings ~f:(fun (replay, open_) ->
      let r, _, _ = run ~replay ~open_ with_invalid in
      check (sprintf "replay=%b open=%b: not proved with an invalid piece" replay open_)
        (not r));
  (* random interleavings *)
  Random.init 11;
  let unsound = ref 0 and differ = ref 0 in
  for _ = 1 to 12 do
    let ps =
      List.init (2 + Random.int 7) ~f:(fun i ->
          match Random.int 5 with
          | 0 -> (false, invalid0)
          | 1 | 2 -> (true, valid0 i)
          | _ -> (true, valid1 i))
    in
    let all_valid = List.for_all ps ~f:fst in
    let ps = List.map ps ~f:snd in
    let base, _, _ = run ~replay:false ~open_:false ps in
    List.iter settings ~f:(fun (replay, open_) ->
        let r, _, _ = run ~replay ~open_ ps in
        if r && not all_valid then incr unsound;
        if Bool.( <> ) r base then incr differ)
  done;
  check "random interleavings: never proved unless every piece is valid" (!unsound = 0);
  check "random interleavings: every setting answers as the consecutive grouping" (!differ = 0);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
