(* The pieces of the Houdini pre-pass that supply a loop's existential
 * history: which questions [houdini.questions.seq_instantiation] routes to witness
 * instantiation, the existential memberships of [houdini.candidates.exists_memberships],
 * the guarded frame equations of [houdini.candidates.guarded_frame_equations], and the
 * quotas of their own both families get.  What is held:
 *
 *   routing:     [binds_sequence_existentially] holds for a positive [exists]
 *                and a negative [forall] over a sequence, in an implication's
 *                conclusion, under a negation, and nested; it fails for a
 *                positive [forall], a negative [exists] (a body atom), a
 *                binder over another sort, and a quantifier-free formula;
 *   exists-mem:  over an unknown P(e, s, n) carrying a relation
 *                r : A -> Seq B -> A -> Bool whose sequence index no term
 *                reaches, the family offers exists t. r(e.0, t, s.0) and
 *                exists t. r(e.0, t, s.0) /\ len t + n = e.1; every atom is an
 *                existential over one sequence variable whose free variables
 *                are parameters; no atom fills two indices from one
 *                parameter; a relation with no unreached index, with two, or
 *                whose unreached index is not a sequence gives nothing; the
 *                limit bounds it and 0 gives none;
 *   array-pairs: with [~array_pairs], a relation whose unreached index is a
 *                single-constructor datatype of an Int-indexed array and an
 *                Int (either order) gets exists a l. r(e.0, c(a, l), s.0) and
 *                its length form l + n = e.1; without it nothing; an array
 *                over another index or a third field gives nothing; a
 *                sequence relation gets what it got without the option;
 *   routing-arrays: with [~arrays], an existential over an Int-indexed
 *                array is routed (a positive exists, a negative forall),
 *                one over another index and a positive forall are not;
 *                without it, not;
 *   guarded:     the family offers e.1 = n => e.0 = s.0; every atom is an
 *                implication whose guard equates integer terms rooted at
 *                different parameters and whose conclusion is one of the
 *                frame equations; no repetition; the limit bounds it and 0
 *                gives none;
 *   quotas:      a family given an empty list or a quota of 0 leaves the
 *                merge exactly as without it; a family with quota q adds at
 *                most q atoms after everything the other families keep, and
 *                never one already kept.
 *
 * No solver is asked.  Build and run from the repository root with
 *   dune build test/houdini_exists.exe && ./_build/default/test/houdini_exists.exe *)

open Core
open Ast
open Ast.LogicOld
module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let sa = T_dt.SUS ("A", [])
let sb = T_dt.SUS ("B", [])
let sc = T_dt.SUS ("C", [])
let sq = T_seq.SSeq sb

(* P = pc(A, Int): the (iterator, counter) pair a Skip keeps *)
let p_dt =
  let dt = Datatype.make "P" [ Datatype.mk_dt "P" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "pc"
       ~sels:[ Datatype.mk_sel "p.0" sa; Datatype.mk_sel "p.1" T_int.SInt ])

let sp = T_dt.SDT p_dt
let arr2 i e = T_array.mk_array_sort i e
let r_sort = arr2 sa (arr2 sq (arr2 sa T_bool.SBool))
let x name sort = (Ident.Tvar name, sort)
let r = x "r" r_sort
let e = x "e" sp
let s = x "s" sp
let n = x "n" T_int.SInt
let params = [ r; e; s; n ]
let var (v, srt) = Term.mk_var v srt
let p0 t = T_dt.mk_sel p_dt "p.0" t
let p1 t = T_dt.mk_sel p_dt "p.1" t
let strs phis = List.map phis ~f:Formula.str_of
let has phis str = List.mem (strs phis) str ~equal:String.equal
let pnames = Set.Poly.of_list (List.map params ~f:fst)

let () =
  (* routing *)
  let t = Ident.Tvar "t" and i = Ident.Tvar "i" in
  let rt = Term.mk_var t sq in
  let mem a b = Formula.eq (T_array.mk_select_app (var r) [ a; rt; b ]) (T_bool.mk_true ()) in
  let atom = mem (p0 (var e)) (p0 (var s)) in
  let ex = Formula.exists [ (t, sq) ] atom in
  let fa = Formula.forall [ (t, sq) ] atom in
  let other = Formula.exists [ (i, T_int.SInt) ] (Formula.eq (Term.mk_var i T_int.SInt) (var n)) in
  let bse = HC.binds_sequence_existentially in
  check "routing: positive exists over a sequence" (bse ex);
  check "routing: exists in an implication's conclusion"
    (bse (Formula.mk_imply (Formula.mk_true ()) ex));
  check "routing: forall under a negation" (bse (Formula.mk_neg fa));
  check "routing: forall in an implication's premise"
    (bse (Formula.mk_imply fa (Formula.mk_false ())));
  check "routing: nested under another binder"
    (bse (Formula.forall [ (i, T_int.SInt) ] (Formula.mk_or atom ex)));
  check "routing: not a positive forall" (not (bse fa));
  check "routing: not an exists in a premise (a body atom)"
    (not (bse (Formula.mk_imply ex (Formula.mk_false ()))));
  check "routing: not a binder over another sort" (not (bse other));
  check "routing: not a quantifier-free formula" (not (bse atom));
  (* exists-memberships *)
  let em = HC.exists_memberships ~limit:200 params in
  check "exists-mem: 0 gives none"
    (List.is_empty (HC.exists_memberships ~limit:0 params));
  let hext = Ident.Tvar "hext" in
  let ht = Term.mk_var hext sq in
  let memh a b = Formula.eq (T_array.mk_select_app (var r) [ a; ht; b ]) (T_bool.mk_true ()) in
  let plain = Formula.exists [ (hext, sq) ] (memh (p0 (var e)) (p0 (var s))) in
  let withlen =
    Formula.exists [ (hext, sq) ]
      (Formula.mk_and
         (memh (p0 (var e)) (p0 (var s)))
         (Formula.eq (T_int.mk_add (T_seq.mk_len sb ht) (var n)) (p1 (var e))))
  in
  check "exists-mem: exists t. r(e.0, t, s.0)" (has em (Formula.str_of plain));
  check "exists-mem: exists t. r(e.0, t, s.0) /\\ len t + n = e.1"
    (has em (Formula.str_of withlen));
  check "exists-mem: every atom an existential over one sequence, over the parameters"
    (List.for_all em ~f:(function
      | Formula.Bind (Formula.Exists, [ (_, T_seq.SSeq _) ], _, _) as phi ->
          Set.is_subset (Formula.tvs_of phi) ~of_:pnames
      | _ -> false));
  check "exists-mem: no atom fills both indices from one parameter"
    (not
       (List.exists em ~f:(fun phi ->
            let str = Formula.str_of phi in
            List.exists [ p0 (var e); p0 (var s) ] ~f:(fun a ->
                String.is_substring str
                  ~substring:(Formula.str_of (memh a a))))));
  check "exists-mem: the limit bounds it"
    (List.length (HC.exists_memberships ~limit:3 params) = 3);
  let no_unreached = x "q2" (arr2 sa (arr2 sa T_bool.SBool)) in
  let two_unreached = x "q3" (arr2 sq (arr2 sq T_bool.SBool)) in
  let not_seq = x "q4" (arr2 sa (arr2 sc T_bool.SBool)) in
  List.iter
    [ ("no unreached index", no_unreached); ("two unreached indices", two_unreached);
      ("unreached index not a sequence", not_seq) ]
    ~f:(fun (name, q) ->
      check ("exists-mem: " ^ name ^ " gives nothing")
        (List.is_empty (HC.exists_memberships ~limit:200 [ q; e; s; n ])));
  (* [~reached_history]: a ghost sequence [g] of the history's sort beside
     the same parameters *)
  let g = x "g" sq in
  let gparams = [ r; e; s; n; g ] in
  check "reached-history: off, a reached history sort gives nothing"
    (List.is_empty (HC.exists_memberships ~limit:200 gparams));
  let emg = HC.exists_memberships ~reached_history:true ~limit:200 gparams in
  check "reached-history: on, exists t. r(e.0, t, s.0) as without the ghost"
    (has emg (Formula.str_of plain));
  check "reached-history: on, every atom an existential over one sequence"
    (List.for_all emg ~f:(function
      | Formula.Bind (Formula.Exists, [ (_, T_seq.SSeq _) ], _, _) as phi ->
          Set.is_subset (Formula.tvs_of phi) ~of_:(Set.add pnames (fst g))
      | _ -> false));
  check "reached-history: on, nothing changes where an index is unreached"
    (List.equal String.equal
       (strs (HC.exists_memberships ~reached_history:true ~limit:200 params))
       (strs em));
  check "reached-history: on, a relation with no history-sorted index gives nothing"
    (List.is_empty
       (HC.exists_memberships ~reached_history:true ~limit:200
          [ no_unreached; e; s; n ]));
  (* exists-memberships over the array-plus-length encoding of a sequence
     ([~array_pairs]) and the routing of an [Int]-indexed array existential
     ([~arrays]) *)
  let mk_pair name fields =
    let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
    Datatype.add_cons dt
      (Datatype.mk_cons (name ^ "c")
         ~sels:(List.mapi fields ~f:(fun k so -> Datatype.mk_sel (sprintf "%s.%d" name k) so)))
  in
  let ia = arr2 T_int.SInt sb in
  let q_dt = mk_pair "Q" [ ia; T_int.SInt ] in
  let qr_dt = mk_pair "QR" [ T_int.SInt; ia ] in
  let qa_dt = mk_pair "QA" [ arr2 sa sb; T_int.SInt ] in
  let q3_dt = mk_pair "Q3" [ ia; T_int.SInt; T_int.SInt ] in
  let rel dt = x "ra" (arr2 sa (arr2 (T_dt.SDT dt) (arr2 sa T_bool.SBool))) in
  let aparams dt = [ rel dt; e; s; n ] in
  let ha = Ident.Tvar "hexa" and hl = Ident.Tvar "hexl" in
  let hav = Term.mk_var ha ia and hlv = Term.mk_var hl T_int.SInt in
  let memq dt args =
    Formula.eq
      (T_array.mk_select_app (var (rel dt))
         [ p0 (var e); T_dt.mk_cons dt (Datatype.name_of dt ^ "c") args; p0 (var s) ])
      (T_bool.mk_true ())
  in
  let pair_atoms dt binders args =
    ( Formula.exists binders (memq dt args),
      Formula.exists binders
        (Formula.mk_and (memq dt args)
           (Formula.eq (T_int.mk_add hlv (var n)) (p1 (var e)))) )
  in
  let emq = HC.exists_memberships ~array_pairs:true ~limit:200 (aparams q_dt) in
  check "array-pairs: off gives nothing for the pair encoding"
    (List.is_empty (HC.exists_memberships ~limit:200 (aparams q_dt)));
  let qp, ql = pair_atoms q_dt [ (ha, ia); (hl, T_int.SInt) ] [ hav; hlv ] in
  check "array-pairs: exists a l. r(e.0, c(a, l), s.0)" (has emq (Formula.str_of qp));
  check "array-pairs: exists a l. r(e.0, c(a, l), s.0) /\\ l + n = e.1"
    (has emq (Formula.str_of ql));
  let emr = HC.exists_memberships ~array_pairs:true ~limit:200 (aparams qr_dt) in
  let rp, rl = pair_atoms qr_dt [ (hl, T_int.SInt); (ha, ia) ] [ hlv; hav ] in
  check "array-pairs: the fields in the other order"
    (has emr (Formula.str_of rp) && has emr (Formula.str_of rl));
  check "array-pairs: every atom an existential over an Int-indexed array and an Int, over the parameters"
    (List.for_all (emq @ emr) ~f:(function
      | Formula.Bind (Formula.Exists, [ (_, s1); (_, s2) ], _, _) as phi ->
          let ok_pair a b =
            (match a with T_array.SArray (i, _) -> Term.is_int_sort i | _ -> false)
            && Term.is_int_sort b
          in
          (ok_pair s1 s2 || ok_pair s2 s1)
          && Set.is_subset (Formula.tvs_of phi)
               ~of_:(Set.Poly.of_list (List.map (aparams q_dt) ~f:fst))
      | _ -> false));
  check "array-pairs: an array not indexed by Int gives nothing"
    (List.is_empty (HC.exists_memberships ~array_pairs:true ~limit:200 (aparams qa_dt)));
  check "array-pairs: three fields give nothing"
    (List.is_empty (HC.exists_memberships ~array_pairs:true ~limit:200 (aparams q3_dt)));
  check "array-pairs: a sequence relation gives what it gave without the option"
    (List.equal String.equal
       (strs (HC.exists_memberships ~array_pairs:true ~limit:200 params))
       (strs em));
  check "array-pairs: the limit bounds it"
    (List.length (HC.exists_memberships ~array_pairs:true ~limit:1 (aparams q_dt)) = 1);
  let abody = Formula.eq (T_array.mk_select T_int.SInt sb hav (var n)) (T_array.mk_select T_int.SInt sb hav (var n)) in
  let aex = Formula.exists [ (ha, ia) ] abody in
  let aex = Formula.mk_and aex (Formula.mk_true ()) in
  let aexo =
    let av = Term.mk_var ha (arr2 sa sb) in
    Formula.exists [ (ha, arr2 sa sb) ]
      (Formula.eq (T_array.mk_select sa sb av (p0 (var e))) (T_array.mk_select sa sb av (p0 (var e))))
  in
  check "routing-arrays: off, an Int-indexed array existential is not routed"
    (not (HC.binds_sequence_existentially aex));
  check "routing-arrays: on, it is"
    (HC.binds_sequence_existentially ~arrays:true aex);
  check "routing-arrays: on, a forall under a negation is"
    (HC.binds_sequence_existentially ~arrays:true
       (Formula.mk_neg (Formula.forall [ (ha, ia) ] abody)));
  check "routing-arrays: on, an array over another index is not"
    (not (HC.binds_sequence_existentially ~arrays:true aexo));
  check "routing-arrays: on, a positive forall is not"
    (not (HC.binds_sequence_existentially ~arrays:true (Formula.forall [ (ha, ia) ] abody)));
  (* guarded frame equations *)
  let gf = HC.guarded_frame_equations ~limit:500 params in
  let frames = HC.frame_equations ~limit:500 params in
  check "guarded: 0 gives none"
    (List.is_empty (HC.guarded_frame_equations ~limit:0 params));
  let target_frames =
    List.filter frames ~f:(fun f ->
        let str = Formula.str_of f in
        String.equal str (Formula.str_of (Formula.eq (p0 (var e)) (p0 (var s))))
        || String.equal str (Formula.str_of (Formula.eq (p0 (var s)) (p0 (var e)))))
  in
  check "guarded: e.1 = n => e.0 = s.0 is offered"
    (List.exists target_frames ~f:(fun f ->
         List.exists [ Formula.eq (p1 (var e)) (var n); Formula.eq (var n) (p1 (var e)) ]
           ~f:(fun g -> has gf (Formula.str_of (Formula.mk_imply g f)))));
  let root t =
    List.find_mapi params ~f:(fun k (v, _) ->
        if Set.mem (Term.tvs_of t) v then Some k else None)
  in
  check "guarded: guard across parameters, conclusion a frame equation"
    (List.for_all gf ~f:(function
      | Formula.BinaryOp (Formula.Imply, g, f, _) -> (
          has frames (Formula.str_of f)
          &&
          match g with
          | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) ->
              Term.is_int_sort (Term.sort_of a)
              && not (Option.equal Int.equal (root a) (root b))
          | _ -> false)
      | _ -> false));
  check "guarded: no repetition"
    (List.length gf = List.length (List.dedup_and_sort (strs gf) ~compare:String.compare));
  check "guarded: the limit bounds it"
    (List.length (HC.guarded_frame_equations ~limit:5 params) = 5);
  (* quotas *)
  let declared = [ Formula.eq (var n) (T_int.zero ()) ] in
  let generated = frames in
  let base =
    HC.merge ~dtenv:Map.Poly.empty ~cap:10 ~params ~declared ~generated ()
  in
  let same l = List.equal String.equal (strs l) (strs base) in
  check "quotas: an empty family leaves the merge as it was"
    (same
       (HC.merge ~own_quotas:[ ([], 7) ] ~dtenv:Map.Poly.empty ~cap:10 ~params
          ~declared ~generated ()));
  check "quotas: a quota of 0 leaves the merge as it was"
    (same
       (HC.merge ~own_quotas:[ (em, 0) ] ~dtenv:Map.Poly.empty ~cap:10 ~params
          ~declared ~generated ()));
  let with3 =
    HC.merge ~own_quotas:[ (em, 3); (gf, 2) ] ~dtenv:Map.Poly.empty ~cap:10
      ~params ~declared ~generated ()
  in
  check "quotas: the others keep exactly what they kept, the families after"
    (List.equal String.equal (strs (List.take with3 (List.length base))) (strs base)
    && List.length with3 = List.length base + 5);
  check "quotas: nothing kept twice"
    (List.length with3
    = List.length (List.dedup_and_sort (strs with3) ~compare:String.compare));
  printf "houdini_exists: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
