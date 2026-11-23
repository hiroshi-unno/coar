(* The empty-guarded frame equations of the Houdini pre-pass
 * ([houdini.candidates.empty_guarded_frames], [HoudiniCandidates.empty_guarded_frames]):
 * [len s = 0 => u = v] for a reached sequence [s] and a frame equation
 * [u = v], the fact "while the history is empty the inner iterator has not
 * moved" a Skip adapter's loop keeps.  What is held, over an unknown
 * P(e, s, n, h) with e, s : P = pc(A, Int), n : Int and h : Seq B:
 *
 *   offered:   len h = 0 => e.0 = s.0 is among the atoms;
 *   shape:     every atom is an implication whose guard is [len t = 0] for a
 *              reached sequence term [t] and whose conclusion is one of
 *              [frame_equations] at the same limit; its free variables are
 *              parameters;
 *   order:     the sequence is the outer loop: with one sequence, the atoms
 *              are the frame equations in their order, each under the guard;
 *   bounds:    no repetition; the limit bounds it; 0 gives none; an unknown
 *              with no sequence parameter, or with no frame equation, gives
 *              none;
 *   quota:     given as a family of its own to [merge], it adds at most its
 *              quota after everything the other classes keep, which stay
 *              exactly as without it.
 *
 * No solver is asked.  Build and run from the repository root with
 *   dune build test/houdini_empty_guard.exe && ./_build/default/test/houdini_empty_guard.exe *)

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
let sq = T_seq.SSeq sb

(* P = pc(A, Int): the (iterator, counter) pair a Skip keeps *)
let p_dt =
  let dt = Datatype.make "P" [ Datatype.mk_dt "P" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "pc"
       ~sels:[ Datatype.mk_sel "p.0" sa; Datatype.mk_sel "p.1" T_int.SInt ])

let sp = T_dt.SDT p_dt
let x name sort = (Ident.Tvar name, sort)
let e = x "e" sp
let s = x "s" sp
let n = x "n" T_int.SInt
let h = x "h" sq
let params = [ e; s; n; h ]
let var (v, srt) = Term.mk_var v srt
let p0 t = T_dt.mk_sel p_dt "p.0" t
let strs phis = List.map phis ~f:Formula.str_of
let has phis str = List.mem (strs phis) str ~equal:String.equal
let pnames = Set.Poly.of_list (List.map params ~f:fst)

let () =
  let eg = HC.empty_guarded_frames ~limit:500 params in
  let frames = HC.frame_equations ~limit:500 params in
  let guard = Formula.eq (T_seq.mk_len sb (var h)) (T_int.zero ()) in
  printf "%d atoms, %d frame equations\n" (List.length eg) (List.length frames);
  check "offered: len h = 0 => e.0 = s.0"
    (List.exists
       [ Formula.eq (p0 (var e)) (p0 (var s)); Formula.eq (p0 (var s)) (p0 (var e)) ]
       ~f:(fun f ->
         has frames (Formula.str_of f)
         && has eg (Formula.str_of (Formula.mk_imply guard f))));
  check "shape: a length-zero guard over a sequence, a frame conclusion"
    (List.for_all eg ~f:(function
      | Formula.BinaryOp (Formula.Imply, g, f, _) -> (
          has frames (Formula.str_of f)
          &&
          match g with
          | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; z ], _), _)
            -> (
              Term.is_int_sort (Term.sort_of z)
              && String.equal (Term.str_of z) (Term.str_of (T_int.zero ()))
              &&
              match a with
              | Term.FunApp (T_seq.SqLen _, [ t ], _) -> (
                  match Term.sort_of t with T_seq.SSeq _ -> true | _ -> false)
              | _ -> false)
          | _ -> false)
      | _ -> false));
  check "shape: free variables are parameters"
    (List.for_all eg ~f:(fun phi -> Set.is_subset (Formula.tvs_of phi) ~of_:pnames));
  check "order: the frame equations in order under the one guard"
    (List.equal String.equal (strs eg)
       (strs (List.map frames ~f:(fun f -> Formula.mk_imply guard f))));
  check "bounds: no repetition"
    (List.length eg
    = List.length (List.dedup_and_sort (strs eg) ~compare:String.compare));
  check "bounds: the limit bounds it"
    (List.length (HC.empty_guarded_frames ~limit:3 params) = 3);
  check "bounds: 0 gives none"
    (List.is_empty (HC.empty_guarded_frames ~limit:0 params));
  check "bounds: no sequence gives none"
    (List.is_empty (HC.empty_guarded_frames ~limit:500 [ e; s; n ]));
  check "bounds: no frame equation gives none"
    (List.is_empty (HC.empty_guarded_frames ~limit:500 [ n; h ]));
  (* the quota of its own *)
  let declared = [ Formula.eq (var n) (T_int.zero ()) ] in
  let base =
    HC.merge ~dtenv:Map.Poly.empty ~cap:6 ~params ~declared ~generated:frames ()
  in
  let with_eg =
    HC.merge ~own_quotas:[ (eg, 4) ] ~dtenv:Map.Poly.empty ~cap:6 ~params
      ~declared ~generated:frames ()
  in
  check "quota: the others keep exactly what they kept"
    (List.equal String.equal
       (strs (List.take with_eg (List.length base)))
       (strs base));
  check "quota: at most the quota added after them"
    (List.length with_eg <= List.length base + 4
    && List.length with_eg > List.length base);
  check "quota: 0 leaves the merge as it was"
    (List.equal String.equal (strs base)
       (strs
          (HC.merge ~own_quotas:[ (eg, 0) ] ~dtenv:Map.Poly.empty ~cap:6
             ~params ~declared ~generated:frames ())));
  printf "houdini_empty_guard: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
