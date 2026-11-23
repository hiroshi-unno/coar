(* Does [zero_unknown.candidates.chain_free_only] offer a chained witness
 * built from free terms only, and change nothing when off?  The piece
 *   not q(a, t, b) \/ r != Some x \/ (exists i. r = Some i /\ not q(b, [i], c))
 *     \/ exists w. q(a, w, c)
 * is the step of a loop whose body calls an iterator's [next]: the second
 * disjunct says the call returned [Some x], the third is its ensures
 * [forall i. r = Some i => q(b, [i], c)] as a validity question sees it, and
 * the goal is closed by a transitivity law at [w = t ++ [x]], a term the
 * piece never writes.  Checked below, nothing asked of a solver:
 *   - off: the chain is read under the ensures' binder and the candidate is
 *     [t ++ [i]] with [i] free (the behaviour before the switch);
 *   - on: [i] is rebound by the injectivity of [Some] against [r != Some x],
 *     the candidate is [t ++ [x]], and no candidate mentions [i];
 *   - on, without the disjunct that says what [r] is: no candidate mentions
 *     [i] (the application is dropped, not used with [i] free);
 *   - off: the candidates are exactly those read from [select_chains] of the
 *     whole piece, and every form [prove_valid] asks is the same as with the
 *     list passed in by hand;
 *   - on a piece where no application mentions a bound variable, the forms
 *     are the same on and off.
 *
 * Build and run with
 *   dune build test/seq_chain_free_only.exe && ./_build/default/test/seq_chain_free_only.exe *)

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
let st = T_int.SInt
let svar n = Term.mk_var (Ident.Tvar n) si
let ivar n = Term.mk_var (Ident.Tvar n) st
let cat a b = T_seq.mk_concat se a b
let unit e = T_seq.mk_unit se e

let opt_dt =
  let dt = Datatype.make "Opt" [ Datatype.mk_dt "Opt" [] ] Datatype.FDt in
  let somec =
    Datatype.mk_cons "Some" ~sels:[ Datatype.mk_sel "Some.0" T_int.SInt ]
  in
  let nonec = Datatype.mk_cons "None" ~sels:[] in
  Datatype.add_cons (Datatype.add_cons dt somec) nonec

let opt_sort = T_dt.SDT opt_dt
let some e = T_dt.mk_cons opt_dt "Some" [ e ]

let q =
  Term.mk_var (Ident.Tvar "q")
    (T_array.mk_array_sort st
       (T_array.mk_array_sort si (T_array.mk_array_sort st T_bool.SBool)))

let app a s b = T_array.mk_select_app q [ a; s; b ]
let holds a s b = Formula.eq (app a s b) (T_bool.mk_true ())
let fails a s b = Formula.eq (app a s b) (T_bool.mk_false ())
let a = ivar "a" and b = ivar "b" and c = ivar "c" and x = ivar "x"
let t = svar "t" and t1 = svar "t1"
let r = Term.mk_var (Ident.Tvar "r") opt_sort
let i = Ident.Tvar "i"
let iv = Term.mk_var i st
let w = Ident.Tvar "w"
let goal_body = holds a (Term.mk_var w si) c
let goal = Formula.mk_exists [ (w, si) ] goal_body

let ensures =
  Formula.mk_exists [ (i, st) ]
    (Formula.mk_and (Formula.eq r (some iv)) (fails b (unit iv) c))

let piece = Formula.or_of [ fails a t b; Formula.neq r (some x); ensures; goal ]
let unpinned = Formula.or_of [ fails a t b; ensures; goal ]
let plain = Formula.or_of [ fails a t b; fails b t1 c; goal ]
let mentions_i term = Set.mem (Term.tvs_of term) i
let bound = Set.Poly.singleton w

let cands ~switch whole =
  Inst.chain_candidates_free_only := switch;
  let cs = Inst.chain_concat_candidates_for ~whole ~bound w se goal_body in
  Inst.chain_candidates_free_only := false;
  cs

(* every form [prove_valid] asks of [phi] *)
let forms ~switch phi =
  Inst.chain_concat_candidates := true;
  Inst.chain_candidates_free_only := switch;
  let asked = ref [] in
  let _ =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ phi ]
  in
  Inst.chain_concat_candidates := false;
  Inst.chain_candidates_free_only := false;
  List.rev !asked

let () =
  let off = cands ~switch:false piece in
  check "off: the chain is read under the binder (t ++ [i], i free)"
    (List.mem off (cat t (unit iv)) ~equal:Stdlib.( = ));
  let on = cands ~switch:true piece in
  check "on: t ++ [x] is offered first"
    (match on with c :: _ -> Stdlib.( = ) c (cat t (unit x)) | [] -> false);
  check "on: no candidate mentions the bound i"
    (not (List.exists on ~f:mentions_i));
  let on_unpinned = cands ~switch:true unpinned in
  check "on, nothing says what r is: no candidate mentions i"
    (not (List.exists on_unpinned ~f:mentions_i));
  check "off: the candidates are those read from select_chains of the piece"
    (List.equal Stdlib.( = ) off
       (Inst.chain_concat_candidates_for
          ~whole_chains:(lazy (Inst.select_chains piece))
          ~whole:piece ~bound w se goal_body));
  let f_off = forms ~switch:false piece in
  let f_off2 = forms ~switch:false piece in
  check "off: the forms asked are the same on every call"
    ((not (List.is_empty f_off)) && List.equal Stdlib.( = ) f_off f_off2);
  let f_on = forms ~switch:true piece in
  check "on: some form differs from the forms asked off (the switch is read)"
    (not (List.equal Stdlib.( = ) f_on f_off));
  check "no application under a binder: the forms are the same on and off"
    (List.equal Stdlib.( = ) (forms ~switch:true plain)
       (forms ~switch:false plain));
  printf "seq_chain_free_only: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
