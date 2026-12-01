(* Does [seq_length_sum_quals] of the array template add exactly the
   qualifiers [len s + x = t] it promises, and nothing else?

   With the field set to a cap [c > 0], the hypothesis space of a predicate
   gains, for each sequence-sorted parameter [s], each [x] among its integer
   parameters and zero, and each [t] among its integer parameters other than
   [x] and the integer terms its parameters reach through single-constructor
   selectors, the equation [len s + x = t] ([len s = t] for [x] zero), at most
   [c] of them in that order.  Held here:
     (a) the pure family, over a sequence, two integers and a tuple whose
         second field is an integer, is exactly the seven equations in the
         stated order, and a cap of three keeps the first three;
     (b) through [update_hspace], the qualifiers with the field on are the
         qualifiers with it off together with the family, normalised as the
         hypothesis space normalises its qualifiers: every equation of the
         family is present, nothing else is new, and no more than the cap is
         new;
     (c) with the cap below the family's size exactly the cap is new;
     (d) a predicate with no sequence parameter gets the same qualifiers with
         the field on and off;
     (e) a term reached through two selectors (a reference's current and
         final value, each a tuple) is a target, in the order the guard
         bounds take them, which is the shape of a Rust loop over a mutable
         reference to a tuple.
   No solver is run.
     dune build test/seq_length_sum.exe && ./_build/default/test/seq_length_sum.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let config cap =
  match
    Template.PredicateArrays.Config.of_yojson
    @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 1,
             "replace_array_terms": false, "boundary_quals": true,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false }, "extra_quals": { "seq_length_sums": %d } }|}
         cap
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let quals_of cap params =
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config = config cap
      end)
      (struct
        let name = Ident.Tvar "P"
        let sorts = List.map ~f:snd params
        let fenv = FunEnv.mk_empty ()
        let sol_space = Map.Poly.empty
        let id = None
        let problem_int_consts = lazy []
        let problem_formulas = lazy []
        let declared_atoms = lazy []
        let problem_clauses = lazy []
        let problem_has_wf = lazy false
        let sequence_cells = true
        let sequence_sentinel_cell = true
        let hidden_positions () = []
      end)
  in
  let hspace : HypSpace.hspace =
    {
      depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.empty;
      qdeps = Map.Poly.empty;
    }
  in
  (FT.update_hspace hspace).quals

let datatype name fields =
  let dt = Datatype.mk_dt name [] in
  Datatype.update_conses
    (Datatype.make name [ dt ] Datatype.FDt)
    [
      Datatype.mk_cons
        ~sels:(List.map fields ~f:(fun (f, s) -> Datatype.mk_sel f s))
        ("mk_" ^ name);
    ]

let int = T_int.SInt
let seq = T_seq.SSeq int
let normalise phi =
  Evaluator.simplify (Normalizer.normalize (Evaluator.simplify phi))
let strs l = List.map l ~f:Formula.str_of
let s = Ident.Tvar "s"
let n = Ident.Tvar "n"
let m = Ident.Tvar "m"
let t = Ident.Tvar "t"
let vs = Term.mk_var s seq
let vn = Term.mk_var n int
let vm = Term.mk_var m int
let len = T_seq.mk_len int vs
let tup = datatype "Tup" [ ("flag", T_bool.SBool); ("cnt", int) ]
let vt = Term.mk_var t (T_dt.SDT tup)
let cnt = T_dt.mk_sel tup "cnt" vt
let params = [ (s, seq); (n, int); (m, int); (t, T_dt.SDT tup) ]

let expected =
  [
    Formula.eq (T_int.mk_add len vn) vm;
    Formula.eq (T_int.mk_add len vn) cnt;
    Formula.eq (T_int.mk_add len vm) vn;
    Formula.eq (T_int.mk_add len vm) cnt;
    Formula.eq len vn;
    Formula.eq len vm;
    Formula.eq len cnt;
  ]

(* (a) *)
let () =
  let fam = Template.PredicateArrays.seq_length_sum_quals ~limit:100 params in
  check "(a) the family is the seven equations in order"
    (List.equal String.equal (strs fam) (strs expected));
  let capped = Template.PredicateArrays.seq_length_sum_quals ~limit:3 params in
  check "(a) a cap of three keeps the first three"
    (List.equal String.equal (strs capped) (strs (List.take expected 3)));
  check "(a) a cap of zero gives none"
    (List.is_empty
       (Template.PredicateArrays.seq_length_sum_quals ~limit:0 params))

let new_quals ~cap params =
  let off = quals_of 0 params and on = quals_of cap params in
  (off, on, Set.diff on off)

(* (b) *)
let () =
  let off, on, added = new_quals ~cap:100 params in
  let want = Set.Poly.of_list (List.map expected ~f:normalise) in
  check "(b) every equation of the family is present"
    (Set.is_subset want ~of_:on);
  check "(b) nothing but the family is new" (Set.is_subset added ~of_:want);
  check "(b) the qualifiers with it off are kept" (Set.is_subset off ~of_:on);
  check "(b) no more than the cap is new" (Set.length added <= 100)

(* (c) *)
let () =
  let _, _, added = new_quals ~cap:3 params in
  let want = Set.Poly.of_list (List.map (List.take expected 3) ~f:normalise) in
  check "(c) a cap of three adds the first three"
    (Set.equal added want && Set.length added = 3)

(* (d) *)
let () =
  let no_seq = [ (n, int); (m, int); (t, T_dt.SDT tup) ] in
  check "(d) no sequence parameter: the same qualifiers"
    (Set.equal (quals_of 0 no_seq) (quals_of 100 no_seq))

(* (e) *)
let () =
  let mut = datatype "MutT" [ ("cur", T_dt.SDT tup); ("fin", T_dt.SDT tup) ] in
  let r = Ident.Tvar "r" in
  let vr = Term.mk_var r (T_dt.SDT mut) in
  let field f = T_dt.mk_sel tup "cnt" (T_dt.mk_sel mut f vr) in
  let ps = [ (r, T_dt.SDT mut); (n, int); (s, seq) ] in
  let want =
    [
      Formula.eq (T_int.mk_add len vn) (field "cur");
      Formula.eq (T_int.mk_add len vn) (field "fin");
      Formula.eq len vn;
      Formula.eq len (field "cur");
      Formula.eq len (field "fin");
    ]
  in
  check "(e) two selectors deep: the reached fields are targets"
    (List.equal String.equal
       (strs (Template.PredicateArrays.seq_length_sum_quals ~limit:100 ps))
       (strs want));
  let _, _, added = new_quals ~cap:100 ps in
  check "(e) through update_hspace: exactly the five are new"
    (Set.equal added (Set.Poly.of_list (List.map want ~f:normalise)))

let () =
  printf "seq_length_sum: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
