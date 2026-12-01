(* Does [defined_body_quals] of the array template add the atoms of the
   input's definitions instantiated at the predicate's own argument terms, and
   nothing else?

   With the field set to a cap [c > 0], every non-recursive Bool-valued
   definition is instantiated at the terms of the right sort the predicate's
   parameters reach (through at most two single-constructor selectors), and
   the quantifier-free atoms of each instantiated body over the parameters
   become qualifiers, at most [c] of them.  Held here, on the shape of an
   iterator contract ([produces] of a range: a start state, a produced
   sequence, an end state, each state a pair (start, end)) over a predicate
   whose parameters are two mutable references to states and a sequence:
     (a) the family holds the two atoms the loop invariant needs and the
         arithmetic enumeration does not produce, [len v = e.0 - s.0] and
         [e.0 <= e.1] at [s = cur x], [e = cur y];
     (b) every qualifier of the family mentions only parameters (an atom under
         the body's binder, over the bound index, is dropped) and none is a
         literal [true] or [false];
     (c) a cap keeps exactly that many, and a cap of zero, or no definition,
         gives none;
     (d) a recursive definition, a definition of another sort than Bool, and
         a definition with a formal no reached term fills contribute nothing;
     (d') an equality with a constructor application of a single-constructor
         datatype (a matcher definition) contributes nothing;
     (e) a definition over structured values comes before one over scalars:
         with a scalar definition present and a small cap, the cap is spent
         on the structured one;
     (f) through [update_hspace] with the definitions registered as the
         reader registers them, the qualifiers with the field on are those
         with it off together with members of the family, normalised as the
         hypothesis space normalises, and with the field off nothing changes.
   No solver is run.
     dune build test/defined_body_quals.exe && ./_build/default/test/defined_body_quals.exe *)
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
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 1,
             "replace_array_terms": false, "boundary_quals": true,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false }, "extra_quals": { "defined_body": %d } }|}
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
let pair = datatype "Pair" [ ("fst", int); ("snd", int) ]
let spair = T_dt.SDT pair
let mut = datatype "MutP" [ ("cur", spair); ("fin", spair) ]
let smut = T_dt.SDT mut
let fld f t = T_dt.mk_sel pair f t
let cur t = T_dt.mk_sel mut "cur" t
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let v = Ident.Tvar "v"
let vx = Term.mk_var x smut
let vy = Term.mk_var y smut
let vv = Term.mk_var v seq
let params = [ (x, smut); (y, smut); (v, seq) ]

(* Range's [produces a s b]: b.snd = a.snd, a.fst <= b.fst,
   (len s > 0 => b.fst <= b.snd), len s = b.fst - a.fst, and
   forall i. 0 <= i < len s => s[i] = a.fst + i *)
let produces_body =
  let a = Ident.Tvar "a" and s = Ident.Tvar "s" and b = Ident.Tvar "b" in
  let va = Term.mk_var a spair
  and vs = Term.mk_var s seq
  and vb = Term.mk_var b spair in
  let i = Ident.Tvar "i" in
  let vi = Term.mk_var i int in
  let len = T_seq.mk_len int vs in
  let body =
    Formula.and_of
      [
        Formula.eq (fld "snd" va) (fld "snd" vb);
        Formula.leq (fld "fst" va) (fld "fst" vb);
        Formula.or_of
          [
            Formula.mk_neg (Formula.gt len (T_int.zero ()));
            Formula.leq (fld "fst" vb) (fld "snd" vb);
          ];
        Formula.eq len (T_int.mk_sub (fld "fst" vb) (fld "fst" va));
        Formula.forall
          [ (i, int) ]
          (Formula.or_of
             [
               Formula.mk_neg
                 (Formula.and_of
                    [ Formula.leq (T_int.zero ()) vi; Formula.lt vi len ]);
               Formula.eq (T_seq.mk_nth int vs vi)
                 (T_int.mk_add (fld "fst" va) vi);
             ]);
      ]
  in
  ( [ (a, spair); (s, seq); (b, spair) ],
    T_bool.SBool,
    T_bool.of_formula body,
    false,
    Formula.mk_true () )

let defs = Map.Poly.singleton (Ident.Tvar "produces") produces_body

let fam ?(defs = defs) limit =
  Template.PredicateArrays.defined_body_quals ~limit ~defs params

let len_eq =
  normalise
    (Formula.eq (T_seq.mk_len int vv)
       (T_int.mk_sub (fld "fst" (cur vy)) (fld "fst" (cur vx))))

let ord = normalise (Formula.leq (fld "fst" (cur vy)) (fld "snd" (cur vy)))
let mem q l = List.mem (strs l) (Formula.str_of q) ~equal:String.equal

(* (a) *)
let () =
  let f = fam 1000 in
  check "(a) len v = (cur y).fst - (cur x).fst is in the family" (mem len_eq f);
  check "(a) (cur y).fst <= (cur y).snd is in the family" (mem ord f)

(* (b) *)
let () =
  let f = fam 1000 in
  let pset = Set.Poly.of_list [ x; y; v ] in
  check "(b) every qualifier is over the parameters"
    (List.for_all f ~f:(fun q -> Set.is_subset (Formula.tvs_of q) ~of_:pset));
  check "(b) no qualifier is literal true or false"
    (List.for_all f ~f:(fun q -> not (Formula.is_true q || Formula.is_false q)));
  check "(b) no qualifier is quantified"
    (List.for_all f ~f:(fun q -> not (Formula.is_bind q)));
  check "(b) no duplicates"
    (List.length f
    = List.length (List.dedup_and_sort ~compare:String.compare (strs f)))

(* (c) *)
let () =
  let f = fam 1000 in
  check "(c) the family is non-empty and larger than three" (List.length f > 3);
  check "(c) a cap of three keeps the first three"
    (List.equal String.equal (strs (fam 3)) (strs (List.take f 3)));
  check "(c) a cap of zero gives none" (List.is_empty (fam 0));
  check "(c) no definition gives none"
    (List.is_empty (fam ~defs:Map.Poly.empty 1000))

(* (d) *)
let () =
  let fargs, s, b, _, c = produces_body in
  let recd = Map.Poly.singleton (Ident.Tvar "r") (fargs, s, b, true, c) in
  check "(d) a recursive definition contributes nothing"
    (List.is_empty (fam ~defs:recd 1000));
  let intd =
    Map.Poly.singleton (Ident.Tvar "f")
      ( [ (Ident.Tvar "z", int) ],
        int,
        Term.mk_var (Ident.Tvar "z") int,
        false,
        Formula.mk_true () )
  in
  check "(d) a definition of sort Int contributes nothing"
    (List.is_empty (fam ~defs:intd 1000));
  let str = Ident.Tvar "w" in
  let strd =
    Map.Poly.singleton (Ident.Tvar "g")
      ( [ (str, T_string.SString) ],
        T_bool.SBool,
        T_bool.of_formula
          (Formula.eq (Term.mk_var str T_string.SString) (T_string.make "a")),
        false,
        Formula.mk_true () )
  in
  check "(d) a formal no reached term fills: nothing"
    (List.is_empty (fam ~defs:strd 1000))

(* (d') a matcher over a single-constructor sort: [m a b r := r = mk_MutP a b] *)
let () =
  let a = Ident.Tvar "a" and b = Ident.Tvar "b" and r = Ident.Tvar "r" in
  let matcher =
    ( [ (a, spair); (b, spair); (r, smut) ],
      T_bool.SBool,
      T_bool.of_formula
        (Formula.eq (Term.mk_var r smut)
           (T_dt.mk_cons mut "mk_MutP"
              [ Term.mk_var a spair; Term.mk_var b spair ])),
      false,
      Formula.mk_true () )
  in
  check "(d') a single-constructor matcher contributes nothing"
    (List.is_empty
       (fam ~defs:(Map.Poly.singleton (Ident.Tvar "m") matcher) 1000))

(* (e) *)
let () =
  let z1 = Ident.Tvar "z1" and z2 = Ident.Tvar "z2" in
  let scal =
    ( [ (z1, int); (z2, int) ],
      T_bool.SBool,
      T_bool.of_formula (Formula.lt (Term.mk_var z1 int) (Term.mk_var z2 int)),
      false,
      Formula.mk_true () )
  in
  (* named so that it would come first by name *)
  let both = Map.Poly.add_exn defs ~key:(Ident.Tvar "a_scalar") ~data:scal in
  let only = fam 5 in
  check "(e) a scalar definition does not take the cap from a structured one"
    (List.equal String.equal (strs (fam ~defs:both 5)) (strs only))

(* (f) *)
let () =
  LogicOld.set_inlined_defs defs;
  let off = quals_of 0 params and on = quals_of 1000 params in
  let added = Set.diff on off in
  let want = Set.Poly.of_list (fam 1000) in
  check "(f) the qualifiers with it off are kept" (Set.is_subset off ~of_:on);
  check "(f) nothing but the family is new" (Set.is_subset added ~of_:want);
  check "(f) the two needed atoms are in the space"
    (Set.mem on len_eq && Set.mem on ord);
  LogicOld.set_inlined_defs Map.Poly.empty;
  check "(f) no definition registered: the same qualifiers"
    (Set.equal (quals_of 0 params) (quals_of 1000 params))

let () =
  printf "defined_body_quals: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
