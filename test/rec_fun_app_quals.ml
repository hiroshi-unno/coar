(* Does [rec_fun_app_quals] of the array template (and the Houdini family
   [houdini.candidates.rec_fun_apps], which calls it) add the applications of the input's
   recursive definitions at the predicate's own argument terms, and nothing
   else?

   With the field set to a cap [c > 0], every recursive definition of sort
   Int, Real or Bool is applied at the terms of the right sort the predicate's
   parameters reach; an integer-valued one gives [x = f(t1, ..., tn)] for each
   parameter [x] of its result sort occurring in no [ti], a Bool-valued one
   the application itself, at most [c] of them.  Held here on the shape of a
   loop counting the non-zero entries of a sequence ([cnt s k], the count among
   the first [k] entries) over a predicate [P(s, i, c)]:
     (a) the family holds the accumulator equation [c = cnt s i] the loop
         invariant needs, and not [i = cnt s i], whose left side occurs in the
         application;
     (b) every qualifier mentions only parameters, none is literal [true] or
         [false], none is quantified, and there are no duplicates;
     (c) a cap keeps exactly the first that many, and a cap of zero, or no
         definition, gives none;
     (d) a non-recursive definition, a recursive definition of a sort other
         than Int, Real or Bool, and one with a formal no reached term fills
         contribute nothing; a Bool-valued recursive definition contributes
         its application;
     (e) through [update_hspace] with the definition registered in the
         function environment as the reader registers it, the qualifiers with
         the field on are those with it off together with members of the
         family, the needed equation among them, and with the field off, or
         nothing registered, nothing changes.
   No solver is run.
     dune build test/rec_fun_app_quals.exe && ./_build/default/test/rec_fun_app_quals.exe *)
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
             "cross_array_quals": false }, "extra_quals": { "rec_fun_apps": %d } }|}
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

let int = T_int.SInt
let seq = T_seq.SSeq int
let strs l = List.map l ~f:Formula.str_of
let s = Ident.Tvar "s"
let i = Ident.Tvar "i"
let c = Ident.Tvar "c"
let vs = Term.mk_var s seq
let vi = Term.mk_var i int
let vc = Term.mk_var c int
let params = [ (s, seq); (i, int); (c, int) ]
let cnt = Ident.Tvar "cnt"

(* cnt s k = if k <= 0 then 0 else cnt s (k - 1) + (if s[k-1] = 0 then 0 else 1);
   the body only matters to the solver, not to this family *)
let cnt_def =
  let fs = Ident.Tvar "fs" and k = Ident.Tvar "k" in
  let vfs = Term.mk_var fs seq and vk = Term.mk_var k int in
  let km1 = T_int.mk_sub vk (T_int.one ()) in
  let body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq vk (T_int.zero ())))
      (T_int.zero ())
      (T_int.mk_add
         (Term.mk_fvar_app cnt [ seq; int ] int [ vfs; km1 ])
         (T_bool.mk_if_then_else
            (T_bool.of_formula
               (Formula.eq (T_seq.mk_nth int vfs km1) (T_int.zero ())))
            (T_int.zero ()) (T_int.one ())))
  in
  ([ (fs, seq); (k, int) ], int, body, true, Formula.mk_true ())

let fenv = Map.Poly.singleton cnt cnt_def

let fam ?(fenv = fenv) limit =
  Template.PredicateArrays.rec_fun_app_quals ~limit ~fenv params

let normalise phi =
  Evaluator.simplify (Normalizer.normalize (Evaluator.simplify phi))

let app ts = Term.mk_fvar_app cnt [ seq; int ] int ts
let acc_eq = normalise (Formula.eq vc (app [ vs; vi ]))
let self_eq = normalise (Formula.eq vi (app [ vs; vi ]))
let mem q l = List.mem (strs l) (Formula.str_of q) ~equal:String.equal

(* (a) *)
let () =
  let f = fam 1000 in
  check "(a) c = cnt s i is in the family" (mem acc_eq f);
  check "(a) i = cnt s i is not" (not (mem self_eq f))

(* (b) *)
let () =
  let f = fam 1000 in
  (* [tvs_of] counts an applied function variable, and the defined function
     is not a free symbol *)
  let pset = Set.Poly.of_list [ s; i; c; cnt ] in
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
  check "(c) the family has more than one member" (List.length f > 1);
  check "(c) a cap of one keeps the first"
    (List.equal String.equal (strs (fam 1)) (strs (List.take f 1)));
  check "(c) a cap of zero gives none" (List.is_empty (fam 0));
  check "(c) no definition gives none"
    (List.is_empty (fam ~fenv:Map.Poly.empty 1000))

(* (d) *)
let () =
  let fargs, srt, b, _, cc = cnt_def in
  check "(d) a non-recursive definition contributes nothing"
    (List.is_empty
       (fam ~fenv:(Map.Poly.singleton cnt (fargs, srt, b, false, cc)) 1000));
  let fs = Ident.Tvar "fs" in
  check "(d) a sequence-valued recursive definition contributes nothing"
    (List.is_empty
       (fam
          ~fenv:
            (Map.Poly.singleton (Ident.Tvar "g")
               ([ (fs, seq) ], seq, Term.mk_var fs seq, true, Formula.mk_true ()))
          1000));
  let w = Ident.Tvar "w" in
  check "(d) a formal no reached term fills: nothing"
    (List.is_empty
       (fam
          ~fenv:
            (Map.Poly.singleton (Ident.Tvar "h")
               ( [ (w, T_string.SString) ],
                 int,
                 T_int.zero (),
                 true,
                 Formula.mk_true () ))
          1000));
  let k = Ident.Tvar "k" in
  let pos = Ident.Tvar "pos" in
  let posd =
    ( [ (fs, seq); (k, int) ],
      T_bool.SBool,
      T_bool.of_formula (Formula.leq (T_int.zero ()) (Term.mk_var k int)),
      true,
      Formula.mk_true () )
  in
  let f = fam ~fenv:(Map.Poly.singleton pos posd) 1000 in
  let want =
    normalise
      (Formula.of_bool_term
         (Term.mk_fvar_app pos [ seq; int ] T_bool.SBool [ vs; vi ]))
  in
  check "(d) a Bool-valued recursive definition gives its application"
    (mem want f)

(* (e) *)
let () =
  LogicOld.set_fenv fenv;
  let off = quals_of 0 params and on = quals_of 1000 params in
  let added = Set.diff on off in
  let want = Set.Poly.of_list (fam 1000) in
  check "(e) the qualifiers with it off are kept" (Set.is_subset off ~of_:on);
  check "(e) nothing but the family is new" (Set.is_subset added ~of_:want);
  check "(e) the accumulator equation is in the space" (Set.mem on acc_eq);
  LogicOld.set_fenv (FunEnv.mk_empty ());
  check "(e) no definition registered: the same qualifiers"
    (Set.equal (quals_of 0 params) (quals_of 1000 params))

let () =
  printf "rec_fun_app_quals: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
