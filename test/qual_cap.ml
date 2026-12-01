(* Does [extra_quals.max_per_predicate] of the array template keep its contract?

   [cap_qualifiers ~limit qs] is all of [qs] when there are at most [limit],
   and otherwise exactly [limit] of them, the smallest by [Formula.ast_size]
   (ties by the set's own order), so a function of the set alone.  Held here:
     (a) under the limit, the set itself; a limit of 0, the empty set;
     (b) over it, a subset of exactly [limit] elements, every kept qualifier
         no larger than every dropped one;
     (c) the result does not depend on the order the set was built in;
     (d) through [gen_template], with the field [None] (and absent) every
         hole offers every qualifier, and with [Some 5] every hole offers a
         subset of those, among the five smallest -- in both the plain and
         the unsat-core template, the plain one offering exactly those five.
   No solver is run.
     dune build test/qual_cap.exe && ./_build/default/test/qual_cap.exe *)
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

let int = T_int.SInt
let n = Ident.Tvar "n"
let m = Ident.Tvar "m"
let k = Ident.Tvar "k"
let vn = Term.mk_var n int
let vm = Term.mk_var m int
let vk = Term.mk_var k int
let params = [ (n, int); (m, int); (k, int) ]

(* twenty qualifiers of sizes from small to large *)
let quals =
  let c i = T_int.mk_int (Z.of_int i) in
  List.concat
    [
      List.map [ vn; vm; vk ] ~f:(fun v -> Formula.geq v (c 0));
      List.map [ 1; 2; 3 ] ~f:(fun i -> Formula.leq vn (T_int.mk_add vm (c i)));
      List.map [ 1; 2; 3; 4 ] ~f:(fun i ->
          Formula.leq (T_int.mk_add vn vk) (T_int.mk_add vm (c i)));
      List.map [ 1; 2; 3; 4; 5 ] ~f:(fun i ->
          Formula.eq
            (T_int.mk_add (T_int.mk_add vn vm) (T_int.mk_mul (c i) vk))
            (c i));
      List.map [ 1; 2; 3; 4; 5 ] ~f:(fun i ->
          Formula.mk_or
            (Formula.geq (T_int.mk_sub vn vm) (c i))
            (Formula.leq (T_int.mk_add vk vm) (T_int.mk_neg (c i))));
    ]

let qset = Set.Poly.of_list quals
let size = Formula.ast_size
let cap = Template.PredicateArrays.cap_qualifiers

(* (a) *)
let () =
  check "(a) twenty qualifiers" (Set.length qset = 20);
  check "(a) under the limit: the set itself" (Set.equal (cap ~limit:20 qset) qset);
  check "(a) far under the limit: the set itself"
    (Set.equal (cap ~limit:1000 qset) qset);
  check "(a) limit 0: nothing" (Set.is_empty (cap ~limit:0 qset))

(* (b) *)
let () =
  List.iter [ 1; 5; 11; 19 ] ~f:(fun limit ->
      let kept = cap ~limit qset in
      let dropped = Set.diff qset kept in
      check (sprintf "(b) limit %d: a subset" limit) (Set.is_subset kept ~of_:qset);
      check (sprintf "(b) limit %d: exactly the limit" limit)
        (Set.length kept = limit);
      check (sprintf "(b) limit %d: the smallest kept" limit)
        (Set.for_all kept ~f:(fun q ->
             Set.for_all dropped ~f:(fun d -> size q <= size d))))

(* (c) *)
let () =
  let other = Set.Poly.of_list (List.rev quals) in
  let other = Set.union (Set.Poly.of_list (List.take quals 7)) other in
  List.iter [ 3; 8; 13 ] ~f:(fun limit ->
      check (sprintf "(c) limit %d: independent of construction" limit)
        (Set.equal (cap ~limit qset) (cap ~limit other)))

(* (d) *)
let config field =
  match
    Template.PredicateArrays.Config.of_yojson
    @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 0,
             "replace_array_terms": false, "boundary_quals": false,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false } %s }|}
         field
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let templates field =
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config = config field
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
      quals = qset;
      qdeps = Map.Poly.empty;
    }
  in
  [
    ("plain", FT.gen_template ~ucore:None hspace);
    ("ucore", FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace);
  ]

(* the given qualifiers each hole of a template offers, as strings (the
   template adds [false] to every hole, which is not one of them) *)
let offered (_, _, _, holes) =
  let given = Set.Poly.map qset ~f:Formula.str_of in
  List.map holes ~f:(fun (_, qs) ->
      Set.Poly.of_list
      @@ List.filter_map qs ~f:(fun (_, (_, q)) ->
             let s = Formula.str_of q in
             if Set.mem given s then Some s else None))

(* the unsat-core template keeps only the qualifiers over Boolean variables,
   none of these, so there the claim is containment; the plain template
   offers all of them *)
let () =
  let smallest5 = Set.Poly.map (cap ~limit:5 qset) ~f:Formula.str_of in
  let all = Set.Poly.map qset ~f:Formula.str_of in
  let uncapped = templates "" in
  List.iter2_exn uncapped (templates {|, "extra_quals": {"max_per_predicate": null}|})
    ~f:(fun (name, absent) (_, none) ->
      let a = offered absent and b = offered none in
      check (sprintf "(d) %s: some hole" name) (not (List.is_empty a));
      check (sprintf "(d) %s: absent = null" name) (List.equal Set.equal a b);
      if String.equal name "plain" then
        check "(d) plain: uncapped holes offer every qualifier"
          (List.for_all a ~f:(Set.equal all)));
  List.iter2_exn uncapped (templates {|, "extra_quals": {"max_per_predicate": 5}|})
    ~f:(fun (name, u) (_, t) ->
      let hs = offered t and us = offered u in
      check (sprintf "(d) %s capped: some hole" name) (not (List.is_empty hs));
      check (sprintf "(d) %s capped: a subset of the uncapped holes" name)
        (List.length hs = List.length us
        && List.for_all2_exn hs us ~f:(fun h u -> Set.is_subset h ~of_:u));
      check (sprintf "(d) %s capped: among the five smallest" name)
        (List.for_all hs ~f:(fun h -> Set.is_subset h ~of_:smallest5));
      if String.equal name "plain" then
        check "(d) plain capped: exactly the five smallest"
          (List.for_all hs ~f:(Set.equal smallest5)))

let () =
  printf "qual_cap: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
