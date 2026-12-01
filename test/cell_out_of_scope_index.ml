(* Does [cells.without_out_of_scope_index] read the right accesses, and does
   it leave alone every predicate that has no cell?

   [CellQual.has_out_of_scope_index]:
     (a) a sequence read [seq.nth s j] at a variable [j] that no argument of
         an unknown names is an out-of-scope index, as an array read is;
     (b) [seq.nth s (i + 1)] with [i] an argument is not;
     (c) [seq.store s j v] and both index positions of [seq.extract s i n]
         are read, and [seq.len s] is not an access;
     (d) [select a j] at an out-of-scope [j] still counts, and a premise
         equation [j = i] fixes [j].
   The setting, on a predicate over three integers (no array, no sequence),
   under [Cells_regardless], [Defer_cells] and [Withhold_cells]:
     (e) the setting reads nothing of the problem that [Cells_regardless]
         does not read: the problem's formulas are forced exactly as often;
     (f) the first template, and the template after three growth failures and
         a restart, have the same binders, holes and qualifiers per hole as
         under [Cells_regardless] -- the setting is a no-op there.
   On a predicate over a sequence and two integers whose clauses read the
   sequence only at argument terms:
     (g) [Defer_cells] starts cell-free and gives the cells after
         [plain_first]'s [failures] growth failures;
     (h) [Withhold_cells] stays cell-free after them;
     (i) with a goal reading the sequence at an out-of-scope index, both give
         the cells at once.
   No solver is run; the templates are generated directly.
     dune build test/cell_out_of_scope_index.exe \
       && ./_build/default/test/cell_out_of_scope_index.exe *)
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
let seq = T_seq.mk_seq_sort int
let arr = T_array.mk_array_sort int int
let var x s = Term.mk_var (Ident.Tvar x) s
let app sorts xs = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "I") sorts xs)
let has = PCSatCommon.CellQual.has_out_of_scope_index

(* I(s, i, b) /\ <premise> => <concl> *)
let clause premise concl =
  Formula.mk_imply
    (Formula.and_of
       [
         app [ seq; int; int ] [ var "s" seq; var "i" int; var "b" int ];
         premise;
       ])
    concl

let s = var "s" seq
let vi = var "i" int
let vj = var "j" int
let vb = var "b" int

let () =
  (* (a) *)
  check "(a) seq.nth at an out-of-scope index"
    (has
       [ clause (Formula.gt (T_seq.mk_nth int s vj) vb) (Formula.mk_false ()) ]);
  (* (b) *)
  check "(b) seq.nth at an argument term"
    (not
       (has
          [
            clause
              (Formula.leq
                 (T_seq.mk_nth int s (T_int.mk_add vi (T_int.one ())))
                 vb)
              (app [ seq; int; int ] [ s; T_int.mk_add vi (T_int.one ()); vb ]);
          ]));
  (* (c) *)
  check "(c) seq.store at an out-of-scope index"
    (has
       [
         clause
           (Formula.eq (var "s2" seq) (T_seq.mk_store int s vj vb))
           (app [ seq; int; int ] [ var "s2" seq; vi; vb ]);
       ]);
  check "(c) seq.extract at an out-of-scope offset"
    (has
       [
         clause
           (Formula.eq (var "s2" seq) (T_seq.mk_extract int s vj vi))
           (app [ seq; int; int ] [ var "s2" seq; vi; vb ]);
       ]);
  check "(c) seq.extract at an out-of-scope length"
    (has
       [
         clause
           (Formula.eq (var "s2" seq) (T_seq.mk_extract int s vi vj))
           (app [ seq; int; int ] [ var "s2" seq; vi; vb ]);
       ]);
  check "(c) seq.len is not an access"
    (not
       (has
          [ clause (Formula.lt vj (T_seq.mk_len int s)) (Formula.mk_false ()) ]));
  (* (d) *)
  let a = var "a" arr in
  let aclause premise =
    Formula.mk_imply
      (Formula.and_of [ app [ arr; int ] [ a; vi ]; premise ])
      (Formula.mk_false ())
  in
  check "(d) select at an out-of-scope index"
    (has [ aclause (Formula.gt (T_array.mk_select int int a vj) vb) ]);
  check "(d) select at an index a premise equation fixes"
    (not
       (has
          [
            aclause
              (Formula.and_of
                 [
                   Formula.eq vj vi;
                   Formula.gt (T_array.mk_select int int a vj) vb;
                 ]);
          ]))

let config ~choice =
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } }, "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 1, "boundary_quals": true,
             "guard_max_index_columns": 2,
             "without_out_of_scope_index": [%S] },
             "cell_guard_disjuncts": true,
             "plain_first": ["Sort_var_only", {"failures": 3}] }|}
         choice
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let instance ~choice ~params ~formulas : (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config = config ~choice
            end)
            (struct
              let name = Ident.Tvar "I"
              let sorts = List.map ~f:snd params
              let fenv = FunEnv.mk_empty ()
              let sol_space = Map.Poly.empty
              let id = None
              let problem_int_consts = lazy []
              let problem_formulas = formulas
              let declared_atoms = lazy []
              let problem_clauses = lazy []
              let problem_has_wf = lazy false
              let sequence_cells = true
              let sequence_sentinel_cell = true
              let hidden_positions () = []
            end))

let hspace params quals : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.of_list quals;
    qdeps = Map.Poly.empty;
  }

let templates hs (module FT : Template.Function.Type) =
  [
    ("plain", FT.gen_template ~ucore:None hs);
    ("ucore", FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hs);
  ]

let binder_env ((_, t), _, _, _) =
  Logic.to_old_sort_env_list @@ fst @@ Logic.Term.let_lam t

let binder_sorts t =
  List.map (binder_env t) ~f:(fun (_, s) -> Term.str_of_sort s)

let holes (_, _, _, hs) = hs

let hole_quals t (_, qs) =
  let ren =
    Map.Poly.of_alist_exn
    @@ List.mapi (binder_env t) ~f:(fun i (x, _) ->
        (x, Ident.Tvar (sprintf "#%d" i)))
  in
  List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of (Formula.rename ren q))

let same tag t1 t2 =
  List.iter2_exn t1 t2 ~f:(fun (which, x) (_, y) ->
      let tag = sprintf "%s %s" tag which in
      check
        (sprintf "%s: same binders" tag)
        (List.equal String.equal (binder_sorts x) (binder_sorts y));
      check
        (sprintf "%s: same number of holes" tag)
        (List.length (holes x) = List.length (holes y));
      check
        (sprintf "%s: same qualifiers per hole" tag)
        (List.equal (List.equal String.equal)
           (List.map (holes x) ~f:(hole_quals x))
           (List.map (holes y) ~f:(hole_quals y))))

let ncelled ~params tag ts ~celled =
  List.iter ts ~f:(fun (which, t) ->
      check
        (sprintf "%s %s: %s" tag which
           (if celled then "celled" else "cell-free"))
        (Bool.equal celled (List.length (binder_env t) > List.length params)))

let growth = Set.Poly.singleton Template.Function.Shape

(* (e), (f) *)
let () =
  let x = Ident.Tvar "x" and y = Ident.Tvar "y" and z = Ident.Tvar "z" in
  let params = [ (x, int); (y, int); (z, int) ] in
  let hs =
    hspace params
      [
        Formula.geq (Term.mk_var x int) (T_int.zero ());
        Formula.eq (Term.mk_var y int)
          (T_int.mk_mul (T_int.mk_int (Z.of_int 2)) (Term.mk_var x int));
      ]
  in
  let forced = Hashtbl.create (module String) in
  let run choice =
    let formulas =
      lazy
        (Hashtbl.incr forced choice;
         [
           Formula.mk_imply
             (app [ int; int; int ]
                [ Term.mk_var x int; Term.mk_var y int; Term.mk_var z int ])
             (Formula.geq (Term.mk_var x int) (T_int.zero ()));
         ])
    in
    let (module M) = instance ~choice ~params ~formulas in
    let first = templates hs (module M) in
    for _ = 1 to 3 do
      M.update_with_labels growth
    done;
    let grown = templates hs (module M) in
    M.restart ();
    let restarted = templates hs (module M) in
    (first, grown, restarted)
  in
  let r1, g1, s1 = run "Cells_regardless" in
  List.iter [ "Defer_cells"; "Withhold_cells" ] ~f:(fun choice ->
      let r, g, s = run choice in
      same ("(f) " ^ choice ^ " first") r r1;
      same ("(f) " ^ choice ^ " after three growth failures") g g1;
      same ("(f) " ^ choice ^ " after a restart") s s1);
  let n c = Option.value ~default:0 (Hashtbl.find forced c) in
  check "(e) Defer_cells forces the problem's formulas as Cells_regardless does"
    (n "Defer_cells" = n "Cells_regardless");
  check
    "(e) Withhold_cells forces the problem's formulas as Cells_regardless does"
    (n "Withhold_cells" = n "Cells_regardless")

(* (g), (h), (i) *)
let () =
  let params =
    [ (Ident.Tvar "s", seq); (Ident.Tvar "i", int); (Ident.Tvar "b", int) ]
  in
  let hs = hspace params [ Formula.geq vi (T_int.zero ()) ] in
  let in_scope =
    lazy
      [
        clause
          (Formula.leq (T_seq.mk_nth int s (T_int.mk_add vi (T_int.one ()))) vb)
          (app [ seq; int; int ] [ s; T_int.mk_add vi (T_int.one ()); vb ]);
      ]
  in
  let out_of_scope =
    lazy
      (Lazy.force in_scope
      @ [ clause (Formula.gt (T_seq.mk_nth int s vj) vb) (Formula.mk_false ()) ]
      )
  in
  let after_failures choice formulas =
    let (module M) = instance ~choice ~params ~formulas in
    let first = templates hs (module M) in
    for _ = 1 to 3 do
      M.update_with_labels growth
    done;
    (first, templates hs (module M))
  in
  let f, g = after_failures "Defer_cells" in_scope in
  ncelled ~params "(g) Defer_cells first" f ~celled:false;
  ncelled ~params "(g) Defer_cells after three failures" g ~celled:true;
  let f, g = after_failures "Withhold_cells" in_scope in
  ncelled ~params "(h) Withhold_cells first" f ~celled:false;
  ncelled ~params "(h) Withhold_cells after three failures" g ~celled:false;
  List.iter [ "Defer_cells"; "Withhold_cells" ] ~f:(fun choice ->
      let f, _ = after_failures choice out_of_scope in
      ncelled ~params ("(i) " ^ choice ^ " first") f ~celled:true)

let () =
  printf "cell_out_of_scope_index: %d checks, %d violations\n" (!ok + !bad) !bad;
  if !bad > 0 then exit 1
