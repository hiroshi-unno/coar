(* Does [plain_first = All _] search the cell-free template first and switch
   to the celled one exactly when it promises?

   With the switch on, the array template of a predicate with cells is held
   to the template it would get with no cells until its [failures]
   calls of [update_with_labels] have asked for growth, and from then on to
   the celled template of the same shape.  Held here, for the plain and the
   unsat-core template alike, on a predicate over two integer arrays and an
   integer (two integer cell index columns, so with guards on four guard
   holes):
     (a) before any failure the template is the one built with no cells: the
         predicate's own binders only, the same holes, the same qualifiers;
     (b) an update whose labels ask for no growth (a timeout, a qualifier
         dependency) does not switch;
     (c) with a threshold of 2, one growth failure does not switch, and the
         template is the cell-free one at the grown shape;
     (d) the failure that reaches the threshold switches, and the template is
         then the celled template of an instance with the switch off that
         received the same updates: same binders, holes and qualifiers;
     (e) a restart of the shape after the switch keeps the cells;
     (f) with the switch off the first template is already the celled one.
   And for [Sort_var_only]'s [universal_arrays], with
   [plain_first = Sort_var_only _] and the arrays indexed by integers
   (so the sort-variable case never fires), against constraints applying the
   predicate twice:
     (g) with the switch on and a [Bool]-valued array passed as the same
         variable at both applications of a clause, the first template is the
         cell-free one, and the failure that reaches the threshold gives the
         celled one;
     (h) with the switch off the same constraints give the celled template at
         once;
     (i) with the switch on and the [Bool] array renamed at the second
         application (so changed by the clause), the celled template is given
         at once;
     (j) with the switch on, an [Int]-valued array passed unchanged does not
         count, and the celled template is given at once.
   And for [new_shapes_only], with a threshold of 2,
   first with [restart_ladder] off, so that a restart returns the shape to
   its start whatever the epoch did:
     (k) with the switch on, a failure, a restart and a second failure at the
         same (starting) shape count once, so the template stays cell-free;
         a failure at a shape not within the first counts, and switches;
     (l) with the switch off the same failure, restart and failure switch.
   Then with [restart_ladder] at its default (on), where a restart after an
   epoch that did not grow the number of disjuncts climbs to more of them:
     (m) a coefficient-bound failure, a restart (to two disjuncts) and a
         second failure there count twice, since two disjuncts are not
         within one, and switch;
     (n) with [restart_ladder_after_growth] off, a shape failure (which
         grows the disjuncts, the quantifier count being inert here), a
         restart (back to one disjunct, as the epoch grew) and a failure at
         the start count once and stay cell-free; the next failure, at the
         grown shape, switches;
     (o) with [restart_ladder_after_growth] at its default (on), the same
         shape failure and restart climb the ladder to two disjuncts, so the
         second failure is at a shape not within the first and switches.
   No solver is run; the templates are generated directly.
     dune build test/plain_template_first.exe \
       && ./_build/default/test/plain_template_first.exe *)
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

(* [first] is [plain_first = All]; otherwise [svo] is [Sort_var_only] and
   neither is [Off] *)
let plain_first ~svo ~ua ~nso ~first ~k =
  if first then sprintf {|["All", {"failures": %d, "new_shapes_only": %b}]|} k nso
  else if svo then
    sprintf
      {|["Sort_var_only", {"universal_arrays": %b, "failures": %d, "new_shapes_only": %b}]|}
      ua k nso
  else {|["Off"]|}

let config ?(extra = "") ?(svo = false) ?(ua = true) ?(nso = false) ~first ~k
    ~cells () =
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } }, "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": %d,
             "replace_array_terms": false, "boundary_quals": true,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false, "guard_max_index_columns": 2 },
             "cell_guard_disjuncts": true,
             "plain_first": %s %s }|}
         cells (plain_first ~svo ~ua ~nso ~first ~k) extra
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let a = Ident.Tvar "a"
let b = Ident.Tvar "b"
let i = Ident.Tvar "i"
let params = [ (a, arr); (b, arr); (i, int) ]
let vi = Term.mk_var i int

let quals =
  [
    Formula.geq vi (T_int.zero ());
    Formula.eq
      (T_array.mk_select int int (Term.mk_var a arr)
         (T_int.mk_add (T_array.mk_select int int (Term.mk_var b arr) vi) vi))
      vi;
  ]

let instance ?extra ?svo ?ua ?nso ?(formulas = []) ?(params = params) ~first ~k
    ~cells () :
    (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config = config ?extra ?svo ?ua ?nso ~first ~k ~cells ()
            end)
            (struct
              let name = Ident.Tvar "I"
              let sorts = List.map ~f:snd params
              let fenv = FunEnv.mk_empty ()
              let sol_space = Map.Poly.empty
              let id = None
              let problem_int_consts = lazy []
              let problem_formulas = lazy formulas
              let declared_atoms = lazy []
              let problem_clauses = lazy []
              let problem_has_wf = lazy false
              let sequence_cells = true
              let sequence_sentinel_cell = true
              let hidden_positions () = []
            end))

let hspace : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.of_list quals;
    qdeps = Map.Poly.empty;
  }

let templates ?(hspace = hspace) (module FT : Template.Function.Type) =
  [
    ("plain", FT.gen_template ~ucore:None hspace);
    ("ucore", FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace);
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
        (sprintf "%s: same binders (%s | %s)" tag
           (String.concat ~sep:"," (binder_sorts x))
           (String.concat ~sep:"," (binder_sorts y)))
        (List.equal String.equal (binder_sorts x) (binder_sorts y));
      check
        (sprintf "%s: same number of holes (%d, %d)" tag
           (List.length (holes x))
           (List.length (holes y)))
        (List.length (holes x) = List.length (holes y));
      check
        (sprintf "%s: same qualifiers per hole" tag)
        (List.equal (List.equal String.equal)
           (List.map (holes x) ~f:(hole_quals x))
           (List.map (holes y) ~f:(hole_quals y))))

let celled ?(params = params) tag ts =
  List.iter ts ~f:(fun (which, t) ->
      check
        (sprintf "%s %s: binds more than the predicate's own parameters" tag
           which)
        (List.length (binder_env t) > List.length params))

let uncelled ?(params = params) tag ts =
  List.iter ts ~f:(fun (which, t) ->
      check
        (sprintf "%s %s: binds only the predicate's own parameters" tag which)
        (List.length (binder_env t) = List.length params))

let growth = Set.Poly.singleton Template.PredicateArrays.Coeff
let shape = Set.Poly.singleton Template.Function.Shape

let () =
  let open Template.Function in
  (* (a) *)
  let on1 = instance ~first:true ~k:1 ~cells:1 () in
  let none = instance ~first:false ~k:1 ~cells:0 () in
  uncelled "(a)" (templates on1);
  same "(a) as no cells" (templates on1) (templates none);
  (* (b) *)
  let (module On1) = on1 in
  On1.update_with_labels (Set.Poly.singleton TimeOut);
  On1.update_with_labels (Set.Poly.singleton QualDep);
  On1.update_with_labels Set.Poly.empty;
  uncelled "(b) after non-growth updates" (templates on1);
  (* (c) *)
  let on2 = instance ~first:true ~k:2 ~cells:1 () in
  let (module On2) = on2 in
  let (module None_) = none in
  On2.update_with_labels shape;
  None_.update_with_labels shape;
  uncelled "(c) one failure of two" (templates on2);
  same "(c) as no cells at the grown shape" (templates on2) (templates none);
  (* (d) *)
  let off = instance ~first:false ~k:1 ~cells:1 () in
  let (module Off) = off in
  Off.update_with_labels shape;
  On2.update_with_labels growth;
  Off.update_with_labels growth;
  celled "(d) at the threshold" (templates on2);
  same "(d) as the celled template of the same updates" (templates on2)
    (templates off);
  (* (e) *)
  On2.restart ();
  Off.restart ();
  celled "(e) after a restart" (templates on2);
  same "(e) as the celled template after a restart" (templates on2)
    (templates off);
  (* (f) *)
  celled "(f) switch off" (templates (instance ~first:false ~k:1 ~cells:1 ()))

(* two applications of [I] in one clause: the first array passed unchanged or
   renamed, the others changed.  [bparams] has a [Bool]-valued first array,
   the shape of a universally quantified relation; [params] an [Int]-valued
   one. *)
let barr = T_array.mk_array_sort int T_bool.SBool
let bparams = [ (a, barr); (b, arr); (i, int) ]
let bhspace = { hspace with params = bparams }
let var x s = Term.mk_var (Ident.Tvar x) s

let step ~params ~a2 =
  let sa = snd (List.hd_exn params) in
  let app xs =
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "I") (List.map ~f:snd params) xs)
  in
  Formula.mk_imply
    (app [ var "a" sa; var "b" arr; var "i" int ])
    (app [ var a2 sa; var "b2" arr; var "i2" int ])

let binstance ~on ~a2 =
  instance ~svo:true ~ua:on ~params:bparams
    ~formulas:[ step ~params:bparams ~a2 ]
    ~first:false ~k:2 ~cells:1 ()

let () =
  let growth = Set.Poly.singleton Template.PredicateArrays.Coeff in
  (* (g) *)
  let g = binstance ~on:true ~a2:"a" in
  uncelled ~params:bparams "(g) a universal relation"
    (templates ~hspace:bhspace g);
  let (module G) = g in
  G.update_with_labels growth;
  uncelled ~params:bparams "(g) one failure of two"
    (templates ~hspace:bhspace g);
  G.update_with_labels growth;
  celled ~params:bparams "(g) at the threshold" (templates ~hspace:bhspace g);
  (* (h) *)
  celled ~params:bparams "(h) switch off"
    (templates ~hspace:bhspace (binstance ~on:false ~a2:"a"));
  (* (i) *)
  celled ~params:bparams "(i) the relation changed by the clause"
    (templates ~hspace:bhspace (binstance ~on:true ~a2:"a2"));
  (* (j) *)
  celled "(j) an Int-valued array passed unchanged"
    (templates
       (instance ~svo:true ~ua:true
          ~formulas:[ step ~params ~a2:"a" ]
          ~first:false ~k:2 ~cells:1 ()))

let () =
  (* [ladder]: [None] leaves [restart_ladder] at its default; [after_growth]:
     [None] leaves [restart_ladder_after_growth] at its default *)
  let new_only ?(ladder = Some false) ?after_growth on =
    instance ~nso:on
      ~extra:
        ((match ladder with
         | None -> ""
         | Some l -> sprintf {|, "restart_ladder": %b|} l)
        ^
        match after_growth with
        | None -> ""
        | Some g -> sprintf {|, "restart_ladder_after_growth": %b|} g)
      ~first:true ~k:2 ~cells:1 ()
  in
  (* (k) *)
  let k = new_only true in
  let (module K) = k in
  K.update_with_labels growth;
  K.restart ();
  K.update_with_labels growth;
  uncelled "(k) a repeat failure at a counted shape" (templates k);
  K.update_with_labels growth;
  celled "(k) a failure at a new shape" (templates k);
  (* (l) *)
  let l = new_only false in
  let (module L) = l in
  L.update_with_labels growth;
  L.restart ();
  L.update_with_labels growth;
  celled "(l) switch off: the repeat counts" (templates l);
  (* (m) *)
  let m = new_only ~ladder:None true in
  let (module M) = m in
  M.update_with_labels growth;
  M.restart ();
  M.update_with_labels growth;
  celled "(m) ladder: the restart's larger shape counts" (templates m);
  (* (n) *)
  let n = new_only ~ladder:None ~after_growth:false true in
  let (module N) = n in
  N.update_with_labels shape;
  N.restart ();
  N.update_with_labels shape;
  uncelled "(n) ladder: a repeat at the start after growth" (templates n);
  N.update_with_labels shape;
  celled "(n) ladder: a failure at the grown shape" (templates n);
  (* (o) *)
  let o = new_only ~ladder:None true in
  let (module O) = o in
  O.update_with_labels shape;
  O.restart ();
  O.update_with_labels shape;
  celled "(o) ladder after growth: the restart's larger shape counts"
    (templates o)

let () =
  printf "plain template first: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
