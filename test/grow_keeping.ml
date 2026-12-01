(* Does [grow_keeping_disjuncts] grow the array template by keeping its built
   disjuncts, and register exactly what the constraint generator relies on?

   Held here, on a predicate over an integer array and an integer with one
   cell and the cell guards on:
     (a) after one growth step, the switch-on build reports a kept template,
         and every hole of the previous template is a hole of the new one;
     (b) the new template is registered in [TemplateLineage] as grown from the
         previous one (physically) by a delta whose holes are exactly the new
         holes, and the new body is equivalent to the old body or the delta's
         body, the holes read as uninterpreted predicates (asked of Z3);
     (c) the new body is equivalent to the body a switch-off build at the same
         shape returns, under the bijection of holes in hole-map order (the
         disjuncts are drawn by the same generator, so the two differ only by
         names and the order of disjunction);
     (d) a build at a smaller shape (a restart) and a build over another
         qualifier set are fresh builds, registered as nothing grown;
     (e) with the switch off, no build registers anything.
   Run after any change to [PredicateArrays.gen_template]'s template assembly.
     dune build test/grow_keeping.exe && ./_build/default/test/grow_keeping.exe *)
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

let config ~on =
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
             "cross_array_quals": false,
             "guard_max_index_columns": 2 },
             "cell_guard_disjuncts": true,
             "grow_disj_when_qpa_inert": true,
             "grow_keeping_disjuncts": %b }|}
         on
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let a = Ident.Tvar "a"
let i = Ident.Tvar "i"
let params = [ (a, arr); (i, int) ]

let quals =
  let vi = Term.mk_var i int in
  [
    Formula.geq vi (T_int.zero ());
    Formula.leq vi (T_int.mk_int (Z.of_int 3));
    Formula.eq (T_array.mk_select int int (Term.mk_var a arr) vi) vi;
  ]

let hspace quals : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.of_list quals;
    qdeps = Map.Poly.empty;
  }

let instance ~on : (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config = config ~on
            end)
            (struct
              let name = Ident.Tvar "I"
              let sorts = [ arr; int ]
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
            end))

(* the hole map of the last build *)
let last_hole_map = ref []

(* a hole's qualifiers, printed, in the map's order *)
let quals_of ?(ren = Map.Poly.empty) hole_map h =
  List.Assoc.find_exn hole_map ~equal:Ident.tvar_equal h
  |> List.map ~f:(fun (_, (_, q)) -> Formula.str_of (Formula.rename ren q))

let build (module FT : Template.Function.Type) quals =
  let (_, tmpl), _, _, hole_map = FT.gen_template ~ucore:None (hspace quals) in
  last_hole_map := hole_map;
  (tmpl, List.map hole_map ~f:fst)

let grow (module FT : Template.Function.Type) =
  FT.update_with_labels (Set.Poly.of_list [ Template.PredicateArrays.DisjQPA ])

let restart (module FT : Template.Function.Type) = FT.restart ()

(* the body of a template as a formula over its lambda parameters, the holes
   left as predicate applications *)
let body ?(holes = []) tmpl =
  let senv, b = Logic.Term.let_lam tmpl in
  (* every hole is applied to the lambda parameters *)
  let hole_sort =
    Logic.Sort.mk_fun (List.map senv ~f:snd @ [ Logic.BoolTerm.SBool ])
  in
  ( senv,
    Logic.ExtTerm.to_old_fml Map.Poly.empty
      (Map.Poly.of_alist_exn
         (senv @ List.map holes ~f:(fun h -> (h, hole_sort))))
      b )

(* the second body over the first's parameter names *)
let same_params (senv1, _) (senv2, phi2) =
  Formula.rename
    (Map.Poly.of_alist_exn
    @@ List.map2_exn senv2 senv1 ~f:(fun (x2, _) (x1, _) -> (x2, x1)))
    phi2

let valid phi =
  match Z3Smt.Z3interface.check_valid ~id:None (FunEnv.mk_empty ()) phi with
  | `Valid -> true
  | _ -> false

let count name =
  match Stdlib.Hashtbl.find_opt Common.PhaseTime.table name with
  | Some a -> a.Common.PhaseTime.count
  | None -> 0

let mem_holes hs h = List.mem hs h ~equal:Ident.tvar_equal

let () =
  Stdlib.Hashtbl.reset Common.PhaseTime.table;
  Common.PhaseTime.on := true;
  (* (e) off first: nothing registered, the reader stays inactive *)
  let off = instance ~on:false in
  let t_off1, _ = build off quals in
  grow off;
  let t_off2, holes_off2 = build off quals in
  let map_off2 = !last_hole_map in
  check "(e) off: nothing registered"
    (Option.is_none (PCSatCommon.TemplateLineage.find t_off2)
    && Option.is_none (PCSatCommon.TemplateLineage.find t_off1));
  check "(e) off: reader inactive" (not (PCSatCommon.TemplateLineage.active ()));
  check "(e) off: no kept event" (count "synthesis/grow-keeping/kept" = 0);
  (* (a) on *)
  let on = instance ~on:true in
  check "on: reader active" (PCSatCommon.TemplateLineage.active ());
  let t1, holes1 = build on quals in
  grow on;
  let t2, holes2 = build on quals in
  let map2 = !last_hole_map in
  check "(a) one kept build" (count "synthesis/grow-keeping/kept" = 1);
  check "(a) old holes kept" (List.for_all holes1 ~f:(mem_holes holes2));
  check "(a) one more disjunct's hole"
    (List.length holes2 = List.length holes1 + 1);
  (* (b) the registration *)
  (match PCSatCommon.TemplateLineage.find t2 with
  | None -> check "(b) grown template registered" false
  | Some e ->
      check "(b) registered from the previous template" (phys_equal e.old t1);
      check "(b) delta holes are the new holes"
        (List.length e.delta_holes = 1
        && List.for_all e.delta_holes ~f:(fun h ->
            mem_holes holes2 h && not (mem_holes holes1 h)));
      let b2 = body ~holes:holes2 t2
      and b1 = body ~holes:holes1 t1
      and bd = body ~holes:e.delta_holes e.delta in
      let phi1 = same_params b2 b1 and phid = same_params b2 bd in
      check "(b) new body <=> old body \\/ delta body"
        (valid (Formula.mk_iff (snd b2) (Formula.or_of [ phi1; phid ])));
      check "(b) the check can fail: new body <=> old body is not valid"
        (not (valid (Formula.mk_iff (snd b2) phi1))));
  (* (c) against the switch-off build at the same shape *)
  (* a bijection of holes that pairs equal qualifier lists: a fresh build and a
     kept one draw their holes in different orders, and what makes two holes
     counterparts is the qualifiers they choose from *)
  (* the switch-off build's lambda parameters (its cell columns are drawn by
     its own instance) renamed to the kept build's *)
  let param_ren =
    let senv_on, _ = Logic.Term.let_lam t2
    and senv_off, _ = Logic.Term.let_lam t_off2 in
    Map.Poly.of_alist_exn
    @@ List.map2_exn senv_off senv_on ~f:(fun (x, _) (y, _) -> (x, y))
  in
  let pairs =
    List.fold holes_off2
      ~init:(Some ([], holes2))
      ~f:(fun acc h_off ->
        Option.bind acc ~f:(fun (pairs, unused) ->
            match
              List.find unused ~f:(fun h_on ->
                  List.equal String.equal
                    (quals_of ~ren:param_ren map_off2 h_off)
                    (quals_of map2 h_on))
            with
            | None -> None
            | Some h_on ->
                Some
                  ( (h_off, h_on) :: pairs,
                    List.filter unused ~f:(Fn.non (Ident.tvar_equal h_on)) )))
  in
  if Option.is_some (Sys.getenv "GROW_KEEPING_DEBUG") then
    List.iter
      [ ("off", map_off2, holes_off2); ("on", map2, holes2) ]
      ~f:(fun (n, m, hs) ->
        List.iter hs ~f:(fun h ->
            printf "%s %s: %s\n" n (Ident.name_of_tvar h)
              (String.concat ~sep:" ; " (quals_of m h))));
  check "(c) each hole has a counterpart with the same qualifiers"
    (match pairs with Some (_, []) -> true | _ -> false);
  check "(c) the check can fail: not every hole chooses from one list"
    (List.exists holes2 ~f:(fun h ->
         not
           (List.equal String.equal (quals_of map2 h)
              (quals_of map2 (List.hd_exn holes2)))));
  let pairs = match pairs with Some (p, _) -> p | None -> [] in
  let on_order = List.map pairs ~f:snd in
  let ren = Map.Poly.of_alist_exn pairs in
  let b2 = body ~holes:holes2 t2 and boff = body ~holes:holes_off2 t_off2 in
  let phi_off = Formula.rename ren (same_params b2 boff) in
  if Option.is_some (Sys.getenv "GROW_KEEPING_DEBUG") then
    printf "off holes %s\non holes %s\nkept %s\nfresh %s\n"
      (String.concat ~sep:"," (List.map holes_off2 ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map on_order ~f:Ident.name_of_tvar))
      (Formula.str_of (snd b2))
      (Formula.str_of phi_off);
  check "(c) kept body <=> fresh body up to hole names"
    (List.length pairs = List.length holes2
    && valid (Formula.mk_iff (snd b2) phi_off));
  (* (d) a restart, then another qualifier set *)
  restart on;
  let t3, _ = build on quals in
  check "(d) restart: nothing grown"
    (Option.is_none (PCSatCommon.TemplateLineage.find t3));
  check "(d) restart: a not-larger event"
    (count "synthesis/grow-keeping/not-larger" = 1);
  grow on;
  let t4, _ = build on (List.tl_exn quals) in
  check "(d) other qualifiers: nothing grown"
    (Option.is_none (PCSatCommon.TemplateLineage.find t4));
  check "(d) other qualifiers: a changed event"
    (count "synthesis/grow-keeping/changed" = 1);
  grow on;
  let t5, _ = build on (List.tl_exn quals) in
  check "(d) growth after the change is kept from the changed build"
    (match PCSatCommon.TemplateLineage.find t5 with
    | Some e -> phys_equal e.old t4
    | None -> false);
  printf "grow_keeping: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
