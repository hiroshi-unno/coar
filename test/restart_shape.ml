(* Where does a restart put the array template's shape?

   With [restart_to_configured_shape] off, a restart returns every
   predicate to one disjunct, one quantifier per array, coefficient bound 1
   and constant bound 0, whatever the configuration started from; with it on,
   to the configured starting shape.  Held here, on a predicate over an
   integer array and an integer:
     (a) the first shape is the configured one, with the switch on and off;
     (b) with the switch off and two configured disjuncts, a restart gives
         one disjunct and bounds 1 and 0;
     (c) with the switch on, a restart gives the configured two disjuncts,
         two quantifiers per array, and bounds 2 and 3, also after a growth;
     (d) on the fixed starting shape itself, the two settings agree after a
         restart;
     (e) with [grow_disj_when_qpa_inert] on and nq inert, nd = 1 + f after f
         growth steps; off, or with nq live, the alternating sequence;
     (f) the phase-time rows the growth and restart steps write;
     (g) with [restart_ladder], restarts after epochs that did not grow follow
         the ruler sequence 2, 1, 3, 1, 2, 1, 4, ... (the first epoch is the
         configured shape); with [restart_ladder_after_growth] off an epoch
         that grew returns to the restart shape and keeps the position, and
         at its default (on) it advances the ladder as any other epoch; and
         with [restart_ladder] off every restart gives the restart shape.
   No solver is run; the template modules are instantiated directly.
     dune build test/restart_shape.exe && ./_build/default/test/restart_shape.exe *)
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

let config ?(g1 = false) ?(ladder = false) ?(depth = false) ?after_growth ~on
    ~nd ~nq ~ubc ~ubd () =
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": %d, "number_of_qpa": %d,
             "bounds": { "atom": { "coeff": { "initial": %d,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": %d, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 1,
             "replace_array_terms": false, "boundary_quals": true,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false,
             "guard_max_index_columns": 2 },
             "cell_guard_disjuncts": true,
             "restart_to_configured_shape": %b,
             "grow_disj_when_qpa_inert": %b, "restart_ladder": %b,
             "term_depth_follows_shape": %b%s }|}
         nd nq ubc ubd on g1 ladder depth
         (match after_growth with
         | None -> ""
         | Some b -> sprintf {|, "restart_ladder_after_growth": %b|} b)
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int

let instance ?g1 ?ladder ?depth ?after_growth ~on ~nd ~nq ~ubc ~ubd () :
    (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config =
                config ?g1 ?ladder ?depth ?after_growth ~on ~nd ~nq ~ubc ~ubd ()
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

let shape (module FT : Template.Function.Type) = FT.str_of ()

let expect nd nq ubc ubd =
  sprintf
    "number of disjuncts : %d\n\
     number of quantifiers per array : %d\n\
     upper bound of the sum of the abs of coefficients : %d\n\
     upper bound of the sum of the abs of constant : %d\n\
     seeds : 0"
    nd nq ubc ubd

let restart (module FT : Template.Function.Type) = FT.restart ()

let grow (module FT : Template.Function.Type) =
  FT.update_with_labels
    (Set.Poly.of_list [ Template.PredicateArrays.DisjQPA ])

(* the number of disjuncts, read off the printed shape *)
let nd_of t =
  Scanf.sscanf (shape t) "number of disjuncts : %d" Fn.id

let nq_of t =
  Scanf.sscanf (shape t) "number of disjuncts : %d\nnumber of quantifiers per array : %d"
    (fun _ nq -> nq)

(* phase-time rows written by the template, read back from the account *)
let count name =
  match Stdlib.Hashtbl.find_opt Common.PhaseTime.table name with
  | Some a -> a.Common.PhaseTime.count
  | None -> 0

let reset_account () =
  Stdlib.Hashtbl.reset Common.PhaseTime.table;
  Common.PhaseTime.on := true

let ruler p =
  let rec tz p n = if p land 1 = 1 then n else tz (p lsr 1) (n + 1) in
  1 + tz p 0

(* (e) growth with [grow_disj_when_qpa_inert]; (f) the instrument's counts;
   (g) the restart ladder. *)
let growth_and_ladder () =
  (* (e) nq inert (term_depth_follows_shape off), switch on: nd = 1 + f *)
  let g = instance ~g1:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  let all = ref true in
  for f = 1 to 6 do
    grow g;
    if nd_of g <> 1 + f || nq_of g <> 1 then all := false
  done;
  check "(e) switch on, nq inert: nd = 1 + f, nq unchanged" !all;
  (* switch off: today's alternation, nd + nq even raises nd *)
  let today ~nd ~nq f =
    let nd = ref nd and nq = ref nq in
    for _ = 1 to f do
      if (!nd + !nq) mod 2 = 0 then incr nd else incr nq
    done;
    (!nd, !nq)
  in
  let o = instance ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  let all = ref true in
  for f = 1 to 6 do
    grow o;
    if Stdlib.(today ~nd:1 ~nq:1 f <> (nd_of o, nq_of o)) then all := false
  done;
  check "(e) switch off: the alternating sequence" !all;
  (* nq live (term_depth_follows_shape on): the switch changes nothing *)
  let l = instance ~g1:true ~depth:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  let all = ref true in
  for f = 1 to 6 do
    grow l;
    if Stdlib.(today ~nd:1 ~nq:1 f <> (nd_of l, nq_of l)) then all := false
  done;
  check "(e) switch on, nq live: the alternating sequence" !all;
  (* (f) the instrument on a scripted sequence: four growth steps from (1,1)
     off are nd, nq, nd, nq: two widen rows (nd=2, nd=3) and two inert; a
     restart then undoes nd=3 and restarts at 1 *)
  reset_account ();
  let i = instance ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  for _ = 1 to 4 do grow i done;
  check "(f) widen/nd=2 once" (count "synthesis/widen/nd=2" = 1);
  check "(f) widen/nd=3 once" (count "synthesis/widen/nd=3" = 1);
  check "(f) widen-inert twice" (count "synthesis/widen-inert" = 2);
  restart i;
  check "(f) restart-undo/nd=3 once" (count "synthesis/restart-undo/nd=3" = 1);
  check "(f) restart/nd=1 once" (count "synthesis/restart/nd=1" = 1);
  reset_account ();
  let i = instance ~g1:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  for _ = 1 to 4 do grow i done;
  check "(f) switch on: four widen rows, no inert"
    (List.for_all [ 2; 3; 4; 5 ] ~f:(fun n ->
         count (sprintf "synthesis/widen/nd=%d" n) = 1)
    && count "synthesis/widen-inert" = 0);
  Common.PhaseTime.on := false;
  (* (g) the ladder: restarts after epochs with no growth follow the ruler
     sequence; the first epoch is the configured shape *)
  let r = instance ~ladder:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  check "(g) first epoch at the configured shape"
    String.(shape r = expect 1 1 1 0);
  (* in order: [List.init] does not promise to apply its function from the
     first index *)
  let seen =
    List.rev
    @@ List.fold (List.range 0 8) ~init:[] ~f:(fun acc _ ->
           restart r;
           nd_of r :: acc)
  in
  check "(g) ruler schedule 2,1,3,1,2,1,4,1"
    (List.equal Int.equal seen (List.init 8 ~f:(fun k -> ruler (k + 2))));
  check "(g) ladder keeps the other fields"
    String.(shape r = expect 1 1 1 0);
  (* with [restart_ladder_after_growth] off, an epoch that grew returns to the
     restart shape and keeps the position *)
  let r =
    instance ~ladder:true ~after_growth:false ~on:false ~nd:1 ~nq:1 ~ubc:1
      ~ubd:0 ()
  in
  restart r;
  check "(g) a non-growing epoch climbs to 2" (nd_of r = 2);
  grow r;
  grow r;
  check "(g) the epoch grows" (nd_of r > 2);
  restart r;
  check "(g) after growth: back to the restart shape"
    String.(shape r = expect 1 1 1 0);
  restart r;
  check "(g) the position was kept: next value 1" (nd_of r = 1);
  restart r;
  check "(g) then 3" (nd_of r = 3);
  (* an epoch whose only growth is an inert nq counts as not grown *)
  let r = instance ~ladder:true ~on:false ~nd:2 ~nq:1 ~ubc:1 ~ubd:0 () in
  grow r;
  check "(g) an inert step: nd stays, nq rises" (nd_of r = 2 && nq_of r = 2);
  restart r;
  check "(g) an inert-only epoch at a start of 2 climbs: 1 + ruler 2 - 1"
    (nd_of r = 2);
  let r2 =
    instance ~ladder:true ~after_growth:false ~on:false ~nd:1 ~nq:1 ~ubc:1
      ~ubd:0 ()
  in
  grow r2;
  grow r2;
  restart r2;
  check "(g) nd grew 1->2 (plus an inert step): back to 1" (nd_of r2 = 1);
  (* with [restart_ladder_after_growth] at its default (on), an epoch that grew
     advances the ladder as well: every restart takes the next ruler value *)
  let a = instance ~ladder:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  restart a;
  check "(g) default after-growth: a non-growing epoch climbs to 2" (nd_of a = 2);
  grow a;
  grow a;
  check "(g) default after-growth: the epoch grows" (nd_of a > 2);
  let seen =
    List.rev
    @@ List.fold (List.range 0 3) ~init:[] ~f:(fun acc _ ->
           restart a;
           nd_of a :: acc)
  in
  check "(g) default after-growth: the ladder advances, 1,3,1"
    (List.equal Int.equal seen [ 1; 3; 1 ]);
  let a2 = instance ~ladder:true ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  grow a2;
  grow a2;
  restart a2;
  check "(g) default after-growth: nd grew 1->2, the ladder climbs to 2"
    (nd_of a2 = 2);
  let r3 = instance ~ladder:true ~on:false ~nd:1 ~nq:2 ~ubc:1 ~ubd:0 () in
  grow r3;
  check "(g) start with odd nd+nq: the step is inert" (nd_of r3 = 1);
  restart r3;
  check "(g) an inert-only epoch climbs the ladder" (nd_of r3 = 2);
  (* switch off: today's restart *)
  let o = instance ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  let all = ref true in
  for _ = 1 to 5 do
    restart o;
    if String.(shape o <> expect 1 1 1 0) then all := false
  done;
  check "(g) ladder off: every restart gives the restart shape" !all

let () =
  let off2 = instance ~on:false ~nd:2 ~nq:2 ~ubc:2 ~ubd:3 () in
  let on2 = instance ~on:true ~nd:2 ~nq:2 ~ubc:2 ~ubd:3 () in
  check "(a) first shape, switch off" String.(shape off2 = expect 2 2 2 3);
  check "(a) first shape, switch on" String.(shape on2 = expect 2 2 2 3);
  restart off2;
  check "(b) switch off: restart gives the fixed shape"
    String.(shape off2 = expect 1 1 1 0);
  restart on2;
  check "(c) switch on: restart gives the configured shape"
    String.(shape on2 = expect 2 2 2 3);
  grow on2;
  check "(c) growth moves the shape" String.(shape on2 <> expect 2 2 2 3);
  restart on2;
  check "(c) switch on: restart after growth gives the configured shape"
    String.(shape on2 = expect 2 2 2 3);
  let off1 = instance ~on:false ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  let on1 = instance ~on:true ~nd:1 ~nq:1 ~ubc:1 ~ubd:0 () in
  grow off1;
  grow on1;
  restart off1;
  restart on1;
  check "(d) the fixed shape: both settings agree after a restart"
    String.(shape off1 = shape on1 && shape on1 = expect 1 1 1 0);
  growth_and_ladder ();
  printf "restart_shape: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
