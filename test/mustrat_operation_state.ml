(* Does one retained MuStrat solver module give every public solve independent
   mutable operation state while sharing that state with the solve's child
   domains? *)

open Core
open Ast

let inner_config path of_yojson instantiate =
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match of_yojson obj with
      | Ok cfg -> (
          match instantiate cfg with
          | Ok cfg -> cfg
          | Error e -> failwith (path ^ ": " ^ Error.to_string_hum e))
      | Error msg -> failwith (path ^ ": " ^ msg))
  | _ -> failwith (path ^ ": not a [name, config] pair")

module M = MuStrat.Solver.Make (struct
  let config =
    inner_config "config/solver/mustrat.json" MuStrat.Config.of_yojson
      MuStrat.Config.instantiate_ext_files
end)

let initial = M.config.chc_initial_timeout

let cells () =
  let state = M.OperationState.current () in
  [
    Obj.repr state.main;
    Obj.repr state.backup;
    Obj.repr state.primal;
    Obj.repr state.dual;
    Obj.repr state.backup_primal;
    Obj.repr state.backup_dual;
    Obj.repr state.stalls;
    Obj.repr state.last_split_height;
    Obj.repr state.game_largest_literal;
    Obj.repr (M.last_refinement_plays ());
    Obj.repr (M.ask_started ());
    Obj.repr (M.play_check_secs ());
    Obj.repr (M.split_cut_seen ());
    Obj.repr (M.split_first_gate ());
    Obj.repr (M.last_check ());
    Obj.repr (M.last_bounded_ask ());
    Obj.repr (M.last_copy_blind_check ());
    Obj.repr (M.copy_blind_recheck_spent ());
    Obj.repr (M.cb_continuation ());
    Obj.repr (M.continuation ());
    Obj.repr (M.freed_reask_failures ());
    Obj.repr (M.upstream_rewrites ());
    Obj.repr (M.pred_index ());
    Obj.repr (M.copy_layout_primal ());
    Obj.repr (M.copy_layout_dual ());
    Obj.repr (M.wf_rank_pairs ());
    Obj.repr (M.skolem_term_order ());
    Obj.repr (M.joint_initial ());
    Obj.repr (M.joint_refinements ());
    Obj.repr (M.joint_refinement_id ());
    Obj.repr (M.rc_sides ());
    Obj.repr (M.wf_by_construction ());
    Obj.repr (M.wf_shape_of_key ());
    Obj.repr (M.wf_stepped_keys ());
    Obj.repr (M.wf_rank_regions ());
    Obj.repr (M.wf_region_vars ());
    Obj.repr (M.selected_extra_rows ());
    Obj.repr (M.steer_audit_moved ());
    Obj.repr (M.strategy_free_races ());
    Obj.repr (M.play_dump_ranks ());
    Obj.repr (M.contains_counts ());
  ]

let same_cells xs ys = List.for_all2_exn xs ys ~f:(fun x y -> phys_equal x y)
let continuation_probe = M.OperationState.slot (fun () -> ref None)
let finished_probes = Atomic.make []

let finish_probe () =
  match M.OperationState.take (continuation_probe ()) with
  | None -> ()
  | Some handle ->
      let rec add () =
        let old = Atomic.get finished_probes in
        if not (Atomic.compare_and_set finished_probes old (handle :: old)) then
          add ()
      in
      add ()

let () = M.OperationState.register_cleanup finish_probe

let finished handle =
  List.mem (Atomic.get finished_probes) handle ~equal:Int.equal

let snapshot () =
  let s = M.OperationState.current () in
  ( !(M.OperationState.budget ~backup:false true),
    !(s.stalls),
    !(s.last_split_height),
    !(s.game_largest_literal) )

let set (budget, stalls, height, literal) =
  let s = M.OperationState.current () in
  M.OperationState.budget ~backup:false true := budget;
  s.stalls := stalls;
  s.last_split_height := height;
  s.game_largest_literal := literal

let fresh = (initial, 0, 0, Z.one)
let sentinel_key marker = "operation-state-" ^ Int.to_string marker

let set_sentinels marker =
  let key = sentinel_key marker in
  (M.freed_reask_failures ()).(0) <- marker;
  M.upstream_rewrites () :=
    [ (key, [ (LogicOld.Formula.mk_true (), LogicOld.Formula.mk_true ()) ]) ];
  Hashtbl.set (M.pred_index ()) ~key ~data:marker;
  Hashtbl.set (M.copy_layout_primal ()) ~key ~data:[];
  Hashtbl.set (M.copy_layout_dual ()) ~key ~data:[];
  Hashtbl.set (M.wf_rank_pairs ()) ~key ~data:[];
  Hashtbl.set (M.skolem_term_order ()) ~key ~data:[];
  Hashtbl.set (M.joint_initial ()) ~key ~data:[];
  Hashtbl.set (M.joint_refinements ()) ~key ~data:[];
  M.joint_refinement_id () := marker;
  (M.rc_sides ()).(0).rc_turns <- marker;
  Hashtbl.set (M.wf_by_construction ()) ~key ~data:(Logic.BoolTerm.mk_bool true);
  Hashtbl.set (M.wf_shape_of_key ()) ~key ~data:(marker, marker + 1);
  Hash_set.add (M.wf_stepped_keys ()) key;
  Hashtbl.set (M.wf_rank_regions ()) ~key ~data:[];
  Hashtbl.set (M.wf_region_vars ()) ~key ~data:[];
  M.selected_extra_rows () := [ Map.Poly.empty ];
  Hashtbl.set (M.steer_audit_moved ()) ~key ~data:[];
  Hashtbl.set (M.play_dump_ranks ()) ~key ~data:marker;
  Stdlib.Atomic.set (M.contains_counts ()).(0) marker

let sentinels_are marker =
  let key = sentinel_key marker in
  (M.freed_reask_failures ()).(0) = marker
  && (match !(M.upstream_rewrites ()) with
    | (name, _) :: _ -> String.equal name key
    | [] -> false)
  && Option.value_map
       (Hashtbl.find (M.pred_index ()) key)
       ~default:false ~f:(Int.equal marker)
  && Hashtbl.mem (M.copy_layout_primal ()) key
  && Hashtbl.mem (M.copy_layout_dual ()) key
  && Hashtbl.mem (M.wf_rank_pairs ()) key
  && Hashtbl.mem (M.skolem_term_order ()) key
  && Hashtbl.mem (M.joint_initial ()) key
  && Hashtbl.mem (M.joint_refinements ()) key
  && !(M.joint_refinement_id ()) = marker
  && (M.rc_sides ()).(0).rc_turns = marker
  && Hashtbl.mem (M.wf_by_construction ()) key
  && Option.value_map
       (Hashtbl.find (M.wf_shape_of_key ()) key)
       ~default:false
       ~f:(fun shape -> Poly.equal shape (marker, marker + 1))
  && Hash_set.mem (M.wf_stepped_keys ()) key
  && Hashtbl.mem (M.wf_rank_regions ()) key
  && Hashtbl.mem (M.wf_region_vars ()) key
  && List.length !(M.selected_extra_rows ()) = 1
  && Hashtbl.mem (M.steer_audit_moved ()) key
  && Option.value_map
       (Hashtbl.find (M.play_dump_ranks ()) key)
       ~default:false ~f:(Int.equal marker)
  && Stdlib.Atomic.get (M.contains_counts ()).(0) = marker

let expect_sentinels name marker =
  if sentinels_are marker then printf "ok   %s\n%!" name
  else failwithf "%s: operation-state sentinels did not survive" name ()

let expect name expected actual =
  let b1, s1, h1, l1 = expected in
  let b2, s2, h2, l2 = actual in
  if b1 = b2 && s1 = s2 && h1 = h2 && Z.equal l1 l2 then
    printf "ok   %s\n%!" name
  else failwithf "%s: operation-state mismatch" name ()

let () =
  expect "module default" fresh (snapshot ());
  M.OperationState.with_fresh (fun () ->
      expect "first solve starts fresh" fresh (snapshot ());
      set (initial * 4, 1, 7, Z.of_int 41);
      set_sentinels 101;
      let parent_cells = cells () in
      let inherited =
        Domain.spawn (fun () -> (snapshot (), cells (), sentinels_are 101))
      in
      let inherited_state, inherited_cells, inherited_sentinels =
        Domain.join inherited
      in
      expect "internal child shares the operation"
        (initial * 4, 1, 7, Z.of_int 41)
        inherited_state;
      if not (same_cells parent_cells inherited_cells) then
        failwith "internal child received different operation cells"
      else printf "ok   internal child shares every operation cell\n%!";
      if not inherited_sentinels then
        failwith "internal child did not observe operation sentinels"
      else printf "ok   internal child observes every operation sentinel\n%!";
      expect_sentinels "child leaves parent sentinels intact" 101);
  expect "first solve restores its caller" fresh (snapshot ());
  if sentinels_are 101 then failwith "first solve leaked operation sentinels"
  else printf "ok   first solve restores fresh auxiliary state\n%!";
  M.OperationState.with_fresh (fun () ->
      expect "later solve does not inherit the first" fresh (snapshot ());
      if sentinels_are 101 then
        failwith "later solve inherited operation sentinels";
      set (initial * 8, 2, 9, Z.of_int 43));
  expect "later solve restores its caller" fresh (snapshot ());

  let ready = Atomic.make 0 in
  let release = Atomic.make false in
  let run marker mine =
    M.OperationState.with_fresh (fun () ->
        set mine;
        set_sentinels marker;
        let mine_cells = cells () in
        Atomic.incr ready;
        while not (Atomic.get release) do
          Domain.cpu_relax ()
        done;
        (snapshot (), mine_cells, sentinels_are marker))
  in
  let left_value = (initial * 16, 3, 11, Z.of_int 47) in
  let right_value = (initial * 32, 4, 13, Z.of_int 53) in
  let left = Domain.spawn (fun () -> run 201 left_value) in
  let right = Domain.spawn (fun () -> run 202 right_value) in
  while Atomic.get ready <> 2 do
    Domain.cpu_relax ()
  done;
  Atomic.set release true;
  let left_state, left_cells, left_sentinels = Domain.join left in
  let right_state, right_cells, right_sentinels = Domain.join right in
  expect "external left solve overwrites inherited state" left_value left_state;
  expect "external right solve overwrites inherited state" right_value
    right_state;
  if same_cells left_cells right_cells then
    failwith "external solves shared operation cells"
  else printf "ok   external solves own every operation cell\n%!";
  if not (left_sentinels && right_sentinels) then
    failwith "external solve lost or observed another solve's sentinels"
  else printf "ok   external solves preserve only their own sentinels\n%!";
  expect "concurrent solves leave the caller unchanged" fresh (snapshot ());

  let initial_counts =
    MuStrat.Solver.SkolemTerms.InitialAtomRows.last_counts ()
  in
  Array.fill initial_counts ~pos:0 ~len:(Array.length initial_counts) 0;
  let counts_ready = Atomic.make 0 in
  let counts_release = Atomic.make false in
  let counts marker =
    let mine = MuStrat.Solver.SkolemTerms.InitialAtomRows.last_counts () in
    mine.(0) <- marker;
    Atomic.incr counts_ready;
    while not (Atomic.get counts_release) do
      Domain.cpu_relax ()
    done;
    (mine.(0), Obj.repr mine)
  in
  let left_counts = Domain.spawn (fun () -> counts 301) in
  let right_counts = Domain.spawn (fun () -> counts 302) in
  while Atomic.get counts_ready <> 2 do
    Domain.cpu_relax ()
  done;
  Atomic.set counts_release true;
  let left_marker, left_cell = Domain.join left_counts in
  let right_marker, right_cell = Domain.join right_counts in
  if left_marker <> 301 || right_marker <> 302 then
    failwith "concurrent initial-row census reports interfered";
  if phys_equal left_cell right_cell then
    failwith "concurrent initial-row census reports shared an array";
  if initial_counts.(0) <> 0 then
    failwith "child initial-row census report changed its parent";
  printf "ok   initial-row census reports are domain-local\n%!";

  let ids = Array.init 20 ~f:(fun _ -> Domain.spawn M.next_split_dump_id) in
  let ids = Array.map ids ~f:Domain.join |> Array.to_list in
  if List.contains_dup ids ~compare:Int.compare then
    failwith "split dump ids were duplicated"
  else printf "ok   split dump ids are atomic\n%!";

  let a_after =
    M.OperationState.with_fresh (fun () ->
        let a = 101 in
        continuation_probe () := Some a;
        let b_ready = Atomic.make false in
        let b_release = Atomic.make false in
        let b =
          Domain.spawn (fun () ->
              M.OperationState.with_fresh (fun () ->
                  let b = 202 in
                  continuation_probe () := Some b;
                  Atomic.set b_ready true;
                  while not (Atomic.get b_release) do
                    Domain.cpu_relax ()
                  done;
                  b))
        in
        while not (Atomic.get b_ready) do
          Domain.cpu_relax ()
        done;
        if
          not
            (Option.value_map
               !(continuation_probe ())
               ~default:false ~f:(phys_equal a))
        then failwith "B replaced A's continuation handle";
        if finished a then failwith "B finished A's continuation handle";
        Atomic.set b_release true;
        let b = Domain.join b in
        if not (finished b) then failwith "B's continuation survived B cleanup";
        if finished a then failwith "B cleanup finished A's continuation";
        printf "ok   B cleans only B's continuation handle\n%!";
        a)
  in
  if not (finished a_after) then failwith "A's continuation survived A cleanup"
  else printf "ok   A cleanup finishes A's continuation handle\n%!";

  let exceptional = 303 in
  (try
     M.OperationState.with_fresh (fun () ->
         continuation_probe () := Some exceptional;
         raise Exit)
   with Exit -> ());
  if not (finished exceptional) then
    failwith "exceptional continuation survived cleanup"
  else printf "ok   exceptional exit finishes its continuation handle\n%!";

  let inject_timeout = ref false in
  let interrupting_slot =
    M.OperationState.slot (fun () ->
        if !inject_timeout then raise Common.Timer.Timeout else ref ())
  in
  let changed_before_interrupt = M.OperationState.slot (fun () -> ref 0) in
  let caller_cells = cells () in
  let caller_marker = changed_before_interrupt () in
  caller_marker := 17;
  let caller_handle = 404 in
  continuation_probe () := Some caller_handle;
  inject_timeout := true;
  let timed_out =
    try
      M.OperationState.with_fresh (fun () ->
          ignore (interrupting_slot ());
          ());
      false
    with Common.Timer.Timeout -> true
  in
  if not timed_out then failwith "direct Timeout injection was swallowed";
  if not (phys_equal caller_marker (changed_before_interrupt ())) then
    failwith "partially installed operation state was not restored";
  if !(changed_before_interrupt ()) <> 17 then
    failwith "restored operation state lost its caller value";
  if not (same_cells caller_cells (cells ())) then
    failwith "Timeout changed a production operation cell";
  if finished caller_handle then
    failwith "partial entry cleaned the caller's continuation handle";
  if
    not
      (Option.value_map
         !(continuation_probe ())
         ~default:false ~f:(Int.equal caller_handle))
  then failwith "partial entry discarded the caller's continuation handle";
  continuation_probe () := None;
  printf "ok   direct Timeout restores partial entry without caller cleanup\n%!";
  print_endline "21 ok, 0 failed"
