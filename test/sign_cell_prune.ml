(* Does [RankingCheck.sign_cell_ranking ~prune_empty] (MuStrat's
   [chain_pair_lex_candidate_sign_cells_prune]: an (earlier cell, later cell)
   combination of a region is dropped from the query when the state would
   have to cross a discriminator's threshold in a direction the region never
   moves it) find a ranking whenever the construction without it does, and is
   every ranking it finds one that contains every region?

   On random sets of regions between two integer states -- a robot moving
   towards a target one step at a time in one of two coordinates, with
   guards, positions that stay, and some regions that move away from the
   target -- the construction is asked with and without the switch:
   - with the switch it finds a ranking whenever it does without (a dropped
     combination is empty, so its demand is vacuous and dropping it can only
     make the query easier);
   - the order of every piece set returned with the switch contains every
     region, proved valid by Z3;
   - a mutant that also drops some non-empty combinations (a region staying in
     its cell) is caught: some piece set it returns misses a region.
   A fixed case, the robot of a game whose regions keep the target fixed and
   move one coordinate at a time towards the origin from both sides, is also
   asked: it states what the switch is for, a query that fails only through
   demands on empty combinations.

   With SIGN_CELLS_REPLAY=<file> it instead replays the question sets a run
   dumped under COAR_DUMP_SIGN_CELLS with and without the switch, printing
   per set each way's time and whether a ranking was found, and checks that
   the switch never loses one.

   No benchmark states this: the regions are what a play's refinement
   reads. *)

open Core
open Ast
open Ast.LogicOld
module R = PCSatCommon.RankingCheck

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let i n = T_int.mk_int (Z.of_int n)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let ints pre k =
  List.init k ~f:(fun j -> (Ident.Tvar (sprintf "%s%d" pre (j + 1)), T_int.SInt))

let tm (v, s) = Term.mk_var v s

let contains ~n regions pieces =
  let xs = List.map (ints "sx" n) ~f:tm and ys = List.map (ints "sy" n) ~f:tm in
  List.for_all regions ~f:(fun phi ->
      valid (Formula.mk_imply (phi xs ys) (R.template_order_pieces xs ys pieces)))

let rows_of ~n phi =
  let xs = List.map (ints "sx" n) ~f:tm and ys = List.map (ints "sy" n) ~f:tm in
  R.region_rows (ints "sx" n) (ints "sy" n) (phi xs ys)

let at l j = List.nth_exn l j

(* a move of position [coord] by [dir] under [guard], every other position of
   [n] kept *)
let move ~n ~coord ~dir guard xs ys =
  Formula.and_of
    (guard xs
    :: Formula.eq (at ys coord) (T_int.mk_add (at xs coord) (i dir))
    :: List.filter_map (List.init n ~f:Fn.id) ~f:(fun j ->
           if j = coord then None else Some (Formula.eq (at ys j) (at xs j))))

let timed f =
  let t0 = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))

let replay file =
  let lines =
    In_channel.read_lines file |> List.filter ~f:(fun l -> not (String.is_empty l))
  in
  let tot = Array.create ~len:2 0. in
  List.iteri lines ~f:(fun li line ->
      match String.lsplit2 line ~on:'|' with
      | None -> ()
      | Some (head, body) ->
          let n, is_int_s =
            match String.split (String.strip head) ~on:' ' with
            | [ n; s ] -> (Int.of_string n, s)
            | _ -> failwith "bad head"
          in
          let is_int p = Char.equal is_int_s.[p] '1' in
          let regions =
            String.split body ~on:';'
            |> List.map ~f:(fun r ->
                   String.split (String.strip r) ~on:' '
                   |> List.filter ~f:(fun s -> not (String.is_empty s))
                   |> List.map ~f:(fun row ->
                          match String.rsplit2 row ~on:':' with
                          | Some (ks, b) ->
                              ( List.map (String.split ks ~on:',') ~f:Z.of_string,
                                Z.of_string b )
                          | None -> failwith "bad row"))
          in
          (* SIGN_CELLS_REPLAY_WAYS=off or =prune asks one way only, so that
             each way can be timed in a process of its own (the feasibility
             answers are kept across calls, so the second way asked in one
             process reuses the first's) *)
          let only = Sys.getenv "SIGN_CELLS_REPLAY_WAYS" in
          let ways =
            List.map [ false; true ] ~f:(fun prune ->
                if
                  (match only with
                  | Some "off" -> prune
                  | Some "prune" -> not prune
                  | _ -> false)
                then (None, 0.)
                else
                timed (fun () ->
                    R.sign_cell_ranking ~timeout_ms:1000 ~rational:true
                      ~direct_points:true ~prune_empty:prune ~n ~is_int regions))
          in
          List.iteri ways ~f:(fun k (_, t) -> tot.(k) <- tot.(k) +. t);
          let found (r, _) = Option.is_some r in
          if Option.is_none (Sys.getenv "SIGN_CELLS_REPLAY_WAYS") then
            check
              (sprintf "set %d: the switch finds a ranking whenever without" li)
              ((not (found (List.hd_exn ways))) || found (List.nth_exn ways 1));
          printf "set %d (%d regions): off %.2f s %s; prune %.2f s %s\n%!" li
            (List.length regions)
            (snd (List.hd_exn ways))
            (if found (List.hd_exn ways) then "found" else "none")
            (snd (List.nth_exn ways 1))
            (if found (List.nth_exn ways 1) then "found" else "none"));
  printf "replay: %d question sets; off %.2f s, prune %.2f s\n" (List.length lines)
    tot.(0) tot.(1)

let () =
  match Sys.getenv "SIGN_CELLS_REPLAY" with
  | Some file when not (String.is_empty file) ->
      replay file;
      printf "%d ok, %d violations\n" !oks !fails;
      if !fails > 0 then exit 1
  | _ ->
      let st = Random.State.make [| 20261025 |] in
      let is_int _ = true in
      let found_off = ref 0 and found_on = ref 0 and caught = ref 0 in
      (* the fixed case: positions (oy, ox, ry, rx) as in a robot-and-cat
         game; the robot moves one coordinate towards the origin from either
         quadrant, the cat's positions stay *)
      let n = 4 in
      let fixed =
        [
          move ~n ~coord:3 ~dir:(-1) (fun xs ->
              Formula.and_of [ Formula.geq (at xs 3) (i 1); Formula.geq (at xs 2) (i 0) ]);
          move ~n ~coord:2 ~dir:(-1) (fun xs ->
              Formula.and_of [ Formula.geq (at xs 2) (i 1); Formula.geq (at xs 3) (i 0) ]);
          move ~n ~coord:3 ~dir:1 (fun xs ->
              Formula.and_of [ Formula.leq (at xs 3) (i (-1)); Formula.leq (at xs 2) (i 0) ]);
          move ~n ~coord:2 ~dir:1 (fun xs ->
              Formula.and_of [ Formula.leq (at xs 2) (i (-1)); Formula.leq (at xs 3) (i 0) ]);
        ]
      in
      let rows = List.filter_map fixed ~f:(rows_of ~n) in
      let off = R.sign_cell_ranking ~timeout_ms:5000 ~rational:true ~n ~is_int rows in
      let on =
        R.sign_cell_ranking ~timeout_ms:5000 ~rational:true ~prune_empty:true ~n ~is_int rows
      in
      printf "fixed case: off %s, prune %s\n"
        (if Option.is_some off then "found" else "none")
        (if Option.is_some on then "found" else "none");
      check "fixed case: the switch finds a ranking whenever without"
        (Option.is_none off || Option.is_some on);
      Option.iter on ~f:(fun pieces ->
          check "fixed case: the switch's pieces contain every region"
            (contains ~n fixed pieces));
      for trial = 1 to 120 do
        let n = 2 + Random.State.int st 3 in
        let m = 2 + Random.State.int st 6 in
        let regions =
          List.init m ~f:(fun _ ->
              let coord = Random.State.int st (Int.min n 2) in
              let towards = Random.State.int st 6 > 0 in
              let side = Random.State.bool st in
              let step = 1 + Random.State.int st 2 in
              let c = Random.State.int st 3 - 1 in
              let other = (coord + 1) % n in
              let oc = Random.State.int st 3 - 1 in
              (* every random choice drawn here, once: the guard is rebuilt
                 at each use over fresh variables *)
              let other_guard = Random.State.int st 3 = 0 in
              let other_up = Random.State.bool st in
              let guard xs =
                Formula.and_of
                  ((if side then Formula.geq (at xs coord) (i (c + step))
                    else Formula.leq (at xs coord) (i (c - step)))
                  :: (if other_guard then
                        [ (if other_up then Formula.geq (at xs other) (i oc)
                           else Formula.leq (at xs other) (i oc)) ]
                      else []))
              in
              let dir = if Bool.equal side towards then -step else step in
              move ~n ~coord ~dir guard)
        in
        let rows = List.filter_map regions ~f:(rows_of ~n) in
        if List.length rows = List.length regions then (
          let tag = sprintf "trial %d (n=%d, %d regions)" trial n m in
          let off = R.sign_cell_ranking ~timeout_ms:5000 ~rational:true ~n ~is_int rows in
          let on =
            R.sign_cell_ranking ~timeout_ms:5000 ~rational:true ~prune_empty:true ~n
              ~is_int rows
          in
          if Option.is_some off then incr found_off;
          Option.iter off ~f:(fun pieces ->
              if not (contains ~n regions pieces) then
                printf "note %s: the pieces found without the switch miss a region\n" tag);
          if Option.is_some on then incr found_on;
          check (tag ^ ": the switch finds a ranking whenever without")
            (Option.is_none off || Option.is_some on);
          Option.iter on ~f:(fun pieces ->
              check (tag ^ ": the switch's pieces contain every region")
                (contains ~n regions pieces));
          match
            R.sign_cell_ranking ~timeout_ms:5000 ~rational:true ~prune_empty:true
              ~prune_mutant:true ~n ~is_int rows
          with
          | Some pieces when not (contains ~n regions pieces) -> incr caught
          | _ -> ())
      done;
      check (sprintf "the mutant is caught (%d)" !caught) (!caught > 0);
      printf "random sets: ranking found off %d, prune %d; mutant caught %d\n" !found_off
        !found_on !caught;
      printf "%d ok, %d violations\n" !oks !fails;
      if !fails > 0 then exit 1
