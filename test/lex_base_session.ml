(* Does [RankingCheck.lex_ranking ~base_session] (MuStrat's
   [chain_pair_lex_candidate_base_session]: each level's common part asserted
   once in a solver of its own, each question adding its strict conditions in
   a scope) rank the same regions as the construction without it, with
   components that satisfy what was asked?

   On random sets of regions between two states -- integer points, and
   regions given by linear constraints (a position that decreases by a
   constant or halves, others moving freely or by a constant, some not
   decreasing at all), over integer and over real states -- each
   construction (the unit-coefficient integer form, the unbounded integer
   form, the unbounded rational form, the integral rational form at
   coefficient bound 2), with and without direct points, is asked with and
   without the switch:
   - with the switch it finds a ranking exactly when without, with the same
     number of components (the questions are the same conjunctions, so each
     level ranks the same regions, up to a question undecided within its
     budget);
   - every component list returned with the switch satisfies, on every
     region, the conditions it was asked for, proved valid by Z3: some
     component [f_i] has [f_i(x) >= 0] and [f_i(x) >= f_i(y) + 1] there and
     every earlier component [f_l] has [f_l(x) >= f_l(y)];
   - a coefficient bound asked for holds of the components returned;
   - the session asks some question (otherwise the comparison says nothing);
   - a mutant whose session leaves the base out is caught: some of its
     component lists miss a condition.

   With LEX_SESSION_REPLAY=<file> it instead replays the question sets a run
   dumped under COAR_DUMP_LEX_RANKING with and without the switch, printing
   per set each way's time and component count, and checks that the two find
   the same component count.

   No benchmark states this: the regions are what a play's refinement
   reads.

   Then [RankingCheck.multi_location_llrf] (the parity template's
   lexicographic ranking test), whose rounds ask their questions against the
   round's base in a session: on random transitions between one to three
   locations, built from the same regions, it gives the same verdict --
   [`Exists k] with the same [k], or [`None_exists m] with the same [m] --
   with the session and with every question asked on its own, and the
   session answers some question. *)

open Core
open Common.Ext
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

let var (v, s) = Term.mk_var v s

let num s k =
  if Term.is_real_sort s then T_real.mk_real (Q.of_int k) else T_int.mk_int (Z.of_int k)

let num_z s z =
  if Term.is_real_sort s then T_real.mk_real (Q.of_bigint z) else T_int.mk_int z

let add s a b = if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b
let sub s a b = if Term.is_real_sort s then T_real.mk_rsub a b else T_int.mk_sub a b

let mul s k t =
  if Term.is_real_sort s then T_real.mk_rmul (num_z s k) t else T_int.mk_mul (num_z s k) t

let names s pre k = List.init k ~f:(fun j -> (Ident.Tvar (sprintf "%s%d" pre (j + 1)), s))

(* [f(ts)] for the component [(cs, c0)] *)
let apply s (cs, c0) ts =
  List.fold2_exn cs ts ~init:(num_z s c0) ~f:(fun acc c t -> add s acc (mul s c (var t)))

let valid phi =
  match Z3Smt.Z3interface.check_valid ~id:None (get_fenv ()) phi with
  | `Valid -> true
  | _ -> false

(* whether [fs] satisfies, on [region], the conditions [lex_ranking] asks:
   some component ranks the region and every earlier one does not increase *)
let satisfies s xs ys fs region =
  List.existsi fs ~f:(fun i fi ->
      let fx = apply s fi xs and fy = apply s fi ys in
      valid
        (Formula.mk_imply region
           (Formula.and_of
              (Formula.geq fx (num s 0)
              :: Formula.geq (sub s fx fy) (num s 1)
              :: List.map (List.take fs i) ~f:(fun fl ->
                     Formula.geq (apply s fl xs) (apply s fl ys))))))

(* a random region over [n] positions *)
let region st s xs ys =
  let n = List.length xs in
  let x j = var (List.nth_exn xs j) and y j = var (List.nth_exn ys j) in
  let rnd k = Random.State.int st k in
  match rnd 4 with
  | 0 ->
      (* an integer point *)
      Formula.and_of
        (List.map (xs @ ys) ~f:(fun v -> Formula.eq (var v) (num s (rnd 9 - 4))))
  | _ ->
      let p = rnd n in
      let lo = rnd 5 - 2 in
      let main =
        match rnd 4 with
        | 0 ->
            (* y_p <= x_p - d *)
            [ Formula.geq (x p) (num s lo); Formula.leq (y p) (sub s (x p) (num s (1 + rnd 3))) ]
        | 1 ->
            (* halving: 2 y_p <= x_p, x_p >= 1 *)
            [ Formula.geq (x p) (num s (1 + rnd 3)); Formula.leq (mul s (Z.of_int 2) (y p)) (x p) ]
        | 2 ->
            (* y_p = x_p - 1 guarded by a combination with another position *)
            let q = rnd n in
            [
              Formula.geq (add s (x p) (x q)) (num s lo);
              Formula.eq (y p) (sub s (x p) (num s 1));
            ]
        | _ ->
            (* not decreasing: no ranking for this region *)
            [ Formula.geq (x p) (num s lo); Formula.eq (y p) (add s (x p) (num s (rnd 2))) ]
      in
      let others =
        List.concat
          (List.init n ~f:(fun j ->
               if j = p then []
               else
                 match rnd 3 with
                 | 0 -> []
                 | 1 -> [ Formula.eq (y j) (add s (x j) (num s (rnd 5 - 2))) ]
                 | _ -> [ Formula.leq (y j) (mul s (Z.of_int (1 + rnd 3)) (x j)) ]))
      in
      Formula.and_of (main @ others)


let construction ?(session = false) ?(drop_base = false) form ~direct_points ~n rows =
  let b = session and d = drop_base in
  match form with
  | `Unit ->
      R.lex_ranking ~timeout_ms:5000 ~direct_points ~base_session:b ~session_drop_base:d
        ~coef_bound:Z.one ~depth:3 ~n rows
  | `Int ->
      R.lex_ranking ~timeout_ms:5000 ~direct_points ~base_session:b ~session_drop_base:d
        ~depth:3 ~n rows
  | `Rat ->
      R.lex_ranking ~timeout_ms:5000 ~rational:true ~direct_points ~base_session:b
        ~session_drop_base:d ~depth:3 ~n rows
  | `Integral2 ->
      R.lex_ranking ~timeout_ms:5000 ~rational:true ~integral:true
        ~coef_bound:(Z.of_int 2) ~direct_points ~base_session:b ~session_drop_base:d
        ~depth:3 ~n rows

let bound_of = function `Unit -> Some Z.one | `Integral2 -> Some (Z.of_int 2) | _ -> None
let str_of_form = function
  | `Unit -> "unit" | `Int -> "int" | `Rat -> "rational" | `Integral2 -> "integral-2"

(* the dump's line: [n depth bound direct | region ; region ...], a region
   being its rows [k1,k2,..:b] separated by spaces *)
let parse_line line =
  match String.lsplit2 line ~on:'|' with
  | None -> None
  | Some (hd, tl) -> (
      match String.split (String.strip hd) ~on:' ' with
      | [ n; depth; bound; direct ] ->
          let region str =
            List.filter_map (String.split (String.strip str) ~on:' ') ~f:(fun row ->
                match String.lsplit2 row ~on:':' with
                | Some (ks, b) ->
                    Some (List.map (String.split ks ~on:',') ~f:Z.of_string, Z.of_string b)
                | None -> None)
          in
          let regions =
            List.filter_map (String.split tl ~on:';') ~f:(fun r ->
                match region r with [] -> None | rows -> Some rows)
          in
          Some
            ( Int.of_string n,
              Int.of_string depth,
              (if String.equal bound "-" then None else Some (Z.of_string bound)),
              Bool.of_string direct,
              regions )
      | _ -> None)

let replay file =
  let lines = In_channel.read_lines file in
  let tot = Array.create ~len:2 0. in
  let now () = Common.PhaseTime.now () in
  List.iteri lines ~f:(fun k line ->
      match parse_line line with
      | None -> ()
      | Some (n, depth, coef_bound, direct_points, regions) ->
          let ask ~session =
            let t = now () in
            (* the question sets as the candidate asks them: unbounded ones
               over the rationals, the unit-bound one as an integer program *)
            let r =
              match coef_bound with
              | None ->
                  R.lex_ranking ~rational:true ~direct_points ~base_session:session ~depth ~n
                    regions
              | Some b ->
                  R.lex_ranking ~coef_bound:b ~direct_points ~base_session:session ~depth ~n
                    regions
            in
            (Option.map r ~f:List.length, now () -. t)
          in
          let ways =
            [ ask ~session:false; ask ~session:true ]
          in
          List.iteri ways ~f:(fun i (_, t) -> tot.(i) <- tot.(i) +. t);
          let str = function None -> "none" | Some d -> sprintf "%d comp" d in
          let c0 = fst (List.hd_exn ways) in
          List.iteri ways ~f:(fun i (c, _) ->
              check (sprintf "set %d way %d: the same component count" k i)
                (Stdlib.( = ) c c0));
          printf "set %d: n %d, %d regions, bound %s: %s\n%!" k n (List.length regions)
            (match coef_bound with None -> "-" | Some b -> Z.to_string b)
            (String.concat ~sep:"; "
               (List.map2_exn [ "off"; "session" ] ways ~f:(fun w (c, t) ->
                    sprintf "%s %.2f s %s" w t (str c)))));
  printf "replay: %d question sets; off %.2f s, session %.2f s\n" (List.length lines)
    tot.(0) tot.(1)

let () =
  match Sys.getenv "LEX_SESSION_REPLAY" with
  | Some file when not (String.is_empty file) ->
      replay file;
      printf "%d ok, %d violations\n" !oks !fails;
      if !fails > 0 then exit 1
  | _ ->
  let st = Random.State.make [| 20261024 |] in
  let caught = ref 0 in
  let found = ref 0 and none = ref 0 in
  for trial = 1 to 60 do
    let s = if trial % 4 = 0 then T_real.SReal else T_int.SInt in
    let n = 1 + Random.State.int st 3 in
    let xs = names s "lx" n and ys = names s "ly" n in
    let m = 2 + Random.State.int st 6 in
    let regions = List.init m ~f:(fun _ -> region st s xs ys) in
    let read =
      List.filter_map regions ~f:(fun phi ->
          Option.map (R.region_rows xs ys phi) ~f:(fun rows -> (phi, rows)))
    in
    let rows = List.map read ~f:snd in
    let sat fs = List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi) in
    if not (List.is_empty rows) then
      List.iter [ `Unit; `Int; `Rat; `Integral2 ] ~f:(fun form ->
          List.iter [ false; true ] ~f:(fun direct_points ->
              let tag =
                sprintf "trial %d (n=%d, %d region(s), %s, %s, direct=%b)" trial n
                  (List.length rows)
                  (if Term.is_real_sort s then "real" else "int")
                  (str_of_form form) direct_points
              in
              let off = construction form ~direct_points ~n rows in
              let on = construction ~session:true form ~direct_points ~n rows in
              (match on with Some _ -> incr found | None -> incr none);
              check (tag ^ ": a ranking with the switch exactly when without")
                (Bool.equal (Option.is_some off) (Option.is_some on));
              check (tag ^ ": the same number of components")
                (Stdlib.( = ) (Option.map off ~f:List.length) (Option.map on ~f:List.length));
              Option.iter on ~f:(fun fs ->
                  check (tag ^ ": the components satisfy every region's conditions") (sat fs);
                  Option.iter (bound_of form) ~f:(fun b ->
                      check (tag ^ ": the coefficient bound holds")
                        (List.for_all fs ~f:(fun (cs, _) ->
                             List.for_all cs ~f:(fun c -> Z.leq (Z.abs c) b)))));
              match construction ~session:true ~drop_base:true form ~direct_points ~n rows with
              | Some fs when not (sat fs) -> incr caught
              | _ -> ()))
  done;
  (* the multi-location test with and without its per-round session *)
  let verdicts = Hashtbl.Poly.create () in
  for trial = 1 to 60 do
    let s = if trial % 4 = 0 then T_real.SReal else T_int.SInt in
    let n = 1 + Random.State.int st 2 in
    let locs = 1 + Random.State.int st 3 in
    let xs = names s "mx" n and ys = names s "my" n in
    let transitions =
      List.init (1 + Random.State.int st 5) ~f:(fun _ ->
          let src = Random.State.int st locs and dst = Random.State.int st locs in
          let regions =
            List.init (1 + Random.State.int st 3) ~f:(fun _ -> region st s xs ys)
            |> List.filter_map ~f:(fun phi -> R.region_rows_over (xs @ ys) phi)
          in
          (src, dst, Random.State.int st 4 > 0, regions))
    in
    let dims _ = n in
    let str = function
      | `Exists k -> sprintf "exists %d" k
      | `None_exists m -> sprintf "none %d" m
      | `Undecided r -> "undecided " ^ r
    in
    let off = R.multi_location_llrf ~session:false ~dims transitions in
    let on = R.multi_location_llrf ~session:true ~dims transitions in
    Hashtbl.Poly.incr verdicts (String.prefix (str on) 4);
    check
      (sprintf "multi-location trial %d (%d locations, %d transitions): %s with the \
                session, %s without" trial locs (List.length transitions) (str on) (str off))
      (Stdlib.( = ) (str on) (str off))
  done;
  check
    (sprintf "the multi-location session answered some question (%d)"
       (Atomic.get R.multi_location_session_asks))
    (Atomic.get R.multi_location_session_asks > 0);
  printf "multi-location verdicts: %s; session questions %d\n"
    (String.concat ~sep:", "
       (List.map (Hashtbl.Poly.to_alist verdicts) ~f:(fun (k, v) -> sprintf "%s %d" k v)))
    (Atomic.get R.multi_location_session_asks);
  check
    (sprintf "the session asked some question (%d)" (Atomic.get R.session_asks))
    (Atomic.get R.session_asks > 0);
  check (sprintf "the mutant without the base is caught (%d)" !caught) (!caught > 0);
  printf "constructions with the switch: ranking %d, none %d; session questions %d; mutant caught %d\n"
    !found !none (Atomic.get R.session_asks) !caught;
  let concurrent_increments counter =
    let before = Atomic.get counter in
    let workers =
      List.init 4 ~f:(fun _ ->
          Domain.spawn (fun () ->
              for _ = 1 to 5_000 do
                Atomic.incr counter
              done))
    in
    List.iter workers ~f:Domain.join;
    Atomic.get counter - before
  in
  check "lexicographic session count keeps 20,000 concurrent increments"
    (concurrent_increments R.session_asks = 20_000);
  check "multi-location session count keeps 20,000 concurrent increments"
    (concurrent_increments R.multi_location_session_asks = 20_000);
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
