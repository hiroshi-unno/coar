(* Where the time of a small linear feasibility question goes.

   [RankingCheck.sign_cell_ranking] asks, per region and cell, whether a
   conjunction of rows [k . z <= b] over real unknowns has a point, one
   [Z3interface.check_sat] each.  This executable replays the question sets a
   run dumped under COAR_DUMP_SIGN_CELLS=<file> (Z3_SETUP_REPLAY=<file>), with
   the phase account on, so the report printed at exit splits the replay's
   time by phase (context creation, conversion, the check itself); it then
   takes every distinct question the replay sent to Z3 (the feasibility memo
   holds each decided one) and asks each again in six ways:
   - [entry]: the formula built as [sign_cell_ranking] builds it, asked through
     [Z3interface.check_sat], the way the replay asked it;
   - [entry-words-full] and [entry-words-skip]: [entry] with the word
     rewrites on, as in a solver run, run on every question or skipped for a
     question with no word;
   - [fresh]: the rows written directly as Z3 terms in a context made for the
     question (context, solver, terms, check);
   - [shared]: the same in one context for all questions, a solver made per
     question;
   - [scoped]: one context and one solver, each question asked between a
     [push] and a [pop], its constants named afresh.
   It prints each way's mean milliseconds per question (wall and processor) and checks that every
   way that decides a question decides it the same way as [entry]
   ([unknown] is never counted as a disagreement, only reported).

   Without Z3_SETUP_REPLAY it asks [Z3_SETUP_RANDOM] (default 200) random
   small row systems (seeded, so the run repeats) in the four ways and checks
   the same agreement; that is the property test, no dump needed. *)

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

let now () = Time_float.now ()
let since t0 = Time_float.Span.to_sec (Time_float.diff (now ()) t0)

(* this process's processor time (user and system, every thread), which a
   loaded machine inflates far less than wall time *)
let cpu () =
  let t = Core_unix.times () in
  t.tms_utime +. t.tms_stime

let parse_line line =
  match String.lsplit2 line ~on:'|' with
  | None -> None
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
      Some (n, is_int, regions)

let width rows =
  List.fold rows ~init:0 ~f:(fun w (ks, _) -> max w (List.length ks))

(* the question as [sign_cell_ranking]'s [feasible] writes it *)
let entry rows =
  Common.PhaseTime.with_phase "entry" @@ fun () ->
  let zs =
    List.init (width rows) ~f:(fun _ ->
        Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RF_") ()) T_real.SReal)
  in
  let phi =
    Common.PhaseTime.with_phase "build" @@ fun () ->
    Formula.and_of
      (List.map rows ~f:(fun (ks, b) ->
           Formula.leq
             (T_real.mk_rsum (T_real.rzero ())
                (List.map2_exn ks
                   (List.take zs (List.length ks))
                   ~f:(fun k z ->
                     T_real.mk_rmul (T_real.mk_real (Q.of_bigint k)) z)))
             (T_real.mk_real (Q.of_bigint b))))
  in
  match
    Common.PhaseTime.with_phase "call" @@ fun () ->
    (* only satisfiability is read, as in [sign_cell_ranking] *)
    Z3Smt.Z3interface.with_model_unread @@ fun () ->
    Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~id:None (get_fenv ())
      [ phi ]
  with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Unknown

(* the rows as Z3 terms over constants [prefix_j] in [ctx] *)
let assert_rows ctx solver ~prefix rows =
  let zs =
    Array.init (width rows) ~f:(fun j ->
        Z3.Arithmetic.Real.mk_const_s ctx (sprintf "%s_%d" prefix j))
  in
  let num z = Z3.Arithmetic.Real.mk_numeral_s ctx (Z.to_string z) in
  Z3.Solver.add solver
    (List.map rows ~f:(fun (ks, b) ->
         let terms =
           List.filter_mapi ks ~f:(fun j k ->
               if Z.equal k Z.zero then None
               else Some (Z3.Arithmetic.mk_mul ctx [ num k; zs.(j) ]))
         in
         let lhs =
           match terms with
           | [] -> num Z.zero
           | [ t ] -> t
           | ts -> Z3.Arithmetic.mk_add ctx ts
         in
         Z3.Arithmetic.mk_le ctx lhs (num b)))

let read = function
  | Z3.Solver.SATISFIABLE -> `Sat
  | Z3.Solver.UNSATISFIABLE -> `Unsat
  | Z3.Solver.UNKNOWN -> `Unknown

let params ctx =
  let p = Z3.Params.mk_params ctx in
  Z3.Params.add_int p (Z3.Symbol.mk_string ctx "timeout") 1000;
  p

let fresh rows =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.set_parameters s (params ctx);
  assert_rows ctx s ~prefix:"z" rows;
  read (Z3.Solver.check s [])

let shared_ctx = lazy (Z3.mk_context [ ("model", "true") ])

let shared rows =
  let ctx = Lazy.force shared_ctx in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.set_parameters s (params ctx);
  assert_rows ctx s ~prefix:"z" rows;
  read (Z3.Solver.check s [])

let scoped_state =
  lazy
    (let ctx = Z3.mk_context [ ("model", "true") ] in
     let s = Z3.Solver.mk_solver ctx None in
     Z3.Solver.set_parameters s (params ctx);
     (ctx, s, ref 0))

let scoped rows =
  let ctx, s, k = Lazy.force scoped_state in
  incr k;
  Z3.Solver.push s;
  Fun.protect
    ~finally:(fun () -> Z3.Solver.pop s 1)
    (fun () ->
      assert_rows ctx s ~prefix:(sprintf "q%d" !k) rows;
      read (Z3.Solver.check s []))

let str = function `Sat -> "sat" | `Unsat -> "unsat" | `Unknown -> "unknown"

(* [entry] with the word rewrites on, as every solver run has them
   ([set_int_to_bv_range]), the rewrites run on every question ([skip]
   false) or answered at once for a question with no word *)
let entry_words ~skip rows =
  Z3Smt.Z3interface.set_int_to_bv_range true;
  Z3Smt.Z3interface.set_int_to_bv_skip_wordless skip;
  Fun.protect
    ~finally:(fun () ->
      Z3Smt.Z3interface.set_int_to_bv_range false;
      Z3Smt.Z3interface.set_int_to_bv_skip_wordless true)
    (fun () -> entry rows)

(* [entry] with the Z3 boundary's exact speedups (the conversion memo, the
   empty-environment skip of the finite expansion, the model left unread, the
   parameter sets kept) off, for a before/after in
   one process; [entry-again] is [entry] once more after it *)
let entry_fast_off rows =
  Z3Smt.Z3interface.set_conversion_memo false;
  Z3Smt.Z3interface.set_finite_expansion_skip_empty false;
  Z3Smt.Z3interface.set_model_unread false;
  Z3Smt.Z3interface.set_params_memo false;
  Fun.protect
    ~finally:(fun () ->
      Z3Smt.Z3interface.set_conversion_memo true;
      Z3Smt.Z3interface.set_finite_expansion_skip_empty true;
      Z3Smt.Z3interface.set_model_unread true;
      Z3Smt.Z3interface.set_params_memo true)
    (fun () -> entry rows)

let ways =
  [
    ("entry", entry);
    ("entry-fast-off", entry_fast_off);
    ("entry-again", entry);
    ("entry-words-full", entry_words ~skip:false);
    ("entry-words-skip", entry_words ~skip:true);
    ("fresh", fresh);
    ("shared", shared);
    ("scoped", scoped);
  ]

(* Z3_SETUP_AB=<rounds>: [entry] and [entry-fast-off] interleaved question by
   question (the order alternating), [rounds] times over the questions, so
   load and the pooled context's age fall on both alike; prints each one's
   processor milliseconds per question and checks they agree *)
let ab label qs =
  match Sys.getenv "Z3_SETUP_AB" with
  | None -> ()
  | Some r ->
      let t = Array.create ~len:2 0. in
      let n = ref 0 in
      for round = 1 to Int.of_string r do
        List.iteri qs ~f:(fun qi rows ->
            let time f =
              let c0 = cpu () in
              let a = f rows in
              (a, cpu () -. c0)
            in
            let (a_on, t_on), (a_off, t_off) =
              if (qi + round) % 2 = 0 then
                let x = time entry in
                (x, time entry_fast_off)
              else
                let y = time entry_fast_off in
                (time entry, y)
            in
            t.(0) <- t.(0) +. t_on;
            t.(1) <- t.(1) +. t_off;
            incr n;
            match (a_on, a_off) with
            | `Unknown, _ | _, `Unknown -> ()
            | _ -> check (sprintf "%s ab question %d" label qi) (Poly.equal a_on a_off))
      done;
      let each x = 1000. *. x /. Float.of_int (max 1 !n) in
      printf "%s ab: %d asks each; cpu on %.3f ms, off %.3f ms per question\n%!" label !n
        (each t.(0)) (each t.(1))

(* asks every question each way (each way over all questions in turn, so a
   way's time is not interleaved with another's), prints the means, checks
   agreement with [entry] *)
let compare_ways label qs =
  let nq = List.length qs in
  let answers =
    List.map ways ~f:(fun (name, f) ->
        let t0 = now () and c0 = cpu () in
        let a = List.map qs ~f in
        let secs = since t0 and csecs = cpu () -. c0 in
        let each x = if nq = 0 then 0. else 1000. *. x /. Float.of_int nq in
        printf
          "%s %s: %d questions, wall %.2f s (%.2f ms each), cpu %.2f s (%.2f \
           ms each)\n\
           %!"
          label name nq secs (each secs) csecs (each csecs);
        (name, a))
  in
  let base = List.Assoc.find_exn answers ~equal:String.equal "entry" in
  List.iter answers ~f:(fun (name, a) ->
      let unknowns = ref 0 in
      List.iteri (List.zip_exn base a) ~f:(fun qi (x, y) ->
          match (x, y) with
          | `Unknown, _ | _, `Unknown -> incr unknowns
          | _ ->
              check
                (sprintf "%s question %d: %s answers %s, entry %s" label qi name
                   (str y) (str x))
                (Poly.equal x y));
      if !unknowns > 0 then printf "%s %s: %d undecided\n" label name !unknowns)

(* Z3_SETUP_WARM=<k>: [k] random questions of up to 40 columns asked through
   the entry point before the replay, so the pooled context the replay asks
   in has served many earlier questions, as in a solver run *)
let warm () =
  match Sys.getenv "Z3_SETUP_WARM" with
  | None -> ()
  | Some k ->
      let st = Random.State.make [| 7 |] in
      let t0 = now () in
      for _ = 1 to Int.of_string k do
        let w = 2 + Random.State.int st 38 and m = 1 + Random.State.int st 30 in
        ignore
          (entry
             (List.init m ~f:(fun _ ->
                  ( List.init w ~f:(fun _ ->
                        Z.of_int (Random.State.int st 9 - 4)),
                    Z.of_int (Random.State.int st 21 - 10) ))))
      done;
      printf "warm: %s questions, wall %.2f s\n%!" k (since t0)

let replay file =
  warm ();
  let sets =
    In_channel.read_lines file
    |> List.filter ~f:(fun l -> not (String.is_empty l))
    |> List.filter_map ~f:parse_line
  in
  Common.PhaseTime.enable ();
  let t0 = now () and c0 = cpu () in
  List.iter sets ~f:(fun (n, is_int, regions) ->
      ignore
        (R.sign_cell_ranking ~timeout_ms:1000 ~rational:true ~direct_points:true
           ~n ~is_int regions));
  let qs = Hashtbl.keys (Stdlib.Domain.DLS.get R.sign_feasible_memo_key) in
  printf
    "replay: %d question sets, wall %.2f s, cpu %.2f s, %d distinct questions \
     decided by Z3\n\
     %!"
    (List.length sets) (since t0)
    (cpu () -. c0)
    (List.length qs);
  ab "dump" qs;
  if Option.is_none (Sys.getenv "Z3_SETUP_AB") then compare_ways "dump" qs

(* a random system of [m] rows over [w] columns, coefficients in [-2, 2] and
   bounds in [-3, 3], about half of them infeasible *)
let random_rows st =
  let w = 2 + Random.State.int st 6 and m = 1 + Random.State.int st 8 in
  List.init m ~f:(fun _ ->
      ( List.init w ~f:(fun _ -> Z.of_int (Random.State.int st 5 - 2)),
        Z.of_int (Random.State.int st 7 - 3) ))

let random () =
  let k =
    match Sys.getenv "Z3_SETUP_RANDOM" with
    | Some s -> Int.of_string s
    | None -> 200
  in
  let st = Random.State.make [| 20261025 |] in
  let qs = List.init k ~f:(fun _ -> random_rows st) in
  (* a row [0 <= -1] makes every system infeasible: a few such, so both
     answers are exercised whatever the draw *)
  let qs =
    ([ Z.zero; Z.one ], Z.minus_one) :: List.hd_exn qs |> fun r -> r :: qs
  in
  compare_ways "random" qs;
  (* the mutant: a way that drops the last row must disagree somewhere *)
  let drop rows = scoped (List.take rows (max 0 (List.length rows - 1))) in
  let disagree =
    List.count qs ~f:(fun rows ->
        match (entry rows, drop rows) with
        | `Unknown, _ | _, `Unknown -> false
        | x, y -> not (Poly.equal x y))
  in
  check "mutant (last row dropped) is caught" (disagree > 0);
  printf "mutant disagreements: %d of %d\n" disagree (List.length qs)

(* Z3_SETUP_BALLAST_MB=<m>: about [m] MB of live, pointer-rich OCaml data
   held for the whole run, so that the questions are asked beside a heap of
   the size a solver run has (the major collector's work per allocated word
   grows with the live heap it has to mark) *)
let ballast =
  match Sys.getenv "Z3_SETUP_BALLAST_MB" with
  | Some m ->
      let cells = Int.of_string m * 1024 * 1024 / 24 in
      let rec build k acc =
        if k = 0 then acc else build (k - 1) (ref k :: acc)
      in
      Some (build cells [])
  | None -> None

let () =
  (match Sys.getenv "Z3_SETUP_REPLAY" with
  | Some file when not (String.is_empty file) -> replay file
  | _ -> random ());
  printf "%d ok, %d violations (ballast %d cells)\n" !oks !fails
    (match ballast with Some l -> List.length l | None -> 0);
  if !fails > 0 then exit 1
