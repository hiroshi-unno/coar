(* Resource-count budgets beside the wall clock, held to what makes them worth
   having: a question stopped by Z3's resource limit ([rlimit]) is stopped at
   the same count however slowly the host runs it, and with the limits unset
   nothing changes.

   Three parts.
   - Native checks ([Z3interface.with_rlimit]): an unsatisfiable pigeonhole
     query that needs far more work than the limit is asked under a limit of N
     units and a wall budget of a minute, once on a quiet process and once with
     busy-looping neighbour domains slowing the host; both times it must come
     back [`Timeout] (the limit is read as running out of budget) with a count
     advance in [N, 1.25 N], so the stop is the count and not the clock.  With
     no limit the same pooled instance then decides an easier query exactly as
     before (the limit is reset after each check), and a limit of [None] asks
     what a plain call asks.
   - The sequence-axiom fallback ([Z3interface.with_seq_axiom_rlimit]): a law
     the fallback proves with no limit is not proved under a limit of half the
     units its proof took, its logged count within [limit, 1.25 limit] with
     and without the neighbours; with the limit unset it is proved again.
   - The ladder's per-stage lookup ([Coordinator.LadderStageRlimit.find]): a
     named stage gets its own limit, any other stage the ladder-wide one, and
     an empty list gives the ladder-wide one everywhere.
   - The ladder's per-question choice of its fallback pair
     ([Coordinator.LadderSeqAxiomRlimit.around_question], [for_fallback]):
     unchanged with both refinements off, only after a refusal with
     [refused_only], a count of [k] units per node with [per_node], given only
     at or above the pair's units; on the law, a scaled count below the
     proof's units stops the fallback at that count, one above it proves the
     law, and a question below the floor gets the process-wide budget.

   The counts are read from the solver interface's own diagnostic
   ([COAR_Z3_RLIMIT_LOG], set by this test to a file of its own).

   Build and run with
     dune build --root . test/rlimit_budgets.exe
     ./_build/default/test/rlimit_budgets.exe
   Expected output: per-part lines and "N ok, 0 failures"; exit status 1 on a
   failure. *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

(* [Z3interface] reads [COAR_Z3_RLIMIT_LOG] when the library is initialised,
   before this module runs, so setting it here would come too late: without
   it, the test sets it and runs itself again *)
let log_file =
  match Sys.getenv "COAR_Z3_RLIMIT_LOG" with
  | Some f -> f
  | None ->
      let f = Filename_unix.temp_file "rlimit_budgets" ".tsv" in
      Core_unix.putenv ~key:"COAR_Z3_RLIMIT_LOG" ~data:f;
      never_returns
        (Core_unix.exec ~prog:(Sys.get_argv ()).(0)
           ~argv:(Array.to_list (Sys.get_argv ()))
           ~use_path:true ())
let ok = ref 0
let bad = ref 0

let check what b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILURE: %s\n%!" what)

(* the CHECK lines logged under [label] since the file was last truncated:
   (units, seconds, outcome) *)
let checks_of label =
  In_channel.read_lines log_file
  |> List.filter_map ~f:(fun line ->
         match String.split line ~on:'\t' with
         | "CHECK" :: _pid :: l :: units :: secs :: outcome :: _
           when String.equal l label ->
             Some (Float.of_string units, Float.of_string secs, outcome)
         | _ -> None)

let truncate_log () = Out_channel.write_all log_file ~data:""

(* [n] busy-looping domains for the duration of [f]: a slowed-down host *)
let with_neighbours n f =
  let stop = Atomic.make false in
  let spin () =
    let x = ref 0 in
    while not (Atomic.get stop) do
      x := (!x * 31) + 7
    done;
    ignore !x
  in
  let ds = List.init n ~f:(fun _ -> Stdlib.Domain.spawn spin) in
  Exn.protect ~f ~finally:(fun () ->
      Atomic.set stop true;
      List.iter ds ~f:Stdlib.Domain.join)

let pigeonhole pigeons holes =
  let vars =
    List.init pigeons ~f:(fun i ->
        Term.mk_var (Ident.Tvar ("rb_pigeon_" ^ Int.to_string i)) T_int.SInt)
  in
  let bounds =
    List.concat_map vars ~f:(fun x ->
        [
          Formula.leq (T_int.mk_int Z.zero) x;
          Formula.leq x (T_int.mk_int (Z.of_int (holes - 1)));
        ])
  in
  let distinct =
    List.concat_mapi vars ~f:(fun i x ->
        List.filter_mapi vars ~f:(fun j y ->
            if i < j then Some (Formula.mk_neg (Formula.eq x y)) else None))
  in
  bounds @ distinct

let verdict = function
  | `Unsat -> "unsat"
  | `Sat _ -> "sat"
  | `Timeout -> "timeout"
  | `Unknown r -> "unknown:" ^ r

let id = Some 81300

let native () =
  let hard = pigeonhole 10 9 in
  let limit = 300_000 in
  let ask label =
    truncate_log ();
    let r =
      Z3i.with_rlimit ~label (Some limit) (fun () ->
          Z3i.check_sat ~id ~timeout:(Some 60_000) Map.Poly.empty hard)
    in
    let units, secs =
      match checks_of label with
      | [ (u, s, _) ] -> (u, s)
      | l -> (Float.nan, Float.of_int (List.length l))
    in
    printf "native %s: %s after %.0f units, %.3f s (limit %d)\n%!" label
      (verdict r) units secs limit;
    check (label ^ ": stopped as a timeout")
      (String.equal (verdict r) "timeout");
    check
      (label ^ ": stopped at the limit's count")
      Float.(units >= of_int limit && units <= 1.25 * of_int limit);
    secs
  in
  let quiet = ask "quiet" in
  let loaded = with_neighbours 3 (fun () -> ask "loaded") in
  printf "native: wall time quiet %.3f s, loaded %.3f s\n%!" quiet loaded;
  (* the limit is reset after the check: the same pooled instance decides an
     easier query without one, as before *)
  let easy = pigeonhole 7 6 in
  let after = Z3i.check_sat ~id ~timeout:(Some 30_000) Map.Poly.empty easy in
  check "no limit after a limited check" (String.equal (verdict after) "unsat");
  (* [None]: what a plain call asks *)
  let plain = Z3i.check_sat ~id ~timeout:(Some 30_000) Map.Poly.empty easy in
  let none =
    Z3i.with_rlimit None (fun () ->
        Z3i.check_sat ~id ~timeout:(Some 30_000) Map.Poly.empty easy)
  in
  check "None asks as a plain call"
    (String.equal (verdict plain) (verdict none)
    && String.equal (verdict none) "unsat")

(* the pointwise law the fallback proves and native sequences do not decide *)
let law () =
  let es = T_int.SInt in
  let sq = T_seq.SSeq es in
  let v n = Term.mk_var (Ident.Tvar n) es in
  let sv n = Term.mk_var (Ident.Tvar n) sq in
  let i n = T_int.mk_int (Z.of_int n) in
  let len = T_seq.mk_len es and nth = T_seq.mk_nth es in
  let cat = T_seq.mk_concat es and unit_ = T_seq.mk_unit es in
  let s = sv "s" and s1 = sv "s1" and x = v "x" and y = v "y" and k = v "k" in
  let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ] in
  let kb = [ (Ident.Tvar "k", es) ] in
  Formula.mk_imply
    (Formula.and_of
       [
         Formula.eq (len s1) (len s);
         Formula.mk_forall kb
           (Formula.mk_imply (range (i 0) k (len s))
              (Formula.leq (nth s1 k) (nth s k)));
         Formula.leq x y;
       ])
    (Formula.mk_forall kb
       (Formula.mk_imply
          (range (i 0) k (T_int.mk_add (len s) (i 1)))
          (Formula.leq (nth (cat s1 (unit_ x)) k) (nth (cat s (unit_ y)) k))))

let fallback () =
  let phi = law () in
  let prove label rlimit =
    truncate_log ();
    let r =
      Z3i.with_rlimit ~label None (fun () ->
          Z3i.with_seq_axiom_rlimit rlimit (fun () ->
              Z3i.prove_valid_by_seq_axioms ~timeout:60_000 ~id:None
                Map.Poly.empty phi))
    in
    let units =
      match checks_of (label ^ ":seqax") with
      | [ (u, _, _) ] -> u
      | _ -> Float.nan
    in
    let proved = match r with Z3i.SeqAxProved -> true | _ -> false in
    printf "fallback %s: %s after %.0f units (limit %s)\n%!" label
      (if proved then "proved" else "not proved")
      units
      (Option.value_map rlimit ~default:"none" ~f:Int.to_string);
    (proved, units)
  in
  let proved0, units0 = prove "free" None in
  check "fallback proves the law with no limit" proved0;
  check "fallback check logged" (not (Float.is_nan units0));
  if Float.(units0 < 200.) then
    printf "fallback: the proof took %.0f units, too few to halve; skipped\n"
      units0
  else
    let limit = Float.to_int (units0 /. 2.) in
    let stopped label =
      let proved, units = prove label (Some limit) in
      check (label ^ ": not proved under half the units") (not proved);
      check
        (label ^ ": stopped at the limit's count")
        Float.(units >= of_int limit && units <= 1.25 * of_int limit)
    in
    stopped "half";
    with_neighbours 3 (fun () -> stopped "half-loaded");
    let proved1, _ = prove "free-again" None in
    check "fallback proves the law again with the limit unset" proved1

let ladder () =
  let find = Coordination.Coordinator.LadderStageRlimit.find in
  let stage_rlimits = [ ("quick", 50_000); ("early-seqinst", 2_000_000) ] in
  check "named stage" (Option.equal Int.equal (find ~stage_rlimits ~default:None "quick") (Some 50_000));
  check "other named stage"
    (Option.equal Int.equal
       (find ~stage_rlimits ~default:(Some 7) "early-seqinst")
       (Some 2_000_000));
  check "unnamed stage, ladder-wide None"
    (Option.is_none (find ~stage_rlimits ~default:None "conj"));
  check "unnamed stage, ladder-wide set"
    (Option.equal Int.equal (find ~stage_rlimits ~default:(Some 7) "conj") (Some 7));
  check "empty list"
    (List.for_all [ "quick"; "conj"; "early-seqinst" ] ~f:(fun p ->
         Option.is_none (find ~stage_rlimits:[] ~default:None p)
         && Option.equal Int.equal (find ~stage_rlimits:[] ~default:(Some 3) p) (Some 3)))

(* the ladder's pair ([Coordinator.LadderSeqAxiomRlimit]): under a
   process-wide budget of 500 ms, the fallback asked through
   [with_seq_axiom_fallback] gets the pair's kill as its budget, proves the
   law under an ample count, is stopped at a count below the proof's, and the
   settings are back as they were afterwards *)
let ladder_fallback () =
  let module L = Coordination.Coordinator.LadderSeqAxiomRlimit in
  Z3i.set_seq_axiom_fallback 500;
  let phi = law () in
  let ask label pair =
    truncate_log ();
    let budget = ref None in
    let r =
      Z3i.with_rlimit ~label None (fun () ->
          L.with_ pair (fun () ->
              budget := Z3i.effective_seq_axiom_fallback_budget ();
              Z3i.with_seq_axiom_fallback ~caller_timeout:(Some 60_000)
                ~id:None Map.Poly.empty phi (`Unknown "undecided")))
    in
    let units =
      match checks_of (label ^ ":seqax") with
      | [ (u, _, _) ] -> u
      | _ -> Float.nan
    in
    let proved = match r with `Valid -> true | _ -> false in
    printf "ladder fallback %s: %s after %.0f units\n%!" label
      (if proved then "proved" else "not proved") units;
    (proved, units, !budget)
  in
  let _, _, b = ask "ladder-none" None in
  check "ladder pair None: the process-wide budget"
    (Option.equal Int.equal b (Some 500));
  let proved, units, b = ask "ladder-ample" (Some (1_000_000_000, 60_000)) in
  check "ladder pair: the kill is the fallback's budget"
    (Option.equal Int.equal b (Some 60_000));
  check "ladder pair: proved under an ample count" proved;
  check "ladder pair: settings restored"
    (Option.equal Int.equal (Z3i.effective_seq_axiom_fallback_budget ())
       (Some 500));
  if proved && Float.(units >= 200.) then (
    let limit = Float.to_int (units /. 2.) in
    let proved, u, _ = ask "ladder-half" (Some (limit, 60_000)) in
    check "ladder pair: not proved under half the units" (not proved);
    check "ladder pair: stopped at the count"
      Float.(u >= of_int limit && u <= 1.25 * of_int limit))

(* the per-question choice of the ladder's pair
   ([Coordinator.LadderSeqAxiomRlimit.around_question] and [for_fallback]):
   with both refinements off the pair reaches every fallback as before; with
   [refused_only] only the fallback of a question the solver was not asked;
   with [per_node = Some k] the count is [k * size], given only where that
   reaches the pair's units, and a smaller question keeps the process-wide
   budget.  Then on the law: the scaled count is what stops the fallback --
   below the proof's units it is not proved and stops at the count, above it
   it is proved -- and a question below the floor gets the process-wide
   budget *)
let ladder_choice () =
  let module L = Coordination.Coordinator.LadderSeqAxiomRlimit in
  let pair = Some (600_000, 1500) in
  let eq = Option.equal (Tuple2.equal ~eq1:Int.equal ~eq2:Int.equal) in
  check "around_question: both off, the pair"
    (eq (L.around_question ~refused_only:false ~per_node:None pair) pair);
  check "around_question: refused_only, nothing"
    (eq (L.around_question ~refused_only:true ~per_node:None pair) None);
  check "around_question: per_node, nothing"
    (eq (L.around_question ~refused_only:false ~per_node:(Some 64) pair) None);
  check "around_question: no pair, nothing"
    (eq (L.around_question ~refused_only:false ~per_node:None None) None);
  let ff ~refused_only ~per_node ~only_attempt ~size p =
    L.for_fallback ~refused_only ~per_node ~only_attempt ~size p
  in
  check "for_fallback: both off, the pair whatever was asked"
    (List.for_all [ true; false ] ~f:(fun only_attempt ->
         eq (ff ~refused_only:false ~per_node:None ~only_attempt ~size:5 pair)
           pair));
  check "for_fallback: no pair, nothing"
    (List.for_all [ true; false ] ~f:(fun refused_only ->
         List.for_all [ None; Some 64 ] ~f:(fun per_node ->
             List.for_all [ true; false ] ~f:(fun only_attempt ->
                 eq
                   (ff ~refused_only ~per_node ~only_attempt ~size:100_000 None)
                   None))));
  check "for_fallback: refused_only, a question the solver was asked"
    (eq (ff ~refused_only:true ~per_node:None ~only_attempt:false ~size:5 pair)
       None);
  check "for_fallback: refused_only, a refused question"
    (eq (ff ~refused_only:true ~per_node:None ~only_attempt:true ~size:5 pair)
       pair);
  check "for_fallback: per_node, a large question gets k * size"
    (eq
       (ff ~refused_only:false ~per_node:(Some 64) ~only_attempt:false
          ~size:22_944 pair)
       (Some (64 * 22_944, 1500)));
  check "for_fallback: per_node, at the floor exactly"
    (eq
       (ff ~refused_only:false ~per_node:(Some 100) ~only_attempt:false
          ~size:6000 pair)
       (Some (600_000, 1500)));
  check "for_fallback: per_node, below the floor the process-wide budget"
    (eq
       (ff ~refused_only:false ~per_node:(Some 64) ~only_attempt:true
          ~size:900 pair)
       None);
  check "for_fallback: both, a large asked question the process-wide budget"
    (eq
       (ff ~refused_only:true ~per_node:(Some 64) ~only_attempt:false
          ~size:22_944 pair)
       None);
  check "for_fallback: both, a large refused question k * size"
    (eq
       (ff ~refused_only:true ~per_node:(Some 64) ~only_attempt:true
          ~size:22_944 pair)
       (Some (64 * 22_944, 1500)));
  (* on the law *)
  Z3i.set_seq_axiom_fallback 500;
  let phi = law () in
  let size = Formula.ast_size phi in
  let ask label p =
    truncate_log ();
    let budget = ref None in
    let r =
      Z3i.with_rlimit ~label None (fun () ->
          L.with_ p (fun () ->
              budget := Z3i.effective_seq_axiom_fallback_budget ();
              Z3i.with_seq_axiom_fallback ~caller_timeout:(Some 60_000)
                ~id:None Map.Poly.empty phi (`Unknown "undecided")))
    in
    let units =
      match checks_of (label ^ ":seqax") with
      | [ (u, _, _) ] -> u
      | _ -> Float.nan
    in
    ((match r with `Valid -> true | _ -> false), units, !budget)
  in
  let proved, units, _ = ask "choice-ample" (Some (1_000_000_000, 60_000)) in
  printf "ladder choice: the law (%d nodes) proved=%b after %.0f units\n%!"
    size proved units;
  check "ladder choice: the law is proved under an ample count" proved;
  if proved && Float.(units >= 200.) then (
    let units = Float.to_int units in
    (* a per-node count of half the proof's units *)
    let k_half = Int.max 1 (units / 2 / size) in
    let p_half =
      ff ~refused_only:false ~per_node:(Some k_half) ~only_attempt:true ~size
        (Some (1, 60_000))
    in
    let proved, u, _ = ask "choice-half" p_half in
    let limit = k_half * size in
    check "ladder choice: not proved under a scaled count below the proof's"
      ((not proved) || limit >= units);
    check "ladder choice: stopped at the scaled count"
      (limit >= units
      || Float.(u >= of_int limit && u <= 1.25 * of_int limit));
    (* a per-node count of twice the proof's units *)
    let k_twice = (2 * units / size) + 1 in
    let p_twice =
      ff ~refused_only:false ~per_node:(Some k_twice) ~only_attempt:true ~size
        (Some (1, 60_000))
    in
    let proved, _, b = ask "choice-twice" p_twice in
    check "ladder choice: proved under a scaled count above the proof's" proved;
    check "ladder choice: the scaled pair's kill is the budget"
      (Option.equal Int.equal b (Some 60_000));
    (* below the floor: the process-wide budget *)
    let p_small =
      ff ~refused_only:false ~per_node:(Some 1) ~only_attempt:true ~size
        (Some (size + 1, 60_000))
    in
    check "ladder choice: below the floor no pair" (eq p_small None);
    let _, _, b = ask "choice-small" p_small in
    check "ladder choice: below the floor the process-wide budget"
      (Option.equal Int.equal b (Some 500)))

let () =
  native ();
  fallback ();
  ladder ();
  ladder_fallback ();
  ladder_choice ();
  (try Core_unix.unlink log_file with _ -> ());
  printf "%d ok, %d failures\n" !ok !bad;
  if !bad > 0 then exit 1
