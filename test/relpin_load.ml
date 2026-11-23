(* What makes the early relation pin robust to machine load.  First its
 * CPU-charged budget (NoUnknownLadder.cpu_budget, behind
 * zero_unknown.early_stage.pins (Early_pins relation.budget.cpu_clock)), with the wall clock and the
 * CPU clock simulated; then the collection rhythm of its fresh solver
 * contexts (Z3interface.with_new_context_full_major_every, behind
 * zero_unknown.early_stage.pins (Early_pins relation.full_major_every)).  Checked:
 *   - on an idle machine (CPU advancing as the wall clock does) the caps are
 *     lazy_budget's, question by question, and both expire together;
 *   - on a machine three times loaded (CPU at a third of the wall rate) each
 *     cap is three times the per-question budget, and the budget lasts until
 *     the whole of it is spent in CPU time, three times as long in wall time,
 *     where lazy_budget expires after the whole in wall time;
 *   - the slowdown is clamped to max_scale and the stage cut off at max_scale
 *     times the whole in wall time;
 *   - every cap is in [1, max_scale * per_query]; a non-positive whole budget
 *     gives nothing; the clocks start at the first call, not at creation;
 *   - the thread CPU clock advances with work done in the thread and not with
 *     a sleep;
 *   - eight fresh-context questions force eight full major collections by
 *     default and at most one under an override of 16, the answers being the
 *     same, and the override is undone on return and on raise. *)
open Core
module L = PCSatCommon.NoUnknownLadder

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

(* a simulated machine: [advance dt] moves the wall clock by [dt] seconds and
   the CPU clock by [dt *. rate] *)
let machine ~rate =
  let w = ref 1000. and c = ref 5. in
  let advance dt =
    w := !w +. dt;
    c := !c +. (dt *. rate)
  in
  ((fun () -> !w), (fun () -> !c), advance)

(* ask questions back to back, each taking its whole cap (simulated), and
   return the caps given and the wall time elapsed until expiry *)
let drain ~within ~expired ~now ~advance =
  let t0 = now () in
  let rec go acc n =
    if n > 10_000 then (List.rev acc, now () -. t0)
    else
      match within () with
      | None ->
          check "expired agrees with within" (expired ());
          (List.rev acc, now () -. t0)
      | Some b ->
          check "not expired while within" (not (expired ()));
          advance (Float.of_int b /. 1000.);
          go (b :: acc) (n + 1)
  in
  go [] 0

let () =
  (* idle: the same caps as lazy_budget *)
  List.iter [ (2000, 20000); (5000, 20000); (1000, 2500); (3000, 3000) ]
    ~f:(fun budget ->
      let now, cpu, advance = machine ~rate:1. in
      let within, expired = L.cpu_budget ~now ~cpu ~max_scale:6. budget in
      let caps, _ = drain ~within ~expired ~now ~advance in
      let now', _, advance' = machine ~rate:1. in
      let within', expired' = L.lazy_budget ~now:now' budget in
      let caps', _ = drain ~within:within' ~expired:expired' ~now:now' ~advance:advance' in
      check
        (sprintf "idle caps equal lazy_budget's (%d, %d): %s vs %s"
           (fst budget) (snd budget)
           (String.concat ~sep:"," (List.map caps ~f:Int.to_string))
           (String.concat ~sep:"," (List.map caps' ~f:Int.to_string)))
        (List.equal Int.equal caps caps'));
  (* loaded three times: caps scaled, budget lasting three times as long *)
  let now, cpu, advance = machine ~rate:(1. /. 3.) in
  let within, expired = L.cpu_budget ~now ~cpu ~max_scale:6. (2000, 20000) in
  (* the first question starts before any slowdown is measured *)
  let first = within () in
  check "first cap unscaled" (Option.equal Int.equal first (Some 2000));
  advance 2.;
  let caps, wall = drain ~within ~expired ~now ~advance in
  check "loaded: later caps are 3x the per-question budget"
    (List.for_all (List.drop_last_exn caps) ~f:(fun b -> b >= 5990 && b <= 6000));
  check
    (sprintf "loaded: the budget lasts 3x the whole in wall time (%.1f s)" (wall +. 2.))
    Float.(wall +. 2. >= 59. && wall +. 2. <= 61.);
  let now', _, advance' = machine ~rate:(1. /. 3.) in
  let within', expired' = L.lazy_budget ~now:now' (2000, 20000) in
  let _, wall' = drain ~within:within' ~expired:expired' ~now:now' ~advance:advance' in
  check "loaded: lazy_budget expires after the whole in wall time"
    Float.(wall' >= 19.9 && wall' <= 20.1);
  (* clamped: CPU at a tenth of the wall rate, max_scale 6 *)
  let now, cpu, advance = machine ~rate:0.1 in
  let within, expired = L.cpu_budget ~now ~cpu ~max_scale:6. (2000, 20000) in
  let caps, wall = drain ~within ~expired ~now ~advance in
  check "clamped: no cap above max_scale * per_query"
    (List.for_all caps ~f:(fun b -> b >= 1 && b <= 12000));
  check
    (sprintf "clamped: cut off at max_scale * whole in wall time (%.1f s)" wall)
    Float.(wall >= 119.9 && wall <= 132.1);
  (* non-positive whole budget *)
  List.iter [ 0; -5 ] ~f:(fun whole ->
      let now, cpu, _ = machine ~rate:1. in
      let within, expired = L.cpu_budget ~now ~cpu ~max_scale:6. (1000, whole) in
      check "whole <= 0 gives nothing" (Option.is_none (within ()) && expired ()));
  (* the clocks start at the first call *)
  let now, cpu, advance = machine ~rate:1. in
  let within, _ = L.cpu_budget ~now ~cpu ~max_scale:6. (2000, 3000) in
  advance 100.;
  check "starts at the first call" (Option.equal Int.equal (within ()) (Some 2000));
  (* the thread CPU clock *)
  let c0 = L.thread_cpu_seconds () in
  Core_unix.sleep 1;
  let c1 = L.thread_cpu_seconds () in
  check (sprintf "a sleep spends no CPU (%.3f s)" (c1 -. c0)) Float.(c1 -. c0 < 0.2);
  let w0 = Core_unix.gettimeofday () in
  let x = ref 0 in
  while Float.(Core_unix.gettimeofday () -. w0 < 0.5) do
    x := !x + 1
  done;
  let c2 = L.thread_cpu_seconds () in
  check (sprintf "work spends CPU (%.3f s)" (c2 -. c1)) Float.(c2 -. c1 > 0.2);
  (* the collection rhythm of fresh contexts *)
  let open Ast.LogicOld in
  let x = Term.mk_var (Ast.Ident.Tvar "x") T_int.SInt in
  let q k = Formula.and_of [ Formula.geq x (T_int.mk_int (Z.of_int k)); Formula.leq x (T_int.mk_int (Z.of_int (k + 3))) ] in
  let ask8 () =
    List.init 8 ~f:(fun k ->
        match
          Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~fresh_solver:true
            ~id:None Map.Poly.empty [ q k ]
        with
        | `Sat _ -> "sat"
        | `Unsat -> "unsat"
        | _ -> "other")
  in
  let majors () = (Gc.quick_stat ()).major_collections in
  let m0 = majors () in
  let a0 = ask8 () in
  let m1 = majors () in
  let a1 =
    Z3Smt.Z3interface.with_new_context_full_major_every 16 ask8
  in
  let m2 = majors () in
  check (sprintf "default: a collection per new context (%d)" (m1 - m0)) (m1 - m0 >= 8);
  check (sprintf "override 16: at most one (%d)" (m2 - m1)) (m2 - m1 <= 1);
  check "the same answers" (List.equal String.equal a0 a1);
  (try
     Z3Smt.Z3interface.with_new_context_full_major_every 16 (fun () ->
         failwith "raised")
   with Failure _ -> ());
  let m3 = majors () in
  let _ = ask8 () in
  let m4 = majors () in
  check (sprintf "after a raise the default is back (%d)" (m4 - m3)) (m4 - m3 >= 8);
  printf "relpin_load: %d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
