(* Does the predicate eliminator's two-phase validity question
   ([PvarEliminator.WarmReask], switch [pvar_elim_valid_warm_reask_ms]) keep
   its contract?

   [WarmReask.ask ~first_ms ~timeout ~fallback_cap f] asks [f] first with
   [first_ms] and no sequence-axiom fallback, and, when that is undecided,
   again at once with the rest of [timeout] and [fallback_cap].

   Checks:
   - the schedule, against a recording stub: a decided first answer ends it
     (one call, cap [Some 0]); an undecided one is followed by exactly one
     call with the caller's cap and a budget within what is left; a refused
     shape (nothing asked natively) by one call with the whole budget; a
     [first_ms] outside [1, timeout) gives the one-phase call alone;
   - through the solver interface's pooled path: an invalid and an easy valid
     question answer as the one-phase path does, in one ask;
   - the sequence question that a solver of its own leaves undecided at 5 s
     (benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2): asked with a
     first ask of 500 ms, the two asks go to the same solver, and the answer
     is [`Valid] or undecided -- never [`Invalid], since the formula is
     unsatisfiable; the first ask is undecided (asks = 2); the one-phase
     answer, on another instance, is printed beside it.  Whether the
     warm ask decides it is reported, not required (it did in every draw
     measured, 0.13-0.76 s);
   - no answer of the two-phase path contradicts the one-phase path's.
   Prints one line per check and exits 1 on any failure. *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface
module W = Preprocessing.PvarEliminator.WarmReask

let failures = ref 0

let check name ok detail =
  printf "%-46s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

(* a stub that answers from a script and records each call *)
let stub answers =
  let calls = ref [] and rest = ref answers in
  let f ~fallback_cap ~timeout =
    calls := (fallback_cap, timeout) :: !calls;
    match !rest with
    | a :: tl ->
        rest := tl;
        a
    | [] -> (`Unknown, false)
  in
  (f, fun () -> List.rev !calls)

let cap_str = function None -> "none" | Some n -> Int.to_string n

let calls_str calls =
  String.concat ~sep:" "
    (List.map calls ~f:(fun (c, t) -> sprintf "(cap %s, %d ms)" (cap_str c) t))

let schedule () =
  let cap = Some 700 in
  (let f, calls = stub [ (`Valid, false) ] in
   let r = W.ask ~first_ms:300 ~timeout:5000 ~fallback_cap:cap f in
   let c = calls () in
   check "schedule: decided at once"
     (Poly.equal (fst r) `Valid && Poly.equal c [ (Some 0, 300) ])
     (calls_str c));
  (let f, calls = stub [ (`Invalid, false) ] in
   let r = W.ask ~first_ms:300 ~timeout:5000 ~fallback_cap:cap f in
   let c = calls () in
   check "schedule: invalid at once"
     (Poly.equal (fst r) `Invalid && List.length c = 1)
     (calls_str c));
  (let f, calls = stub [ (`Unknown, false); (`Valid, false) ] in
   let r = W.ask ~first_ms:300 ~timeout:5000 ~fallback_cap:cap f in
   let c = calls () in
   check "schedule: undecided, then the rest"
     (Poly.equal (fst r) `Valid
     &&
     match c with
     | [ (Some 0, 300); (c2, t2) ] -> Poly.equal c2 cap && t2 >= 1 && t2 <= 5000
     | _ -> false)
     (calls_str c));
  (let f, calls = stub [ (`Unknown, false); (`Unknown, false) ] in
   let r = W.ask ~first_ms:300 ~timeout:5000 ~fallback_cap:cap f in
   let c = calls () in
   check "schedule: undecided twice stays undecided"
     (Poly.equal (fst r) `Unknown && List.length c = 2)
     (calls_str c));
  (let f, calls = stub [ (`Unknown, true); (`Valid, true) ] in
   let r = W.ask ~first_ms:300 ~timeout:5000 ~fallback_cap:cap f in
   let c = calls () in
   check "schedule: refused shape, whole budget"
     (Poly.equal (fst r) `Valid
     && Poly.equal c [ (Some 0, 300); (cap, 5000) ])
     (calls_str c));
  List.iter [ 0; 5000; 6000 ] ~f:(fun first_ms ->
      let f, calls = stub [ (`Unknown, false) ] in
      ignore (W.ask ~first_ms ~timeout:5000 ~fallback_cap:cap f);
      let c = calls () in
      check
        (sprintf "schedule: first_ms %d is one-phase" first_ms)
        (Poly.equal c [ (cap, 5000) ])
        (calls_str c))

(* the question [phi] through the pooled path, as the eliminator asks it *)
let solvers : Z3.Solver.solver list ref = ref []

let via_interface ~id phi ~fallback_cap:_ ~timeout =
  ( (match Z.check_valid ~timeout:(Some timeout) ~id Map.Poly.empty phi with
    | `Valid -> `Valid
    | `Invalid _ -> `Invalid
    | _ -> `Unknown),
    false )

(* the two paths are asked on two instance ids, so that neither answers in a
   solver the other has warmed *)
let next_id = ref 7100

let compare_paths ~first_ms ~timeout phi =
  next_id := !next_id + 2;
  let plain_id = Some !next_id and warm_id = Some (!next_id + 1) in
  solvers := [];
  let started = Time_float.now () in
  let plain = fst (via_interface ~id:plain_id phi ~fallback_cap:None ~timeout) in
  let plain_secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started)
  in
  solvers := [];
  let started = Time_float.now () in
  let warm =
    fst
      (W.ask ~first_ms ~timeout ~fallback_cap:None
         (via_interface ~id:warm_id phi))
  in
  let warm_secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started)
  in
  let asks = List.length !solvers in
  let same =
    match !solvers with
    | [ a; b ] -> phys_equal a b
    | _ -> true
  in
  let contradicts =
    match (plain, warm) with
    | `Valid, `Invalid | `Invalid, `Valid -> true
    | _ -> false
  in
  ( plain,
    warm,
    asks,
    same,
    contradicts,
    sprintf "one-phase %s in %.2f s; two-phase %s in %.2f s, %d asks%s"
      (show plain) plain_secs (show warm) warm_secs asks
      (if asks = 2 then if same then ", same solver" else ", DIFFERENT solvers"
       else "") )

(* the act-set counter: [warm-reask/<outcome>] is raised exactly when the
   two-phase ask asks a second native question after an undecided short one,
   so a batch can tell the runs in which the switch changed a question *)
let warm_events () =
  Stdlib.Hashtbl.fold
    (fun k (a : Common.PhaseTime.acc) n ->
      if String.is_prefix k ~prefix:"warm-reask/" then n + a.count else n)
    Common.PhaseTime.table 0

let counter () =
  Common.PhaseTime.on := true;
  let case name answers first_ms want =
    let before = warm_events () in
    let f, _ = stub answers in
    ignore (W.ask ~first_ms ~timeout:5000 ~fallback_cap:(Some 700) f);
    let n = warm_events () - before in
    check (sprintf "counter: %s" name) (n = want) (sprintf "%d event(s)" n)
  in
  case "decided at once" [ (`Valid, false) ] 300 0;
  case "undecided, then the rest" [ (`Unknown, false); (`Valid, false) ] 300 1;
  case "undecided twice" [ (`Unknown, false); (`Unknown, false) ] 300 1;
  case "refused shape" [ (`Unknown, true); (`Valid, true) ] 300 0;
  case "one-phase (first_ms 0)" [ (`Unknown, false) ] 0 0;
  Common.PhaseTime.on := false

let parse file = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  schedule ();
  counter ();
  (Z.query_solver_hook := fun _ s -> solvers := s :: !solvers);
  let x = Term.mk_var (Ident.Tvar "wr_x") T_int.SInt in
  let invalid = Formula.gt x (T_int.zero ()) in
  let valid = Formula.or_of [ Formula.geq x (T_int.zero ()); Formula.lt x (T_int.zero ()) ] in
  List.iter [ ("invalid", invalid, `Invalid); ("easy valid", valid, `Valid) ]
    ~f:(fun (name, phi, expected) ->
      let plain, warm, asks, _, contradicts, detail =
        compare_paths ~first_ms:300 ~timeout:5000 phi
      in
      check
        (sprintf "pooled: %s" name)
        (Poly.equal plain expected && Poly.equal warm expected && asks = 1
       && not contradicts)
        detail);
  (* the formula is unsatisfiable, so its negation is valid *)
  let hard =
    Formula.negate (parse "benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2")
  in
  let _, warm, asks, same, contradicts, detail =
    compare_paths ~first_ms:500 ~timeout:5000 hard
  in
  check "pooled: the sequence question"
    ((not contradicts) && (not (Poly.equal warm `Invalid)) && asks = 2 && same)
    detail;
  printf "warm ask decided the sequence question: %b\n" (Poly.equal warm `Valid);
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
