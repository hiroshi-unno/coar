(* The two-pass asks of the zero-unknown verdict's sequence instantiation
 * (SeqInstantiation.first_proved, which prove_valid applies to each piece's
 * forms).  No solver is asked: each form is a name with a latency (the time
 * a solver needs to prove it, or none when it cannot) and a stub asker with a
 * budget answers `Valid when the latency is within the budget and `Timeout
 * otherwise, advancing a simulated clock by the time it spent.  Checked:
 *   - switch off: the forms are asked once each, in order, at the full budget,
 *     stopping at the first proved;
 *   - switch on, a piece whose third form is proved at once: it is proved in
 *     the first pass, the two earlier forms costing the short budget each
 *     rather than the full one;
 *   - switch on, a piece whose only proof needs the long budget: nothing is
 *     proved in the first pass and the second pass proves it, re-asking only
 *     the forms that ran out of the short budget (not a form answered
 *     invalid, nor one refused), in their original order;
 *   - switch on, a piece no form proves: every form is asked short, the timed
 *     out ones long, and the answer is false, as with the switch off;
 *   - each form is forced at most once in either mode. *)
open Core

let full = 10_000
let short = 2_500
let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n" name)

(* a form: its name, the milliseconds a solver needs to answer it, and the
   answer ([`Never]: it runs out of any budget) *)
type form = { name : string; latency : int; answer : [ `Valid | `Invalid | `Refused | `Never ] }

(* [first_proved] asks formulas, so a form is built as the boolean variable of
   its name and the stub asker looks the form up by that name (names are
   distinct within a list) *)
let run ~two_pass forms =
  let clock = ref 0 and asks = ref [] and forced = ref [] in
  let form_of phi =
    match Set.to_list (Ast.LogicOld.Formula.tvs_of phi) with
    | [ Ast.Ident.Tvar name ] ->
        List.find_exn forms ~f:(fun f -> String.equal f.name name)
    | _ -> failwith "form_of: not a mocked form"
  in
  let asker budget phi =
    let f = form_of phi in
    asks := (f.name, budget) :: !asks;
    match f.answer with
    | `Refused -> `Unknown "not asked: shape"
    | `Invalid ->
        clock := !clock + f.latency;
        `Invalid ()
    | `Never ->
        clock := !clock + budget;
        `Timeout
    | `Valid ->
        if f.latency <= budget then (
          clock := !clock + f.latency;
          `Valid)
        else (
          clock := !clock + budget;
          `Timeout)
  in
  let lazies =
    List.map forms ~f:(fun f ->
        lazy
          (forced := f.name :: !forced;
           Some (Ast.LogicOld.Formula.of_bool_var (Ast.Ident.Tvar f.name))))
  in
  let proved =
    if two_pass then
      PCSatCommon.SeqInstantiation.first_proved
        ~second_pass:((function `Timeout -> true | _ -> false), asker full)
        ~ask:(asker short) lazies
    else PCSatCommon.SeqInstantiation.first_proved ~ask:(asker full) lazies
  in
  (proved, !clock, List.rev !asks, List.rev !forced)

let names = List.map ~f:(fun f -> f.name)
let pp asks =
  String.concat ~sep:" " (List.map asks ~f:(fun (n, b) -> sprintf "%s@%d" n b))

let () =
  let slow_undecided = { name = "plain"; latency = 0; answer = `Never } in
  (* case 1: the third form is proved in 30 ms, the first two never *)
  let fast_third =
    [ { name = "deep"; latency = 0; answer = `Never }; slow_undecided;
      { name = "witness"; latency = 30; answer = `Valid };
      { name = "drop"; latency = 5; answer = `Valid } ]
  in
  let p, t, asks, forced = run ~two_pass:false fast_third in
  check "off: proved" p;
  check "off: forms in order at the full budget, stopping at the proof"
    (List.equal Stdlib.( = ) asks
       [ ("deep", full); ("plain", full); ("witness", full) ]);
  check "off: time is two full budgets and the proof" (t = (2 * full) + 30);
  check "off: forced once each, in order"
    (List.equal String.equal forced [ "deep"; "plain"; "witness" ]);
  printf "fast third, off: %s (%d ms)\n" (pp asks) t;
  let p, t, asks, forced = run ~two_pass:true fast_third in
  check "on: proved in the first pass" p;
  check "on: only the first pass is asked"
    (List.equal Stdlib.( = ) asks
       [ ("deep", short); ("plain", short); ("witness", short) ]);
  check "on: time is two short budgets and the proof" (t = (2 * short) + 30);
  check "on: forced once each, in the same order"
    (List.equal String.equal forced [ "deep"; "plain"; "witness" ]);
  printf "fast third, on:  %s (%d ms)\n" (pp asks) t;
  (* case 2: the only proof needs 6 s; an invalid form and a refused one are
     not re-asked *)
  let long_only =
    [ { name = "deep"; latency = 40; answer = `Invalid };
      { name = "plain"; latency = 6_000; answer = `Valid };
      { name = "witness"; latency = 0; answer = `Refused };
      { name = "focus"; latency = 0; answer = `Never } ]
  in
  let p_off, t_off, asks_off, _ = run ~two_pass:false long_only in
  check "off: long proof found" p_off;
  printf "long only, off: %s (%d ms)\n" (pp asks_off) t_off;
  let p, t, asks, forced = run ~two_pass:true long_only in
  check "on: long proof found in the second pass" p;
  check "on: first pass short over all, second pass re-asks only the timeouts"
    (List.equal Stdlib.( = ) asks
       [ ("deep", short); ("plain", short); ("witness", short);
         ("focus", short); ("plain", full) ]);
  check "on: forced once each"
    (List.equal String.equal forced (names long_only));
  printf "long only, on:  %s (%d ms)\n" (pp asks) t;
  (* case 3: nothing proves the piece *)
  let none =
    [ { name = "deep"; latency = 0; answer = `Never };
      { name = "plain"; latency = 20; answer = `Invalid } ]
  in
  let p_off, _, _, _ = run ~two_pass:false none in
  let p, _, asks, _ = run ~two_pass:true none in
  check "no proof: false both ways" ((not p_off) && not p);
  check "no proof, on: the timed-out form is re-asked long, the invalid one not"
    (List.equal Stdlib.( = ) asks
       [ ("deep", short); ("plain", short); ("deep", full) ]);
  printf "two-pass budget: %d of %d checks passed\n" (!checks - !failures)
    !checks;
  if !failures > 0 then exit 1
