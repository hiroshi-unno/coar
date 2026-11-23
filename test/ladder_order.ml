(* The order of the zero-unknown verdict's two early stages and the budget of
 * its whole-conjunction questions (NoUnknownLadder, behind
 * zero_unknown.early_stage.pins_after_exact_forms and
 * zero_unknown.budgets.conjunction_ms_after_early).  No solver is asked: a stage is
 * a stub with a cost on a simulated clock and an answer.  Checked:
 *   - the order: pins first with the switch off, exact forms first with it on,
 *     and a permutation of the two stages either way;
 *   - running stops at the first decided stage, runs a prefix, each stage at
 *     most once, and answers None only after running every stage;
 *   - on every combination of stage outcomes a sound pair can have, both
 *     orders reach the same answer, and only its time and the stages run
 *     differ; on the shape read from the traces (pins that find nothing, exact
 *     forms that prove) the switch saves exactly the pins' cost and asks no
 *     pin, and on a pin refutation it costs exactly the exact forms' time;
 *   - with the cheap pin question first (behind
 *     zero_unknown.early_stage.pins (Early_pins cheap_first), only with pins after): the
 *     order is cheap, exact, pins; a cheap question that refutes does so before
 *     the exact forms, and one the shape test left unasked keeps the pins-after
 *     answer, time and stages; over every sound combination the answer is the
 *     pins-after one and the time at most the cheap question's cost more;
 *   - with the early pins raced in a forked copy (behind
 *     zero_unknown.early_stage.pins (Early_pins raced), only with pins after): the order is
 *     raced, then the pins-after order; simulated with the copy answering at
 *     the pins' cost and the process running the pins-after order unchanged,
 *     every sound combination gets the sequential answer, no later than either
 *     sequential order, and with the race not started exactly the pins-after
 *     run;
 *   - with the point pin asked alone before the exact forms (behind
 *     zero_unknown.early_stage.pins (Early_pins point_pin_first), only with pins after): the
 *     order is point, exact, pins (after raced and cheap when those are on);
 *     simulated with the early pins as the sequence-length, point and
 *     relation pins in turn, every sound combination decides whenever the
 *     pins-after order decides, with the same answer, no later than the
 *     pins-after order plus the early point pin's cost; the later early pins
 *     leave the point pin out exactly when the first one searched everything,
 *     and the searched-everything test holds only for a complete search
 *     whose budget still offers the whole per-question cap; on the two
 *     regressed shapes the refutation comes before the exact forms, and on
 *     the shape the pins-after order was made for the cost is the point
 *     pin's alone;
 *   - an exception raised by a stage leaves through the runner unchanged;
 *   - the conjunction budget is the default unless a cap is set and the exact
 *     forms ran, never above the default, and a non-positive budget asks
 *     nothing;
 *   - a lazily started budget (the early relation pin's own, behind
 *     zero_unknown.early_stage.pins (Early_pins relation.budget)) starts at its first call,
 *     gives no question more than its per-question cap, and gives questions
 *     asked back to back no more than its whole budget in all. *)
open Core
module L = PCSatCommon.NoUnknownLadder

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n" name)

let name_of = function
  | L.Raced_pins -> "raced"
  | L.Cheap_pins -> "cheap"
  | L.Point_pin -> "point"
  | L.Early_pins -> "pins"
  | L.Exact_forms -> "exact"
  | L.Unsplit_pins -> "unsplit"

(* a stage's outcome: its cost on the clock and its answer *)
type outcome = { cost : int; answer : [ `Valid | `Invalid ] option }

(* [cheap]: the cheap pin question's outcome, when it is asked; by default
   one that is not applicable, costing nothing and answering nothing *)
let simulate ?(cheap_pins_first = false) ?(cheap = { cost = 0; answer = None })
    ~pins_after_exact ~pins ~exact () =
  let clock = ref 0 and ran = ref [] in
  let r =
    L.first_decided (L.early_order ~cheap_pins_first ~pins_after_exact ())
      ~run:(fun st ->
        ran := name_of st :: !ran;
        let o =
          match st with
          | L.Raced_pins -> { cost = 0; answer = None }
          | L.Cheap_pins -> cheap
          | L.Point_pin -> { cost = 0; answer = None }
          | L.Early_pins -> pins
          | L.Exact_forms -> exact
          | L.Unsplit_pins -> { cost = 0; answer = None }
        in
        clock := !clock + o.cost;
        o.answer)
  in
  (r, !clock, List.rev !ran)


(* the race: [Raced_pins] starts the copy (when [started]), which answers
   [pins.answer] at time [pins.cost]; the process runs the rest of the order,
   its own [Early_pins] included; the verdict is the first
   answer in time, the process's when the copy has none or is later *)
let simulate_raced ~started ~pins ~exact =
  let clock = ref 0 and race = ref false in
  let r =
    L.first_decided
      (L.early_order ~pins_raced:true ~pins_after_exact:true ())
      ~run:(fun st ->
        match st with
        | L.Raced_pins ->
            if started then race := true;
            None
        | L.Early_pins ->
            clock := !clock + pins.cost;
            pins.answer
        | L.Exact_forms ->
            clock := !clock + exact.cost;
            exact.answer
        | L.Cheap_pins | L.Point_pin | L.Unsplit_pins -> None)
  in
  match (!race, pins.answer) with
  | true, Some a when Option.is_none r || pins.cost < !clock -> (Some a, pins.cost)
  | _ -> (r, !clock)

let () =
  check "raced: order"
    (Stdlib.( = )
       (L.early_order ~pins_raced:true ~pins_after_exact:true ())
       [ L.Raced_pins; L.Exact_forms; L.Early_pins ]);
  check "raced with cheap: order"
    (Stdlib.( = )
       (L.early_order ~pins_raced:true ~cheap_pins_first:true
          ~pins_after_exact:true ())
       [ L.Raced_pins; L.Cheap_pins; L.Exact_forms; L.Early_pins ]);
  check "raced alone changes nothing"
    (Stdlib.( = )
       (L.early_order ~pins_raced:true ~pins_after_exact:false ())
       [ L.Early_pins; L.Exact_forms ]);
  let costs = [ 0; 1; 3; 10 ] in
  List.iter costs ~f:(fun pc ->
      List.iter costs ~f:(fun ec ->
          List.iter [ None; Some `Invalid ] ~f:(fun pa ->
              List.iter [ None; Some `Valid; Some `Invalid ] ~f:(fun ea ->
                  match (pa, ea) with
                  | Some `Invalid, Some `Valid -> ()
                  | _ ->
                      let pins = { cost = pc; answer = pa }
                      and exact = { cost = ec; answer = ea } in
                      let r0, t0, _ =
                        simulate ~pins_after_exact:false ~pins ~exact ()
                      and r1, t1, _ =
                        simulate ~pins_after_exact:true ~pins ~exact ()
                      in
                      let rr, tr = simulate_raced ~started:true ~pins ~exact in
                      let rn, tn = simulate_raced ~started:false ~pins ~exact in
                      check "raced: decided as sequentially"
                        (Bool.equal (Option.is_some rr) (Option.is_some r0));
                      (* a sound pair: whichever side decides, the answer is
                         the problem's *)
                      check "raced: the same answer"
                        (Option.is_none rr || Option.is_none r1
                        || Stdlib.( = ) rr r1);
                      check "raced: no later than either order"
                        (Option.is_none rr || (tr <= t0 && tr <= t1));
                      check "raced, not started: the pins-after run"
                        (Stdlib.( = ) rn r1 && tn = t1)))))

(* the point pin first ([L.Point_pin]).  The early pins are the
   sequence-length, point and relation pins asked in turn, each answering
   only [`Invalid]; [pe] is the point pin asked alone before the exact forms
   and [pl] the point pin inside the later early pins, which asks about the
   clauses still open then.  [searched_all] is what
   [L.point_pin_searched_all] said after [pe]; the later early pins then
   leave the point pin out.  Modelled assumption (the contract of
   [point_pin_searched_all]): when [pe] searched everything and found
   nothing, the later point pin, asking about a subset of the same pieces
   under the same caps, finds nothing either. *)
let simulate_point ~point_pin_first ~searched_all ~seq ~pe ~pl ~rel ~exact =
  let clock = ref 0 and ran = ref [] in
  let pay o =
    clock := !clock + o.cost;
    o.answer
  in
  let r =
    L.first_decided
      (L.early_order ~point_pin_first ~pins_after_exact:true ())
      ~run:(fun st ->
        ran := name_of st :: !ran;
        match st with
        | L.Point_pin -> pay pe
        | L.Exact_forms -> pay exact
        | L.Early_pins ->
            let skip_point = point_pin_first && searched_all in
            List.find_map
              ([ seq ] @ (if skip_point then [] else [ pl ]) @ [ rel ])
              ~f:pay
        | L.Raced_pins | L.Cheap_pins | L.Unsplit_pins -> None)
  in
  (r, !clock, List.rev !ran)

let () =
  let names ?(raced = false) ?(cheap = false) b p =
    List.map ~f:name_of
      (L.early_order ~pins_raced:raced ~cheap_pins_first:cheap
         ~point_pin_first:p ~pins_after_exact:b ())
  in
  check "point first: point, exact, pins"
    (Stdlib.( = ) (names true true) [ "point"; "exact"; "pins" ]);
  check "point first with raced and cheap: raced, cheap, point, exact, pins"
    (Stdlib.( = )
       (names ~raced:true ~cheap:true true true)
       [ "raced"; "cheap"; "point"; "exact"; "pins" ]);
  check "point first without pins after: the pins-first order unchanged"
    (Stdlib.( = ) (names false true) [ "pins"; "exact" ]);
  check "point first off: the pins-after order unchanged"
    (Stdlib.( = ) (names true false) [ "exact"; "pins" ]);
  (* the searched-everything test *)
  let pq = 1000 in
  check "searched all: complete, full cap left"
    (L.point_pin_searched_all ~search_complete:true ~next_budget:(Some pq)
       ~per_query:pq);
  check "searched all: not with less than a full cap left"
    (not
       (L.point_pin_searched_all ~search_complete:true
          ~next_budget:(Some (pq - 1)) ~per_query:pq));
  check "searched all: not with the budget spent"
    (not
       (L.point_pin_searched_all ~search_complete:true ~next_budget:None
          ~per_query:pq));
  check "searched all: not after an incomplete search"
    (not
       (L.point_pin_searched_all ~search_complete:false
          ~next_budget:(Some pq) ~per_query:pq));
  (* a budget of its own: a pin asked earlier and spending its whole budget
     leaves the point pin's, started later, whole *)
  let clock = ref 0. in
  let now () = !clock in
  let seq_within, _ = L.lazy_budget ~now (1000, 10_000) in
  let point_within, _ = L.lazy_budget ~now (1000, 10_000) in
  ignore (seq_within ());
  clock := 10.;
  check "own budget: the other's is spent" (Option.is_none (seq_within ()));
  check "own budget: the point pin's is whole when it starts"
    (Stdlib.( = ) (point_within ()) (Some 1000));
  clock := 19.5;
  check "own budget: and runs from its own start"
    (Stdlib.( = ) (point_within ()) (Some 500));
  (* every sound combination *)
  let outcomes cs answers =
    List.concat_map cs ~f:(fun cost ->
        List.map answers ~f:(fun answer -> { cost; answer }))
  in
  let pin_outcomes = outcomes [ 0; 2; 10 ] [ None; Some `Invalid ] in
  List.iter pin_outcomes ~f:(fun seq ->
      List.iter pin_outcomes ~f:(fun pe ->
          List.iter pin_outcomes ~f:(fun pl ->
              List.iter pin_outcomes ~f:(fun rel ->
                  List.iter
                    (outcomes [ 0; 30 ] [ None; Some `Valid; Some `Invalid ])
                    ~f:(fun exact ->
                      List.iter [ false; true ] ~f:(fun searched_all ->
                          let refutes =
                            List.exists [ seq; pe; pl; rel ] ~f:(fun o ->
                                Option.is_some o.answer)
                          in
                          let sound =
                            (not
                               (refutes && Stdlib.( = ) exact.answer (Some `Valid)))
                            && not
                                 (searched_all && Option.is_none pe.answer
                                 && Option.is_some pl.answer)
                          in
                          if sound then (
                            let r0, t0, _ =
                              simulate_point ~point_pin_first:false
                                ~searched_all ~seq ~pe ~pl ~rel ~exact
                            and r1, t1, ran1 =
                              simulate_point ~point_pin_first:true
                                ~searched_all ~seq ~pe ~pl ~rel ~exact
                            in
                            check "point first: decides whenever pins-after does"
                              (Option.is_none r0 || Option.is_some r1);
                            check "point first: the same answer"
                              (Option.is_none r0 || Option.is_none r1
                              || Stdlib.( = ) r0 r1);
                            check
                              "point first: no later than pins-after plus the \
                               point pin's cost"
                              (Option.is_none r0 || t1 <= t0 + pe.cost);
                            check "point first: a refutation by it asks nothing else"
                              (Option.is_none pe.answer
                              || Stdlib.( = ) ran1 [ "point" ] && t1 = pe.cost))))))));
  (* the regressed shape: the point pin refutes in about a second, the exact
     forms spend 66 s undecided, the sequence-length pin before the point pin
     finds nothing *)
  let seq = { cost = 1; answer = None }
  and pe = { cost = 1; answer = Some `Invalid }
  and pl = { cost = 1; answer = Some `Invalid }
  and rel = { cost = 0; answer = None }
  and exact = { cost = 66; answer = None } in
  let r0, t0, _ =
    simulate_point ~point_pin_first:false ~searched_all:false ~seq ~pe ~pl ~rel
      ~exact
  and r1, t1, ran1 =
    simulate_point ~point_pin_first:true ~searched_all:false ~seq ~pe ~pl ~rel
      ~exact
  in
  check "regressed shape: refuted before the exact forms"
    (Stdlib.( = ) r1 (Some `Invalid) && t1 = 1 && Stdlib.( = ) ran1 [ "point" ]);
  check "  where the pins-after order pays them first"
    (Stdlib.( = ) r0 r1 && t0 = 68);
  (* the shape the pins-after order was made for: the exact forms prove, the
     pins find nothing; the switch costs the early point pin alone *)
  let seq = { cost = 8; answer = None }
  and pe = { cost = 2; answer = None }
  and pl = { cost = 2; answer = None }
  and exact = { cost = 30; answer = Some `Valid } in
  let r0, t0, ran0 =
    simulate_point ~point_pin_first:false ~searched_all:true ~seq ~pe ~pl ~rel
      ~exact
  and r1, t1, ran1 =
    simulate_point ~point_pin_first:true ~searched_all:true ~seq ~pe ~pl ~rel
      ~exact
  in
  check "exact forms prove: the same proof, the point pin's cost more"
    (Stdlib.( = ) r0 r1 && t0 = 30 && t1 = 32
    && Stdlib.( = ) ran0 [ "exact" ]
    && Stdlib.( = ) ran1 [ "point"; "exact" ]);
  (* undecided by the exact forms after a complete early point pin: the later
     early pins leave it out, so it is paid once *)
  let exact = { cost = 30; answer = None } in
  let _, t_all, _ =
    simulate_point ~point_pin_first:true ~searched_all:true ~seq ~pe ~pl ~rel
      ~exact
  and _, t_cut, _ =
    simulate_point ~point_pin_first:true ~searched_all:false ~seq ~pe ~pl ~rel
      ~exact
  and _, t_off, _ =
    simulate_point ~point_pin_first:false ~searched_all:false ~seq ~pe ~pl ~rel
      ~exact
  in
  check "searched all: the point pin paid once"
    (t_all = t_off && t_cut = t_off + pe.cost)

let () =
  (* the order *)
  check "off: pins first"
    (Stdlib.( = ) (L.early_order ~pins_after_exact:false ())
       [ L.Early_pins; L.Exact_forms ]);
  check "on: exact forms first"
    (Stdlib.( = ) (L.early_order ~pins_after_exact:true ())
       [ L.Exact_forms; L.Early_pins ]);
  List.iter [ false; true ] ~f:(fun b ->
      let o = List.map ~f:name_of (L.early_order ~pins_after_exact:b ()) in
      check
        (sprintf "permutation (%b)" b)
        (Stdlib.( = ) (List.sort ~compare:String.compare o) [ "exact"; "pins" ]));
  (* [unsplit_last]: the unsplit search appended after every other stage *)
  List.iter [ false; true ] ~f:(fun b ->
      List.iter [ false; true ] ~f:(fun raced ->
          let base = L.early_order ~pins_raced:raced ~pins_after_exact:b () in
          check
            (sprintf "unsplit last (%b, raced %b)" b raced)
            (Stdlib.( = )
               (L.early_order ~pins_raced:raced ~unsplit_last:true
                  ~pins_after_exact:b ())
               (base @ [ L.Unsplit_pins ])
            && not (List.mem base L.Unsplit_pins ~equal:Stdlib.( = )))));
  (* the runner: a prefix, each once, stopping at the first Some *)
  let order = [ 1; 2; 3; 4 ] in
  List.iter [ None; Some 1; Some 2; Some 4 ] ~f:(fun stop ->
      let calls = ref [] in
      let r =
        L.first_decided order ~run:(fun i ->
            calls := i :: !calls;
            if Stdlib.( = ) (Some i) stop then Some i else None)
      in
      let calls = List.rev !calls in
      let expected =
        match stop with
        | None -> order
        | Some s -> List.filter order ~f:(fun i -> i <= s)
      in
      check "runner: result is the stop" (Stdlib.( = ) r stop);
      check "runner: runs exactly the prefix up to the stop"
        (Stdlib.( = ) calls expected));
  (* both orders agree on the answer wherever a sound pair can disagree in
     nothing: the pins only refute, and the exact forms never refute what
     they prove *)
  let costs = [ 0; 3; 10 ] in
  List.iter costs ~f:(fun pc ->
      List.iter costs ~f:(fun ec ->
          List.iter [ None; Some `Invalid ] ~f:(fun pa ->
              List.iter [ None; Some `Valid; Some `Invalid ] ~f:(fun ea ->
                  let sound =
                    match (pa, ea) with
                    | Some `Invalid, Some `Valid -> false
                    | _ -> true
                  in
                  if sound then (
                    let pins = { cost = pc; answer = pa }
                    and exact = { cost = ec; answer = ea } in
                    let r0, t0, _ =
                      simulate ~pins_after_exact:false ~pins ~exact ()
                    and r1, t1, _ = simulate ~pins_after_exact:true ~pins ~exact () in
                    let decided r = Option.is_some r in
                    check "both orders decide alike"
                      (Bool.equal (decided r0) (decided r1));
                    (* the answer is the same when both stages would refute,
                       or one decides alone *)
                    check "both orders give one answer"
                      (match (r0, r1) with
                      | Some a, Some b -> Stdlib.( = ) a b
                      | None, None -> true
                      | _ -> false);
                    check "never slower by more than the other stage's cost"
                      (t1 <= t0 + ec && t0 <= t1 + pc))))));
  (* the trace shape: pins that cost 10 and find nothing, exact forms proving
     after 30 *)
  let pins = { cost = 10; answer = None } and exact = { cost = 30; answer = Some `Valid } in
  let r0, t0, ran0 = simulate ~pins_after_exact:false ~pins ~exact () in
  let r1, t1, ran1 = simulate ~pins_after_exact:true ~pins ~exact () in
  check "trace shape: same proof" (Stdlib.( = ) r0 r1 && Stdlib.( = ) r0 (Some `Valid));
  check "trace shape: off pays the pins" (t0 = 40 && Stdlib.( = ) ran0 [ "pins"; "exact" ]);
  check "trace shape: on asks no pin" (t1 = 30 && Stdlib.( = ) ran1 [ "exact" ]);
  (* a pin refutation is reached later by exactly the exact forms' time *)
  let pins = { cost = 5; answer = Some `Invalid } and exact = { cost = 20; answer = None } in
  let _, t0, _ = simulate ~pins_after_exact:false ~pins ~exact () in
  let r1, t1, _ = simulate ~pins_after_exact:true ~pins ~exact () in
  check "refutation: reached, later by the exact forms' time"
    (Stdlib.( = ) r1 (Some `Invalid) && t0 = 5 && t1 = 25);
  (* the cheap pin question first (zero_unknown.early_stage.pins (Early_pins cheap_first)) *)
  let names b c = List.map ~f:name_of (L.early_order ~cheap_pins_first:c ~pins_after_exact:b ()) in
  check "cheap first, pins after: cheap, exact, pins"
    (Stdlib.( = ) (names true true) [ "cheap"; "exact"; "pins" ]);
  check "cheap first without pins after: the pins-first order unchanged"
    (Stdlib.( = ) (names false true) [ "pins"; "exact" ]);
  check "cheap off: the two orders unchanged"
    (Stdlib.( = ) (names true false) [ "exact"; "pins" ]
    && Stdlib.( = ) (names false false) [ "pins"; "exact" ]);
  (* the regressed shape: the cheap question refutes at once, the exact forms
     spend a long time undecided, the full pins would refute after them *)
  let cheap = { cost = 1; answer = Some `Invalid } in
  let pins = { cost = 3; answer = Some `Invalid }
  and exact = { cost = 90; answer = None } in
  let r_off, t_off, ran_off = simulate ~pins_after_exact:true ~pins ~exact () in
  let r_on, t_on, ran_on =
    simulate ~cheap_pins_first:true ~cheap ~pins_after_exact:true ~pins ~exact ()
  in
  check "a cheap pin that refutes: refuted before the exact forms"
    (Stdlib.( = ) r_on (Some `Invalid) && t_on = 1
    && Stdlib.( = ) ran_on [ "cheap" ]);
  check "  the same answer as the pins-after order, which pays the exact forms"
    (Stdlib.( = ) r_off r_on && t_off = 93
    && Stdlib.( = ) ran_off [ "exact"; "pins" ]);
  (* a pin whose shape is not cheap: the stage asks nothing and answers
     nothing, so the pins-after order and its time are kept exactly *)
  let not_cheap = { cost = 0; answer = None } in
  List.iter [ { cost = 30; answer = Some `Valid }; { cost = 30; answer = None } ]
    ~f:(fun exact ->
      List.iter [ { cost = 10; answer = None }; { cost = 10; answer = Some `Invalid } ]
        ~f:(fun pins ->
          let sound =
            not (Stdlib.( = ) exact.answer (Some `Valid)
                 && Stdlib.( = ) pins.answer (Some `Invalid))
          in
          if sound then (
            let r0, t0, ran0 = simulate ~pins_after_exact:true ~pins ~exact () in
            let r1, t1, ran1 =
              simulate ~cheap_pins_first:true ~cheap:not_cheap
                ~pins_after_exact:true ~pins ~exact ()
            in
            check "not cheap: the pins-after answer and time"
              (Stdlib.( = ) r0 r1 && t0 = t1);
            check "not cheap: the pins-after stages, after the empty cheap one"
              (Stdlib.( = ) ran1 ("cheap" :: ran0)))));
  (* every sound combination: the switch changes no answer, and costs at most
     the cheap question's own cost *)
  let costs = [ 0; 3; 10 ] in
  List.iter costs ~f:(fun cc ->
      List.iter costs ~f:(fun pc ->
          List.iter costs ~f:(fun ec ->
              List.iter [ None; Some `Invalid ] ~f:(fun ca ->
                  List.iter [ None; Some `Invalid ] ~f:(fun pa ->
                      List.iter [ None; Some `Valid; Some `Invalid ] ~f:(fun ea ->
                          let refutes = Option.is_some ca || Option.is_some pa in
                          let sound =
                            not (refutes && Stdlib.( = ) ea (Some `Valid))
                          in
                          if sound then (
                            let cheap = { cost = cc; answer = ca }
                            and pins = { cost = pc; answer = pa }
                            and exact = { cost = ec; answer = ea } in
                            let r0, t0, _ =
                              simulate ~pins_after_exact:true ~pins ~exact ()
                            and r1, t1, _ =
                              simulate ~cheap_pins_first:true ~cheap
                                ~pins_after_exact:true ~pins ~exact ()
                            in
                            (* the cheap question refutes only what the pins
                               could: it is one of their questions *)
                            if Option.is_none ca || Option.is_some pa then (
                              check "cheap first: one answer"
                                (Stdlib.( = ) r0 r1);
                              check "cheap first: at most the cheap cost more"
                                (t1 <= t0 + cc)))))))));
  (* exceptions leave unchanged *)
  let exception Stop in
  check "an exception leaves the runner"
    (match
       L.first_decided (L.early_order ~pins_after_exact:true ()) ~run:(fun _ ->
           raise Stop)
     with
    | _ -> false
    | exception Stop -> true);
  (* the conjunction budget *)
  let default = 10_000 in
  check "no cap: default"
    (L.conj_timeout ~cap:None ~early_ran:true ~default = default);
  check "cap, exact forms not run: default"
    (L.conj_timeout ~cap:(Some 2000) ~early_ran:false ~default = default);
  check "cap, exact forms run: the cap"
    (L.conj_timeout ~cap:(Some 2000) ~early_ran:true ~default = 2000);
  check "cap above default: default"
    (L.conj_timeout ~cap:(Some 50_000) ~early_ran:true ~default = default);
  List.iter [ -5; 0; 1; 999; 10_000; 10_001; 40_000 ] ~f:(fun c ->
      List.iter [ false; true ] ~f:(fun er ->
          check "never above the default"
            (L.conj_timeout ~cap:(Some c) ~early_ran:er ~default <= default)));
  let asked = ref [] in
  let ask t _ =
    asked := t :: !asked;
    `Valid
  in
  check "a non-positive budget asks nothing"
    (match L.ask_conj ~timeout:0 ~ask () with
    | `Timeout -> List.is_empty !asked
    | _ -> false);
  check "a positive budget asks once, with it"
    (match L.ask_conj ~timeout:1500 ~ask () with
    | `Valid -> Stdlib.( = ) !asked [ 1500 ]
    | _ -> false);
  (* the relation pin's own budget ([lazy_budget]), on a simulated clock in
     seconds: the clock starts at the first call, not at construction *)
  let clock = ref 0. in
  let now () = !clock in
  let within, expired = L.lazy_budget ~now (1000, 10_000) in
  clock := 50.;
  check "lazy: the clock starts at the first call"
    (Stdlib.( = ) (within ()) (Some 1000));
  clock := 59.5;
  check "lazy: the last half second" (Stdlib.( = ) (within ()) (Some 500));
  check "lazy: not expired with time left" (not (expired ()));
  clock := 60.;
  check "lazy: none once the whole budget has elapsed"
    (Option.is_none (within ()) && expired ());
  clock := 0.;
  let within0, expired0 = L.lazy_budget ~now (1000, 0) in
  check "lazy: a zero budget is never within"
    (Option.is_none (within0 ()) && expired0 ());
  (* back-to-back questions, each taking all it is given, from a start drawn
     at every multiple of 0.25 s: every budget is in (0, per_query], and the
     time they use does not exceed the whole budget *)
  List.iter [ (1000, 10_000); (2000, 10_000); (5000, 3000); (1, 7) ]
    ~f:(fun (pq, w) ->
      List.iter (List.init 8 ~f:(fun i -> Float.of_int i *. 0.25)) ~f:(fun t0 ->
          clock := t0;
          let within, _ = L.lazy_budget ~now (pq, w) in
          let used = ref 0 and ok = ref true in
          let rec go n =
            if n > 0 then
              match within () with
              | None -> ()
              | Some b ->
                  if b <= 0 || b > pq || b > w then ok := false;
                  used := !used + b;
                  clock := !clock +. (Float.of_int b /. 1000.);
                  go (n - 1)
          in
          go 100_000;
          check
            (sprintf "lazy: budgets bounded (%d, %d) from %.2f" pq w t0)
            (!ok && !used <= w)));
  printf "ladder_order: %d of %d checks passed\n" (!checks - !failures) !checks;
  if !failures > 0 then exit 1
