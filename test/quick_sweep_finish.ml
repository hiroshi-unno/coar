(* The zero-unknown verdict's quick sweep (NoUnknownLadder.quick_sweep) and
 * its switch zero_unknown.budgets.quick_sweep.finish_clause.  No solver is asked:
 * a piece is a stub with a cost on a simulated clock and an answer.  Checked:
 *   - the reproduced shape: a first clause of 60 pieces, six of them about 1 s
 *     each, under a 5 s sweep budget, is cut and not recorded with the switch
 *     off, and asked to its end and recorded with it on, the next clause not
 *     started either way;
 *   - on random clause sets with the deadline never reached, the switch
 *     changes neither the questions nor the result;
 *   - on random clause sets and deadlines, both settings keep the contract: a
 *     clause is recorded exactly when every one of its pieces was asked and
 *     shown valid, nothing is asked after a refutation, no clause is started
 *     past the deadline, the switch-off questions are a prefix of the
 *     switch-on ones, and with the switch on a clause past the deadline is
 *     asked no further once one of its pieces was left undecided;
 *   - a mutant that finishes every started clause whatever its pieces gave is
 *     caught by the last check;
 *   - the retry of an undecided piece ([retry_undecided]): it is offered only
 *     a piece the sweep left undecided while every earlier piece of its clause
 *     was valid or retried-proved, so at most one unproved retry per clause,
 *     and a clause is recorded exactly when each piece is valid or
 *     retried-proved; a mutant that offers every
 *     undecided piece is caught. *)
open Core
module L = PCSatCommon.NoUnknownLadder

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n" name)

type answer = Valid | Invalid | Undecided
type piece = { cost : float; answer : answer }

(* one sweep on a simulated clock; the deadline is read as the coordinator
   reads it, strictly after *)
let run ?(sweep = L.quick_sweep ?with_premises:None) ?(retry = fun _ -> false)
    ~finish ~deadline clauses =
  let now = ref 0. in
  let asked = ref [] and marked = ref [] in
  let result =
    sweep ~retry_undecided:retry ~finish_started_clause:finish
      ~past_deadline:(fun () -> Float.(!now > deadline))
      ~pieces_of:(fun (i, ps) -> List.mapi ps ~f:(fun k p -> (i, k, p)))
      ~ask:(fun (i, k, p) ->
        asked := (i, k, !now) :: !asked;
        now := !now +. p.cost;
        match p.answer with
        | Valid -> `Valid
        | Invalid -> `Invalid (i, k)
        | Undecided -> `Timeout)
      ~mark_valid:(fun i -> marked := i :: !marked)
      ~on_piece:(fun _ _ -> ())
      ~on_refuted:(fun _ -> ())
      (List.mapi clauses ~f:(fun i ps -> (i, ps)))
  in
  (List.rev !asked, List.rev !marked, result)

(* the mutant: a started clause is finished whatever its pieces gave *)
let mutant ?retry_undecided:_ ~finish_started_clause ~past_deadline ~pieces_of ~ask ~mark_valid
    ~on_piece ~on_refuted clauses =
  List.find_mapi clauses ~f:(fun i c ->
      if past_deadline () then None
      else
        let rec go all_valid = function
          | [] ->
              if all_valid then mark_valid i;
              None
          | p :: rest -> (
              if past_deadline () && not finish_started_clause then None
              else (
                on_piece i p;
                match ask p with
                | `Invalid m ->
                    on_refuted i;
                    Some (`Invalid m)
                | `Valid -> go all_valid rest
                | _ -> go false rest))
        in
        go true (pieces_of c))

let () =
  (* the reproduced shape *)
  let slow = { cost = 1.05; answer = Valid }
  and fast = { cost = 0.03; answer = Valid } in
  let clause0 =
    List.init 60 ~f:(fun k ->
        if List.mem [ 32; 33; 40; 41; 48; 49 ] k ~equal:Int.equal then slow
        else fast)
  in
  let clause1 = [ fast; { cost = 2.2; answer = Undecided }; fast ] in
  let asked_off, marked_off, r_off =
    run ~finish:false ~deadline:5.0 [ clause0; clause1 ]
  in
  let asked_on, marked_on, r_on =
    run ~finish:true ~deadline:5.0 [ clause0; clause1 ]
  in
  check "shape: off cuts the first clause" (List.length asked_off < 60);
  check "shape: off records nothing" (List.is_empty marked_off);
  check "shape: on asks the first clause to its end"
    (List.length asked_on = 60);
  check "shape: on records the first clause" (List.equal Int.equal marked_on [ 0 ]);
  check "shape: neither starts the second clause"
    (List.for_all (asked_off @ asked_on) ~f:(fun (i, _, _) -> i = 0));
  check "shape: no refutation" (Option.is_none r_off && Option.is_none r_on)

let random_clauses rng =
  List.init (1 + Random.State.int rng 4) ~f:(fun _ ->
      List.init (1 + Random.State.int rng 8) ~f:(fun _ ->
          let answer =
            match Random.State.int rng 20 with
            | 0 -> Invalid
            | 1 | 2 | 3 -> Undecided
            | _ -> Valid
          in
          { cost = Float.of_int (Random.State.int rng 10) /. 10.; answer }))

let contract ~finish ~deadline clauses (asked, marked, result) =
  let arr = Array.of_list clauses in
  let asked_of i = List.filter asked ~f:(fun (j, _, _) -> j = i) in
  let recorded_ok =
    Array.for_alli arr ~f:(fun i ps ->
        let all_asked_valid =
          List.length (asked_of i) = List.length ps
          && List.for_all ps ~f:(fun p ->
                 match p.answer with Valid -> true | _ -> false)
        in
        Bool.equal all_asked_valid (List.mem marked i ~equal:Int.equal))
  in
  let refutation_last =
    match result with
    | None -> true
    | Some (`Invalid (i, k)) -> (
        match List.last asked with
        | Some (i', k', _) -> i = i' && k = k'
        | None -> false)
  in
  let started_in_time =
    Array.for_alli arr ~f:(fun i _ ->
        match asked_of i with
        | [] -> true
        | (_, _, t) :: _ -> Float.(t <= deadline))
  in
  let stops_after_undecided =
    (not finish)
    || Array.for_alli arr ~f:(fun i ps ->
           let ps = Array.of_list ps in
           let seen_undecided = ref false in
           List.for_all (asked_of i) ~f:(fun (_, k, t) ->
               let ok = not (!seen_undecided && Float.(t > deadline)) in
               (match ps.(k).answer with
               | Undecided -> seen_undecided := true
               | _ -> ());
               ok))
  in
  (recorded_ok, refutation_last, started_in_time, stops_after_undecided)

let () =
  let rng = Random.State.make [| 20261007 |] in
  for _ = 1 to 3000 do
    let clauses = random_clauses rng in
    (* never past the deadline: the switch is inert *)
    let a = run ~finish:false ~deadline:1e9 clauses
    and b = run ~finish:true ~deadline:1e9 clauses in
    check "no deadline: same run"
      (Poly.equal
         (let x, y, _ = a in
          (x, y))
         (let x, y, _ = b in
          (x, y)));
    let deadline = Float.of_int (Random.State.int rng 30) /. 10. in
    let ((asked_off, _, _) as off) = run ~finish:false ~deadline clauses in
    let ((asked_on, _, _) as on) = run ~finish:true ~deadline clauses in
    List.iter [ (false, off); (true, on) ] ~f:(fun (finish, r) ->
        let a, b, c, d = contract ~finish ~deadline clauses r in
        let tag = if finish then "on" else "off" in
        check ("recorded exactly when all valid, " ^ tag) a;
        check ("nothing after a refutation, " ^ tag) b;
        check ("no clause started past the deadline, " ^ tag) c;
        check ("stops past the deadline after an undecided piece, " ^ tag) d);
    check "off is a prefix of on"
      (List.is_prefix asked_on ~prefix:asked_off ~equal:Poly.equal)
  done

let () =
  (* the mutant asks on past an undecided piece *)
  let fast = { cost = 0.5; answer = Valid } in
  let clauses = [ [ fast; { cost = 1.0; answer = Undecided }; fast; fast ] ] in
  let r = run ~sweep:mutant ~finish:true ~deadline:1.0 clauses in
  let _, _, _, d = contract ~finish:true ~deadline:1.0 clauses r in
  check "mutant caught" (not d);
  let r = run ~finish:true ~deadline:1.0 clauses in
  let _, _, _, d = contract ~finish:true ~deadline:1.0 clauses r in
  check "real sweep passes the mutant's case" d

(* the retry mutant: every undecided piece is offered to the retry *)
let retry_mutant ?(retry_undecided = fun _ -> false) ~finish_started_clause
    ~past_deadline ~pieces_of ~ask ~mark_valid ~on_piece ~on_refuted clauses =
  List.find_mapi clauses ~f:(fun i c ->
      if past_deadline () then None
      else
        let rec go all_valid = function
          | [] ->
              if all_valid then mark_valid i;
              None
          | p :: rest -> (
              if past_deadline () && not (finish_started_clause && all_valid)
              then None
              else (
                on_piece i p;
                match ask p with
                | `Invalid m ->
                    on_refuted i;
                    Some (`Invalid m)
                | `Valid -> go all_valid rest
                | _ -> go (retry_undecided p && all_valid) rest))
        in
        go true (pieces_of c))

(* one sweep with a retry that proves the undecided pieces [proves] picks;
   returns the pieces offered, the clauses recorded, and whether the retry
   contract held: each offered piece was undecided with every earlier piece of
   its clause valid or retried-proved, at most one unproved offer per clause,
   and a clause is recorded
   exactly when every piece was asked and is valid or retried-proved *)
let retry_contract ?sweep ~proves ~deadline clauses =
  let offered = ref [] in
  let retry (i, k, p) =
    offered := (i, k) :: !offered;
    proves (i, k, p)
  in
  let asked, marked, _ = run ?sweep ~retry ~finish:true ~deadline clauses in
  let offered = List.rev !offered in
  let piece i k = List.nth_exn (List.nth_exn clauses i) k in
  let offer_ok =
    List.for_all offered ~f:(fun (i, k) ->
        Poly.equal (piece i k).answer Undecided
        && List.for_alli (List.take (List.nth_exn clauses i) k) ~f:(fun k' p ->
               match p.answer with
               | Valid -> true
               | Undecided -> proves (i, k', p)
               | Invalid -> false))
  in
  let failed = List.filter offered ~f:(fun (i, k) -> not (proves (i, k, piece i k))) in
  let once =
    List.length (List.dedup_and_sort ~compare:Poly.compare (List.map failed ~f:fst))
    = List.length failed
  in
  let recorded_ok =
    List.for_alli clauses ~f:(fun i ps ->
        let all_asked =
          List.for_alli ps ~f:(fun k _ ->
              List.exists asked ~f:(fun (i', k', _) -> i = i' && k = k'))
        in
        let good =
          List.for_alli ps ~f:(fun k p ->
              match p.answer with
              | Valid -> true
              | Undecided ->
                  List.mem offered (i, k) ~equal:Poly.equal
                  && proves (i, k, p)
              | Invalid -> false)
        in
        Bool.equal (List.mem marked i ~equal:Int.equal) (all_asked && good))
  in
  (offered, offer_ok && once && recorded_ok)

let () =
  let rng = Random.State.make [| 20261115 |] in
  for _ = 1 to 3000 do
    let clauses = random_clauses rng in
    let deadline = Float.of_int (Random.State.int rng 30) /. 10. in
    let seed = Random.State.int rng 1000 in
    let proves (i, k, _) = (i + k + seed) mod 2 = 0 in
    let _, ok = retry_contract ~proves ~deadline clauses in
    check "retry offered only the first undecided piece; recorded iff proved" ok
  done;
  (* the reproduced shape: one clause, its single piece undecided by the
     sweep's asks and proved by the retry, is recorded *)
  let clauses = [ [ { cost = 0.5; answer = Undecided } ] ] in
  let _, marked, _ = run ~retry:(fun _ -> true) ~finish:true ~deadline:5. clauses in
  check "a retried-proved single piece records its clause"
    (List.equal Int.equal marked [ 0 ]);
  let _, marked, _ = run ~finish:true ~deadline:5. clauses in
  check "without the retry it is not recorded" (List.is_empty marked);
  (* the retry mutant offers a second undecided piece of a clause *)
  let u = { cost = 0.1; answer = Undecided } in
  let clauses = [ [ u; u ] ] in
  let _, ok =
    retry_contract ~sweep:retry_mutant ~proves:(fun _ -> false) ~deadline:5.
      clauses
  in
  check "retry mutant caught" (not ok);
  let _, ok = retry_contract ~proves:(fun _ -> false) ~deadline:5. clauses in
  check "real sweep passes the retry mutant's case" ok

(* [?with_premises]: a piece left undecided alone is retried with the proved
   pieces of its clause as premises; here a retried piece is decided [Valid]
   when [solves] says so and stays undecided otherwise *)
let run_premises ?(sweep = L.quick_sweep) ~solves clauses =
  let asked = ref 0 and marked = ref [] in
  let result =
    sweep
      ~with_premises:(fun proved (i, k, p, retried) ->
        (i, k, p, retried || not (List.is_empty proved)))
      ~finish_started_clause:true
      ~past_deadline:(fun () -> false)
      ~pieces_of:(fun (i, ps) -> List.mapi ps ~f:(fun k p -> (i, k, p, false)))
      ~ask:(fun (i, k, p, retried) ->
        incr asked;
        match p.answer with
        | Valid -> `Valid
        | Invalid -> `Invalid (i, k)
        | Undecided -> if retried && solves then `Valid else `Timeout)
      ~mark_valid:(fun i -> marked := i :: !marked)
      ~on_piece:(fun _ _ -> ())
      ~on_refuted:(fun _ -> ())
      (List.mapi clauses ~f:(fun i ps -> (i, ps)))
  in
  (!asked, List.rev !marked, result)

(* the mutant of the retry: a clause is recorded once its retries were asked,
   whatever they answered *)
let premises_mutant ?retry_undecided:_ ?with_premises ~finish_started_clause ~past_deadline
    ~pieces_of ~ask ~mark_valid ~on_piece ~on_refuted clauses =
  ignore finish_started_clause;
  List.find_mapi clauses ~f:(fun i c ->
      if past_deadline () then None
      else
        let ps = pieces_of c in
        let rs = List.map ps ~f:(fun p -> on_piece i p; (p, ask p)) in
        match List.find_map rs ~f:(function _, `Invalid m -> Some m | _ -> None) with
        | Some m -> on_refuted i; Some (`Invalid m)
        | None ->
            let proved = List.filter_map rs ~f:(function p, `Valid -> Some p | _ -> None) in
            List.iter rs ~f:(function
              | _, `Valid -> ()
              | p, _ -> ignore (ask ((Option.value_exn with_premises) proved p)));
            mark_valid i;
            None)

let () =
  let v = { cost = 0.1; answer = Valid } and u = { cost = 0.5; answer = Undecided } in
  let x = { cost = 0.1; answer = Invalid } in
  let asked, marked, _ = run_premises ~solves:true [ [ v; u; v; u; v ] ] in
  check "premises: undecided pieces retried and the clause recorded"
    (asked = 7 && Poly.equal marked [ 0 ]);
  let _, marked, _ = run_premises ~solves:false [ [ v; u; v ] ] in
  check "premises: a retry left undecided does not record" (List.is_empty marked);
  let asked, marked, r = run_premises ~solves:true [ [ v; x; u ] ] in
  check "premises: a refutation stops before any retry"
    (asked = 2 && List.is_empty marked && Option.is_some r);
  let asked, marked, _ = run_premises ~solves:true [ [ u; u ] ] in
  check "premises: no proved sibling, no retry" (asked = 2 && List.is_empty marked);
  let _, _, base = run ~finish:true ~deadline:1e9 [ [ v; u; v ] ] in
  let _, marked0, _ = run ~finish:true ~deadline:1e9 [ [ v; u; v ] ] in
  check "premises off: unchanged" (Option.is_none base && List.is_empty marked0);
  let _, marked, _ =
    run_premises ~sweep:premises_mutant ~solves:false [ [ v; u; v ] ]
  in
  check "premises mutant caught" (not (List.is_empty marked))

let () =
  printf "quick_sweep_finish: %d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
