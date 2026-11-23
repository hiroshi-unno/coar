(* Does MuStrat's stall rule keep an expired last refinement form out of the
   count of failed refinements?

   Under [bound_last_refinement] the last form of a refinement is asked under
   the check's budget.  When that budget expires the side passes the turn with
   its check budget doubled, and the expiry must not count as a failed
   refinement: only two refinements in a row that returned unsolved (or
   unchanged) answer [unknown].  [StallRule] is the rule the turn loop applies
   to both outcomes.

   Checked: the single steps (an expiry leaves the count, a failure adds one,
   only an expiry doubles the budget), and every sequence of up to eight turn
   outcomes -- refined (resets the count), failed, expired -- run through the
   rule against an independent reference: delete the expiries, then the run
   gives up at the second of two failures with no refinement between them.
   The reference also fixes where the run stops, and the number of doublings
   must equal the number of expiries before it.  A mutant that counts an
   expiry as a failure (the behaviour before the rule) is told apart. *)

open Core
module R = MuStrat.Solver.StallRule

type event = Refined | Failed | Expired

let str_of = function Refined -> "R" | Failed -> "F" | Expired -> "E"

(* the rule as the turn loop applies it: [Some i] when the run answers
   [unknown] at event [i], and the number of budget doublings before that *)
let run ~after events =
  let rec go i stalls doublings = function
    | [] -> (None, doublings)
    | Refined :: rest -> go (i + 1) 0 doublings rest
    | (Failed | Expired) :: rest as l ->
        let failure =
          match List.hd_exn l with
          | Failed -> R.Refinement_failed
          | _ -> R.Last_form_expired
        in
        let stalls = after ~stalls failure in
        let doublings =
          if R.doubles_budget failure then doublings + 1 else doublings
        in
        if R.gives_up stalls then (Some i, doublings)
        else go (i + 1) stalls doublings rest
  in
  go 0 0 0 events

(* independent reference: the first failure that follows another failure
   with only expiries between them *)
let reference events =
  let rec go i prev_failed = function
    | [] -> None
    | Refined :: rest -> go (i + 1) false rest
    | Expired :: rest -> go (i + 1) prev_failed rest
    | Failed :: rest -> if prev_failed then Some i else go (i + 1) true rest
  in
  let stop = go 0 false events in
  let upto = match stop with None -> List.length events | Some i -> i in
  let expiries =
    List.count (List.take events upto) ~f:(function
      | Expired -> true
      | _ -> false)
  in
  (stop, expiries)

let rec seqs k =
  if k = 0 then [ [] ]
  else
    [] :: List.concat_map (seqs (k - 1)) ~f:(fun l ->
        List.map [ Refined; Failed; Expired ] ~f:(fun e -> e :: l))
    |> List.dedup_and_sort ~compare:Stdlib.compare

let () =
  let checked = ref 0 and failed = ref 0 in
  let fail msg =
    incr failed;
    if !failed <= 5 then printf "FAIL %s\n" msg
  in
  (* single steps *)
  for stalls = 0 to 3 do
    incr checked;
    if R.after ~stalls R.Last_form_expired <> stalls then
      fail (sprintf "expiry changed the count at %d" stalls);
    incr checked;
    if R.after ~stalls R.Refinement_failed <> stalls + 1 then
      fail (sprintf "failure did not add one at %d" stalls);
    incr checked;
    if
      Bool.( <> )
        (R.gives_up (R.after ~stalls R.Last_form_expired))
        (R.gives_up stalls)
    then fail (sprintf "expiry decided the end at %d" stalls)
  done;
  incr checked;
  if not (R.doubles_budget R.Last_form_expired) then
    fail "expiry does not double the budget";
  incr checked;
  if R.doubles_budget R.Refinement_failed then
    fail "failure doubles the budget";
  (* every sequence of outcomes *)
  List.iter (seqs 8) ~f:(fun events ->
      incr checked;
      let got = run ~after:R.after events in
      let want = reference events in
      if not (Stdlib.( = ) got want) then
        fail
          (sprintf "%s: got stop %s, %d doubling(s); want stop %s, %d"
             (String.concat (List.map events ~f:str_of))
             (Option.value_map (fst got) ~default:"none" ~f:Int.to_string)
             (snd got)
             (Option.value_map (fst want) ~default:"none" ~f:Int.to_string)
             (snd want)));
  (* mutation check: counting an expiry as a failure ends "FEF" at the
     expiry, which the reference does not *)
  let mutant ~stalls _ = stalls + 1 in
  let caught =
    List.exists (seqs 4) ~f:(fun events ->
        not
          (Option.equal Int.equal
             (fst (run ~after:mutant events))
             (fst (reference events))))
  in
  printf "mustrat_stall_rule: %d checked, %d failed, mutant %s\n" !checked
    !failed
    (if caught then "caught" else "NOT caught");
  if !failed > 0 || not caught then exit 1
