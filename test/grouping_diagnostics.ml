open Core

module Inst = PCSatCommon.SeqInstantiation

let workers = 4
let iterations = 20_000
let pieces_per_question = 2

let fail fmt = Printf.ksprintf failwith fmt

let () =
  let before = Inst.grouping_diagnostics () in
  let start = Atomic.make false in
  let completed = Atomic.make 0 in
  let worker () =
    while not (Atomic.get start) do
      Domain.cpu_relax ()
    done;
    for _ = 1 to iterations do
      Inst.increment_group_questions_asked ();
      Inst.record_group_question_proved pieces_per_question;
      Inst.increment_lead_forms_pieces_proved ();
      Inst.increment_lead_forms_unasked_proved ();
      Inst.increment_lead_forms_open_gated_groups ()
    done;
    Atomic.incr completed
  in
  let domains = List.init workers ~f:(fun _ -> Domain.spawn worker) in
  Atomic.set start true;
  let rec observe () =
    let s = Inst.grouping_diagnostics () in
    let proved_delta = s.questions_proved - before.questions_proved in
    let pieces_delta = s.pieces_proved - before.pieces_proved in
    if pieces_delta <> pieces_per_question * proved_delta then
      fail "torn snapshot: proved=%d pieces=%d" proved_delta pieces_delta;
    if Atomic.get completed < workers then observe ()
  in
  observe ();
  List.iter domains ~f:Domain.join;
  let after = Inst.grouping_diagnostics () in
  let expected = workers * iterations in
  let check name before_value after_value multiplier =
    let got = after_value - before_value in
    let wanted = multiplier * expected in
    if got <> wanted then fail "%s: got %d, expected %d" name got wanted
  in
  check "questions asked" before.questions_asked after.questions_asked 1;
  check "questions proved" before.questions_proved after.questions_proved 1;
  check "pieces proved" before.pieces_proved after.pieces_proved pieces_per_question;
  check "pieces proved before grouping" before.pieces_proved_before_grouping
    after.pieces_proved_before_grouping 1;
  check "pieces proved outside group" before.pieces_proved_outside_group
    after.pieces_proved_outside_group 1;
  check "open gated groups" before.open_gated_groups after.open_gated_groups 1;
  printf "OK: %d concurrent grouping-diagnostic updates, coherent snapshots\n"
    expected
