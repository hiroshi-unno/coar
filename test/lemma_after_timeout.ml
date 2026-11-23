(* The lemma route asked after a piece's first form that ran out of its budget
 * ([zero_unknown.lemmas (Lemmas after_form_timeout)];
 * [SeqInstantiation.first_proved_with ?on_timeout], [lemma_after_form_timeout]).
 * Forms are mocked: each is a name whose question answers a fixed verdict;
 * since [first_proved_with] asks formulas, a form is built as the boolean
 * variable of its name and the mock asker reads the name back.
 * What is held:
 *
 *   without the hook, every form is asked in order, as before;
 *   a piece some form proves before any timeout asks exactly the forms it
 *          asked without the hook, and never the attempt;
 *   after the first timeout the attempt is asked once, before the later
 *          forms; when it proves, no later form is asked; when it does not,
 *          the later forms are asked as before and the attempt is not asked
 *          again at a later timeout;
 *   with two passes, the attempt comes between the passes, only when a form
 *          was deferred;
 *   the verdict (proved or not) is the same with and without the hook
 *          whenever the attempt is truthful -- it proves only pieces some
 *          form, or the attempt itself, proves; [piece_proved] with the
 *          switch on asks the route at most once per piece.
 *
 *   dune build test/lemma_after_timeout.exe && ./_build/default/test/lemma_after_timeout.exe *)

open Core
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

(* a form as the formula [first_proved_with] asks: the boolean variable named
   after it, so that the asker can read the name back *)
let formula_of (name, _) =
  Some (Ast.LogicOld.Formula.of_bool_var (Ast.Ident.Tvar name))

let name_of phi =
  match Set.to_list (Ast.LogicOld.Formula.tvs_of phi) with
  | [ Ast.Ident.Tvar name ] -> name
  | _ -> failwith "name_of: not a mocked form"

(* forms are (name, verdict) pairs, a name always with the same verdict; the
   log records each question asked *)
let run ?second ?(attempt = None) forms =
  let log = ref [] in
  let verdict_of name = List.Assoc.find_exn forms ~equal:String.equal name in
  let ask phi =
    let name = name_of phi in
    log := name :: !log;
    verdict_of name
  in
  let on_timeout =
    Option.map attempt ~f:(fun proves () ->
        log := "ATTEMPT" :: !log;
        proves)
  in
  let second_pass =
    Option.map second ~f:(fun long ->
        ( (function `Timeout -> true | _ -> false),
          fun phi ->
            let name = name_of phi in
            log := (name ^ "-long") :: !log;
            List.Assoc.find_exn long ~equal:String.equal name ))
  in
  let r =
    Inst.first_proved_with ~force:formula_of ?second_pass ?on_timeout
      ~ask forms
  in
  (r, List.rev !log)

let () =
  let a = ("a", `Invalid) and t1 = ("t1", `Timeout) and b = ("b", `Valid)
  and t2 = ("t2", `Timeout) and c = ("c", `Unknown) in
  let forms = [ a; t1; b; t2; c ] in
  check "no hook: every form up to the proof, in order"
    (Stdlib.( = ) (run forms) (true, [ "a"; "t1"; "b" ]));
  check "a proof before any timeout: the same questions, no attempt"
    (Stdlib.( = )
       (run ~attempt:(Some true) [ a; b; t1 ])
       (run [ a; b; t1 ]));
  check "the attempt proves after the first timeout: no later form"
    (Stdlib.( = )
       (run ~attempt:(Some true) forms)
       (true, [ "a"; "t1"; "ATTEMPT" ]));
  check "the attempt fails: later forms as before, the attempt once"
    (Stdlib.( = )
       (run ~attempt:(Some false) [ a; t1; c; t2; c ])
       (false, [ "a"; "t1"; "ATTEMPT"; "c"; "t2"; "c" ]));
  check "the attempt fails, a later form proves"
    (Stdlib.( = )
       (run ~attempt:(Some false) forms)
       (true, [ "a"; "t1"; "ATTEMPT"; "b" ]));
  check "no timeout at all: no attempt"
    (Stdlib.( = )
       (run ~attempt:(Some true) [ a; c ])
       (false, [ "a"; "c" ]));
  (* two passes *)
  let long = [ ("t1", `Valid); ("t2", `Timeout) ] in
  check "two passes, no hook: first pass, then the deferred forms long"
    (Stdlib.( = )
       (run ~second:long [ a; t1; c; t2 ])
       (true, [ "a"; "t1"; "c"; "t2"; "t1-long" ]));
  check "two passes: the attempt between the passes"
    (Stdlib.( = )
       (run ~second:long ~attempt:(Some true) [ a; t1; c; t2 ])
       (true, [ "a"; "t1"; "c"; "t2"; "ATTEMPT" ]));
  check "two passes, nothing deferred: no attempt"
    (Stdlib.( = )
       (run ~second:long ~attempt:(Some true) [ a; c ])
       (false, [ "a"; "c" ]));
  (* verdicts agree with and without the hook for a truthful attempt: an
     attempt that proves only what the forms prove *)
  let all = [ `Valid; `Invalid; `Timeout; `Unknown ] in
  let rec lists n =
    if n = 0 then [ [] ]
    else
      List.concat_map (lists (n - 1)) ~f:(fun l ->
          List.map all ~f:(fun v -> v :: l))
  in
  let agree = ref true in
  List.iter (lists 4) ~f:(fun vs ->
      let forms = List.mapi vs ~f:(fun i v -> (sprintf "f%d" i, v)) in
      let truth = List.exists vs ~f:(Stdlib.( = ) `Valid) in
      let off = fst (run forms) in
      let on = fst (run ~attempt:(Some truth) forms) in
      if not (Bool.equal off on) then agree := false);
  check "256 form lists: a truthful attempt never changes the verdict" !agree;
  (* piece_proved asks the route at most once per piece *)
  let count = ref 0 in
  Inst.lemma_after_form_timeout := true;
  Inst.lemma_before_retry := false;
  Inst.lemma_application_prover :=
    Some
      (fun _ ->
        incr count;
        false);
  let piece = Ast.LogicOld.Formula.mk_true () in
  let forms =
    List.map [ t1; t2 ] ~f:(fun _ -> lazy (Some (Ast.LogicOld.Formula.mk_false ())))
  in
  let r = Inst.piece_proved ~piece ~ask:(fun _ -> `Timeout) forms in
  check "piece_proved: the route asked once though two forms ran out"
    ((not r) && !count = 1);
  count := 0;
  Inst.lemma_after_form_timeout := false;
  let r = Inst.piece_proved ~piece ~ask:(fun _ -> `Timeout) forms in
  check "piece_proved, switch off: the route asked once, at the end"
    ((not r) && !count = 1);
  Inst.lemma_application_prover := None;
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
