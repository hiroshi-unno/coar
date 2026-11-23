(* A form Z3 leaves undecided handed at once to the external prover
 * ([zero_unknown.external.cvc5_retry.on_undecided_form];
 * [SeqInstantiation.cvc5_on_undecided_form], [piece_proved],
 * [first_proved_with ?on_undecided]).  The forms' questions and the prover
 * are mocked: each form is a formula of its own size, whose question answers
 * a fixed verdict, and the prover proves a fixed set of forms.  What is held:
 *
 *   switch off: the forms are asked in order and the prover once, at the
 *          end, on the largest form (as before);
 *   switch on: the prover is asked right after each form whose question was
 *          a [`Timeout] or an [`Unknown _], never after an [`Invalid _], at
 *          most once per form; a proof stops the later forms; the last
 *          attempt does not ask a form already handed over, and asks the
 *          largest form when it was not;
 *   with the lemma route after a timeout, the prover is asked before it;
 *   with two passes, a form deferred by the first is handed once only;
 *   over every list of up to four forms, every verdict and every truthful
 *          prover: the switch-on result proves only pieces with a truly
 *          valid form, and proves every piece the switch-off result proves.
 *
 *   dune build test/cvc5_on_undecided.exe && ./_build/default/test/cvc5_on_undecided.exe *)

open Core
open Ast
open Ast.LogicOld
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

let int_s = T_int.SInt

(* a formula of [k] disjuncts, so that forms differ in size and identity *)
let formula k =
  Formula.or_of
    (List.init k ~f:(fun i ->
         Formula.mk_atom
           (T_int.mk_lt
              (Term.mk_var (Ident.Tvar "x") int_s)
              (T_int.mk_int (Z.of_int i)))))

(* forms: (name, size, verdict); [proves]: names the prover proves *)
let run ?(switch = true) ?(lemma = None) ?second ~proves forms =
  let log = ref [] in
  let table = List.map forms ~f:(fun (n, k, v) -> (formula k, n, v)) in
  let lookup f =
    List.find_map_exn table ~f:(fun (g, n, v) ->
        if phys_equal f g then Some (n, v) else None)
  in
  let ask f =
    let n, v = lookup f in
    log := ("ask " ^ n) :: !log;
    v
  in
  let second_pass =
    Option.map second ~f:(fun long ->
        ( (function `Timeout -> true | _ -> false),
          fun f ->
            let n, _ = lookup f in
            log := ("long " ^ n) :: !log;
            List.Assoc.find_exn long ~equal:String.equal n ))
  in
  Inst.cvc5_on_undecided_form := switch;
  Inst.undecided_piece_prover :=
    Some
      (fun f ->
        let n, _ = lookup f in
        log := ("prove " ^ n) :: !log;
        List.mem proves n ~equal:String.equal);
  (match lemma with
  | None ->
      Inst.lemma_after_form_timeout := false;
      Inst.lemma_application_prover := None
  | Some r ->
      Inst.lemma_after_form_timeout := true;
      Inst.lemma_before_retry := false;
      Inst.lemma_application_prover :=
        Some
          (fun _ ->
            log := "lemma" :: !log;
            r));
  let lazies = List.map table ~f:(fun (g, _, _) -> Lazy.from_val (Some g)) in
  let r =
    Inst.piece_proved ?second_pass ~piece:(Formula.mk_true ()) ~ask lazies
  in
  Inst.cvc5_on_undecided_form := false;
  Inst.undecided_piece_prover := None;
  Inst.lemma_application_prover := None;
  Inst.lemma_after_form_timeout := false;
  (r, List.rev !log)

let eq a b = Stdlib.( = ) a b

let () =
  let t1 = ("t1", 3, `Timeout)
  and u = ("u", 2, `Unknown "refused")
  and i = ("i", 5, `Invalid ())
  and v = ("v", 1, `Valid) in
  check "off: forms in order, the prover once on the largest at the end"
    (eq
       (run ~switch:false ~proves:[] [ t1; u; i ])
       (false, [ "ask t1"; "ask u"; "ask i"; "prove i" ]));
  check "on: each undecided form handed at once, an invalid one never"
    (eq
       (run ~proves:[] [ t1; u; i ])
       (false, [ "ask t1"; "prove t1"; "ask u"; "prove u"; "ask i"; "prove i" ]));
  check "on: the largest form handed already is not asked again"
    (eq
       (run ~proves:[] [ ("big", 9, `Timeout); u ])
       (false, [ "ask big"; "prove big"; "ask u"; "prove u" ]));
  check "on: a proof by the prover stops the later forms"
    (eq
       (run ~proves:[ "u" ] [ t1; u; i; v ])
       (true, [ "ask t1"; "prove t1"; "ask u"; "prove u" ]));
  check "on: a valid form needs no prover"
    (eq (run ~proves:[] [ v; t1 ]) (true, [ "ask v" ]));
  check "on: the prover before the lemma route after a timeout"
    (eq
       (run ~lemma:(Some false) ~proves:[] [ t1; u ])
       (false, [ "ask t1"; "prove t1"; "lemma"; "ask u"; "prove u" ]));
  check "off: the lemma route after a timeout, the prover last"
    (eq
       (run ~switch:false ~lemma:(Some false) ~proves:[] [ t1; u ])
       (false, [ "ask t1"; "lemma"; "ask u"; "prove t1" ]));
  check "two passes: a deferred form handed once only"
    (eq
       (run ~second:[ ("t1", `Timeout) ] ~proves:[] [ t1; u ])
       (false, [ "ask t1"; "prove t1"; "ask u"; "prove u"; "long t1" ]));
  check "two passes: the prover proves before the long pass"
    (eq
       (run ~second:[ ("t1", `Valid) ] ~proves:[ "t1" ] [ t1; u ])
       (true, [ "ask t1"; "prove t1" ]));
  (* every list of up to four forms: each form truly valid or not; a valid
     form's question answers valid, timeout or unknown; an invalid one's
     invalid, timeout or unknown; the prover proves some of the valid ones *)
  let sound = ref true and monotone = ref true and once = ref true in
  let rec lists n =
    if n = 0 then [ [] ]
    else
      List.concat_map (lists (n - 1)) ~f:(fun l ->
          List.concat_map
            [
              (true, `Valid, false);
              (true, `Timeout, false);
              (true, `Timeout, true);
              (true, `Unknown "r", true);
              (false, `Invalid (), false);
              (false, `Timeout, false);
              (false, `Unknown "r", false);
            ]
            ~f:(fun x -> [ x :: l ]))
  in
  let cases = List.concat_map [ 1; 2; 3; 4 ] ~f:lists in
  List.iter cases ~f:(fun l ->
      let forms =
        List.mapi l ~f:(fun k (_, v, _) -> (sprintf "f%d" k, k + 1, v))
      in
      let proves =
        List.filter_mapi l ~f:(fun k (_, _, p) ->
            if p then Some (sprintf "f%d" k) else None)
      in
      let truly = List.exists l ~f:(fun (t, _, _) -> t) in
      let on, log = run ~proves forms in
      let off, _ = run ~switch:false ~proves forms in
      if on && not truly then sound := false;
      if off && not on then monotone := false;
      let proved = List.filter log ~f:(String.is_prefix ~prefix:"prove ") in
      if
        List.contains_dup proved ~compare:String.compare
      then once := false);
  check
    (sprintf "%d form lists: the switch proves only pieces with a valid form"
       (List.length cases))
    !sound;
  check "the same lists: every piece proved off is proved on" !monotone;
  check "the same lists: no form handed to the prover twice" !once;
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
