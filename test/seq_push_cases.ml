(* Two forms of the zero-unknown verdict's sequence instantiation, each behind
 * its own switch (both off by default), and the lazy plain form (on by default):
 *
 * - the pushed chain-focused forms (SeqInstantiation.chain_focus_push_witnesses,
 *   [chain_focus_forms_of ~pushed_only:true], asked first among a piece's
 *   forms): a positive existential over several histories,
 *     exists s acc. q(a, s, c) /\ len acc = len s + 1 /\ acc[len s] = r
 *                  /\ acc[0] = h0[0]
 *   beside premises q(a, s0, b), q(b, unit e, c), len h0 = len s0 + 1 and a
 *   decoy history s1, h1 (len h1 = len s1 + 1, q(a, s1, b)), is instantiated
 *   at s := s0 ++ unit e (the chain pair) and acc := h0 ++ unit r (the
 *   history whose length the premises tie to s0, read at [len s]);
 * - the index cases (SeqInstantiation.case_split_index_forms,
 *   [prove_by_index_cases]): a form reading (h ++ unit e)[k] is asked as
 *   the three cases of k against len h.
 *
 * Checked:
 *   - push off: no form asked holds the pushed witness; push on: the first
 *     form asked binds no sequence and holds both witnesses, and the forms
 *     asked with the switch off follow in the same order;
 *   - each pushed form implies its piece (asked of Z3: form => the piece with
 *     its existential replaced by its instances at the offered witnesses,
 *     which implies the piece by existential introduction);
 *     on the valid piece the first pushed form is proved by Z3, and on an
 *     invalid twin (the step's premise q(b, unit e, c) dropped) no pushed
 *     form is;
 *   - a piece whose existential's other binder is read at no length gets no
 *     pushed form;
 *   - index cases: the candidate (k, h) is found (and a read at k + 1, when
 *     there is one, first); the three questions are
 *     phi \/ k >= len h, phi \/ k != len h, phi \/ k <= len h, each implied
 *     by phi, and their conjunction implies phi (asked of Z3); with Z3 as
 *     the oracle a valid form is proved by cases and an invalid twin is not;
 *     with the switch off [piece_proved] asks no case question, and with it
 *     on a case left undecided ends the piece's case questions (a refuted
 *     case does not);
 *   - each case question is equivalent to phi \/ lit (Z3, both ways) on a
 *     form with a length equation, a visited prefix and a read to simplify,
 *     and subst_length_equations is equivalent to its input;
 *   - the coordinator configuration reaches all three switches (shipped: push
 *     and cases off, lazy plain on);
 *   - lazy_plain_form: listing builds no plain instantiation, and the forms
 *     forced in order are those of the switch off (equal or equivalent);
 *   - the case budget (SeqInstantiation.index_case_ask): case questions go
 *     to the short asker and whole forms to the piece's own; an undecided
 *     short case ends the piece's cases, a refuted one does not; a proof by
 *     cases needs three proofs from it; the switch setter clears it;
 *   - the size criterion (SeqInstantiation.index_case_max_size_ratio): a form
 *     whose case questions keep most of its size asks no case question and
 *     is asked whole, one whose cases shrink is still proved by its three
 *     cases (and its invalid twin not), off asks the cases as before, and the
 *     configuration field reaches the switch and the setter resets it.
 *
 * Run from the repository root (it loads ./config/pcsat/coordinator/tbq_ar.json).
 *
 * Build and run with
 *   dune build test/seq_push_cases.exe && ./_build/default/test/seq_push_cases.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

(* [Coordinator.LadderSwitches.set] installs the switches into this domain's
   policies, which then take precedence over the process-wide fallback refs:
   a switch it set is read through the policy, and the blocks that drive the
   refs directly run with no policy installed *)
let cand field fallback = Inst.configured_candidate field fallback

let clear_policies () =
  Domain.DLS.set Inst.candidate_policy_key None;
  Domain.DLS.set Inst.index_case_ask_key None;
  Domain.DLS.set Inst.proof_route_policy_key None

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let fenv = Map.Poly.empty

let sat q =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ q ] with
  | `Unsat -> Some false
  | `Sat _ -> Some true
  | _ -> None

let is_valid phi = Stdlib.( = ) (sat (Formula.mk_neg phi)) (Some false)

let valid what phi =
  match sat (Formula.mk_neg phi) with
  | Some false -> incr ok
  | Some true ->
      incr bad;
      printf "FAIL %s: not valid\n" what
  | None ->
      incr undecided;
      printf "UNDECIDED %s\n" what

let se = T_int.SInt
let si = T_seq.SSeq se
let st = T_int.SInt
let svar n = Term.mk_var (Ident.Tvar n) si
let ivar n = Term.mk_var (Ident.Tvar n) st
let cat a b = T_seq.mk_concat se a b
let unit e = T_seq.mk_unit se e
let len s = T_seq.mk_len se s
let nth s i = T_seq.mk_nth se s i
let one = T_int.one ()
let zero = T_int.zero ()

let q =
  Term.mk_var (Ident.Tvar "q")
    (T_array.mk_array_sort st
       (T_array.mk_array_sort si (T_array.mk_array_sort st T_bool.SBool)))

let app a s b = T_array.mk_select_app q [ a; s; b ]
let holds a s b = Formula.eq (app a s b) (T_bool.mk_true ())
let fails a s b = Formula.eq (app a s b) (T_bool.mk_false ())
let a = ivar "a" and b = ivar "b" and c = ivar "c" and e = ivar "e" and r = ivar "r"
let s0 = svar "s0" and s1 = svar "s1" and h0 = svar "h0" and h1 = svar "h1"

(* the negated transitivity law, as a piece writes a premise law *)
let not_law =
  let l0 = Ident.Tvar "l0" and l1 = Ident.Tvar "l1" and l2 = Ident.Tvar "l2" in
  let u = Ident.Tvar "lu" and v = Ident.Tvar "lv" in
  let iv x = Term.mk_var x st and sv x = Term.mk_var x si in
  Formula.mk_exists
    [ (l0, st); (u, si); (l1, st); (v, si); (l2, st) ]
    (Formula.and_of
       [
         fails (iv l0) (cat (sv u) (sv v)) (iv l2);
         holds (iv l0) (sv u) (iv l1);
         holds (iv l1) (sv v) (iv l2);
       ])

let ws = Ident.Tvar "ws" and wacc = Ident.Tvar "wacc"
let vs = Term.mk_var ws si and vacc = Term.mk_var wacc si

let goal ~read_last =
  Formula.mk_exists
    [ (ws, si); (wacc, si) ]
    (Formula.and_of
       ([
          holds a vs c;
          Formula.eq (len vacc) (T_int.mk_add (len vs) one);
          Formula.eq (nth vacc zero) (nth h0 zero);
        ]
       @ if read_last then [ Formula.eq r (nth vacc (len vs)) ] else []))

let premises ~step =
  [ fails a s0 b ]
  @ (if step then [ fails b (unit e) c ] else [])
  @ [
      not_law;
      Formula.neq (len h0) (T_int.mk_add (len s0) one);
      fails a s1 b;
      Formula.neq (len h1) (T_int.mk_add (len s1) one);
    ]

let piece = Formula.or_of (premises ~step:true @ [ goal ~read_last:true ])
let twin = Formula.or_of (premises ~step:false @ [ goal ~read_last:true ])
let no_read = Formula.or_of (premises ~step:true @ [ goal ~read_last:false ])
let pushed_acc = cat h0 (unit r)
let pushed_s = cat s0 (unit e)

let mentions t phi =
  Set.mem (Formula.filtered_terms_of phi ~f:(fun u -> Stdlib.( = ) u t)) t

let rec binds_seq = function
  | Formula.Bind (_, senv, body, _) ->
      List.exists senv ~f:(fun (_, s) -> Stdlib.( = ) s si) || binds_seq body
  | Formula.BinaryOp (_, p, q, _) -> binds_seq p || binds_seq q
  | Formula.UnaryOp (_, p, _) -> binds_seq p
  | _ -> false

(* every form [prove_valid] asks, the stub answering undecided *)
let asked ~push phi =
  Inst.chain_focus_forms := true;
  Inst.chain_focus_push_witnesses := push;
  let acc = ref [] in
  let _ =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        acc := f :: !acc;
        `Undecided)
      [ phi ]
  in
  Inst.chain_focus_forms := false;
  Inst.chain_focus_push_witnesses := false;
  List.rev !acc

let pushed_forms phi =
  Inst.chain_focus_push_witnesses := true;
  let fs =
    List.map (Inst.chain_focus_forms_of ~pushed_only:true phi) ~f:Lazy.force
  in
  Inst.chain_focus_push_witnesses := false;
  fs

let () =
  (* the switch off: no pushed witness asked, and no pushed form offered *)
  let off = asked ~push:false piece in
  check "push off: no form holds h0 ++ unit r"
    (not (List.exists off ~f:(mentions pushed_acc)));
  check "push off: no pushed form"
    (List.is_empty (Inst.chain_focus_forms_of ~pushed_only:true piece));
  (* the switch on: the pushed forms first, then the forms asked without it *)
  let on = asked ~push:true piece in
  let pushed = pushed_forms piece in
  check "push on: pushed forms offered" (not (List.is_empty pushed));
  (match on with
  | first :: _ ->
      check "push on: first form holds h0 ++ unit r" (mentions pushed_acc first);
      check "push on: first form holds s0 ++ unit e" (mentions pushed_s first);
      check "push on: first form binds no sequence" (not (binds_seq first))
  | [] -> check "push on: something asked" false);
  let n = List.length pushed in
  check "push on: the forms asked off follow"
    (List.length on >= n + List.length off);
  (* each pushed form implies the piece: asked against the piece with its
     existential replaced by the disjunction of its instances at the two
     witness tuples the chain pairs offer, which implies the piece by
     existential introduction (the solver leaves the implication with the
     existential itself undecided) *)
  let instances ~step =
    Formula.or_of
      (premises ~step
      @ List.map
          [ (pushed_s, pushed_acc); (cat s1 (unit e), cat h1 (unit r)) ]
          ~f:(fun (ts, tacc) ->
            match goal ~read_last:true with
            | Formula.Bind (_, _, body, _) ->
                Formula.subst
                  (Map.Poly.of_alist_exn [ (ws, ts); (wacc, tacc) ])
                  body
            | f -> f))
  in
  List.iteri pushed ~f:(fun k f ->
      valid
        (sprintf "pushed form %d implies the piece" k)
        (Formula.mk_imply f (instances ~step:true)));
  (match pushed with
  | f :: _ -> valid "first pushed form proved on the valid piece" f
  | [] -> ());
  (* the invalid twin: no pushed form proved *)
  List.iteri (pushed_forms twin) ~f:(fun k f ->
      check (sprintf "twin: pushed form %d not proved" k) (not (is_valid f));
      valid (sprintf "twin: pushed form %d implies the twin" k)
        (Formula.mk_imply f (instances ~step:false)));
  (* no length read of the other binder: no pushed form *)
  check "no read at len s: no pushed form" (List.is_empty (pushed_forms no_read))

(* the index cases *)
let k = ivar "k" and g = svar "g" and h = svar "h"
let ext = cat h (unit e)

let cases_phi ~last =
  Formula.or_of
    ([
       Formula.lt k zero;
       Formula.gt k (len h);
       Formula.neq (len g) (T_int.mk_add (len h) one);
     ]
    @ (if last then [ Formula.neq (nth g (len h)) e ] else [])
    @ [
        Formula.mk_and (Formula.lt k (len h)) (Formula.neq (nth g k) (nth h k));
        Formula.eq (nth ext k) (nth g k);
      ])

let () =
  (* a read at k + 1 is offered before the read at k *)
  let k1 = T_int.mk_add k one in
  (match
     Inst.index_split_candidates
       (Formula.or_of
          [ cases_phi ~last:true; Formula.eq (nth ext k1) (nth g k1) ])
   with
  | (i, _) :: _ -> check "cases: k + 1 first" (Stdlib.( = ) i k1)
  | [] -> check "cases: a candidate with k + 1" false);
  let phi = cases_phi ~last:true in
  (match Inst.index_split_candidates phi with
  | (i, u) :: _ ->
      check "cases: index k" (Stdlib.( = ) i k);
      check "cases: prefix h" (Stdlib.( = ) u h)
  | [] -> check "cases: a candidate" false);
  let questions = ref [] in
  let _ =
    Inst.prove_by_index_cases
      ~ask:(fun f ->
        questions := f :: !questions;
        `Valid)
      phi
  in
  let qs = List.rev !questions in
  check "cases: three questions" (List.length qs = 3);
  List.iteri qs ~f:(fun i f ->
      valid (sprintf "cases: question %d implied by the form" i) (Formula.mk_imply phi f));
  valid "cases: the questions together imply the form"
    (Formula.mk_imply (Formula.and_of qs) phi);
  let z3_ask f = if is_valid f then `Valid else `Undecided in
  check "cases: valid form proved by cases" (Inst.prove_by_index_cases ~ask:z3_ask phi);
  check "cases: invalid twin not proved"
    (not (Inst.prove_by_index_cases ~ask:z3_ask (cases_phi ~last:false)));
  (* the switch off: piece_proved asks the form only *)
  Inst.case_split_index_forms := false;
  let n = ref 0 in
  let _ =
    Inst.piece_proved
      ~ask:(fun _ ->
        incr n;
        `Undecided)
      [ Lazy.from_val (Some phi) ]
  in
  check "cases off: one question" (!n = 1);
  Inst.case_split_index_forms := true;
  let n = ref 0 in
  let _ =
    Inst.piece_proved
      ~ask:(fun _ ->
        incr n;
        `Undecided)
      [ Lazy.from_val (Some phi) ]
  in
  Inst.case_split_index_forms := false;
  check "cases on: the first case, then the form" (!n = 2);
  (* two forms with a candidate each: a case left undecided stops the case
     questions of the piece (the second form asked only whole), while a case
     refuted does not *)
  let count answer =
    Inst.case_split_index_forms := true;
    let n = ref 0 in
    let _ =
      Inst.piece_proved
        ~ask:(fun _ ->
          incr n;
          answer)
        [ Lazy.from_val (Some phi); Lazy.from_val (Some phi) ]
    in
    Inst.case_split_index_forms := false;
    !n
  in
  check "cases on: an undecided case stops the piece's cases"
    (count `Undecided = 3);
  check "cases on: a refuted case does not" (count (`Invalid ()) = 4)

(* the case questions are exact: each is equivalent to [phi \/ lit] in every
   model (asked of Z3 both ways), on a form whose case simplification has
   something to do -- a length the premises equate ([len g != len h + 1]
   written over [len h] in the other disjuncts), a visited prefix of the
   extended history ([extract (h ++ unit e) 0 (k + 1)], split on where it
   ends) and a read [(h ++ unit e)[k]]; and [subst_length_equations] alone is
   equivalent to its input.  The equivalence test can fail: [phi \/ lit] is
   not equivalent to [phi] for the case that [phi] does not already hold. *)
let () =
  let k1 = T_int.mk_add k one in
  let pre = T_seq.mk_extract se ext zero k1 in
  let phi =
    Formula.or_of
      [
        Formula.lt k zero;
        Formula.geq k (len h);
        Formula.neq (len g) (T_int.mk_add (len h) one);
        Formula.neq (T_seq.mk_extract se g zero k1) pre;
        Formula.eq (nth ext k) (nth g k);
        Formula.eq (len pre) (T_int.mk_add k one);
      ]
  in
  let iff a b = Formula.mk_and (Formula.mk_imply a b) (Formula.mk_imply b a) in
  valid "subst_length_equations is equivalent to its input"
    (iff phi (Inst.subst_length_equations phi));
  List.iteri
    [ T_int.mk_geq k (len h); T_bool.mk_neq k (len h); T_int.mk_leq k (len h) ]
    ~f:(fun i lit ->
      let plain = Formula.mk_or phi (Formula.mk_atom lit) in
      valid (sprintf "case %d: the case form is equivalent to phi \\/ lit" i)
        (iff plain (Inst.case_form phi lit)));
  let twin =
    Formula.or_of
      [ Formula.lt k zero; Formula.eq (nth ext k) (nth g k) ]
  in
  check "the equivalence test can fail (phi \\/ k >= len h vs phi)"
    (not
       (is_valid
          (iff twin
             (Formula.mk_or twin (Formula.mk_atom (T_int.mk_geq k (len h)))))))

(* the configuration reaches the switches: the shipped coordinator
   configuration leaves both off, and setting its fields turns both on *)
let () =
  let module Coord = Coordination.Coordinator in
  let ladder =
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "the coordinator configuration did not load as an instance"
    | Error e -> failwith (Error.to_string_hum e)
  in
  Coord.LadderSwitches.set ladder;
  check "shipped configuration: push on" (cand (fun p -> p.Inst.cfg_chain_focus_push_witnesses) Inst.chain_focus_push_witnesses);
  check "shipped configuration: cases on" (cand (fun p -> p.Inst.cfg_case_split_index_forms) Inst.case_split_index_forms);
  check "shipped configuration: lazy plain on" (cand (fun p -> p.Inst.cfg_lazy_plain_form) Inst.lazy_plain_form);
  Coord.LadderSwitches.set
    {
      ladder with
      zero_unknown =
        {
          ladder.zero_unknown with
          chains =
            {
              ladder.zero_unknown.chains with
              focus =
                {
                  ladder.zero_unknown.chains.focus with
                  push_witnesses = true;
                };
            };
          case_split_index = (match ladder.zero_unknown.case_split_index with No_index_cases -> Index_cases { budget_ms = None; max_size_ratio = Some 0.5 } | c -> c);
          seq_instantiation =
            {
              ladder.zero_unknown.seq_instantiation with
              lazy_plain_form = true;
            };
        };
    };
  check "fields set: push on" (cand (fun p -> p.Inst.cfg_chain_focus_push_witnesses) Inst.chain_focus_push_witnesses);
  check "fields set: lazy plain on" (cand (fun p -> p.Inst.cfg_lazy_plain_form) Inst.lazy_plain_form);
  check "fields set: cases on" (cand (fun p -> p.Inst.cfg_case_split_index_forms) Inst.case_split_index_forms);
  Coord.LadderSwitches.set ladder;
  check "set back: push on, cases on, lazy plain on"
    ((cand (fun p -> p.Inst.cfg_chain_focus_push_witnesses) Inst.chain_focus_push_witnesses)
    && (cand (fun p -> p.Inst.cfg_case_split_index_forms) Inst.case_split_index_forms)
    && (cand (fun p -> p.Inst.cfg_lazy_plain_form) Inst.lazy_plain_form));
  (* the shipped switches must not leak into the blocks below, which set
     what they test themselves *)
  clear_policies ();
  Inst.index_case_max_size_ratio := None

(* the lazy plain form ([lazy_plain_form]): listing a piece's forms with
   the switch on builds no plain instantiation (no "seq" instantiation
   event is observed while listing, where the switch off observes one),
   and the forms, forced in order, are the forms the switch off gives,
   each equivalent to its counterpart (asked of Z3 both ways; equal
   whenever the fresh names drawn agree) *)
let () =
  let seq_events = ref 0 in
  Inst.census :=
    Some (fun step _ _ -> if String.equal step "seq" then incr seq_events);
  let listed ~lazy_plain phi =
    Inst.lazy_plain_form := lazy_plain;
    seq_events := 0;
    let forms = Inst.piece_forms phi in
    let n = !seq_events in
    let forced = List.map forms ~f:Lazy.force in
    Inst.lazy_plain_form := false;
    (n, forced)
  in
  let iff a b = Formula.mk_and (Formula.mk_imply a b) (Formula.mk_imply b a) in
  List.iter [ ("piece", piece); ("twin", twin) ] ~f:(fun (name, phi) ->
      let n_off, off = listed ~lazy_plain:false phi in
      let n_on, on = listed ~lazy_plain:true phi in
      check (name ^ ": eager listing instantiates") (n_off > 0);
      check (name ^ ": lazy listing builds no plain instantiation") (n_on = 0);
      check (name ^ ": the same number of forms")
        (List.length off = List.length on);
      List.iteri (List.zip_exn off on |> fun l -> List.take l 8) ~f:(fun i -> function
        | Some a, Some b ->
            if not (Stdlib.( = ) a b) then
              valid (sprintf "%s: form %d equivalent" name i) (iff a b)
            else incr ok
        | None, None -> incr ok
        | _ -> check (sprintf "%s: form %d built alike" name i) false));
  Inst.census := None

(* the case budget ([index_case_ask], set by the coordinator from
   [zero_unknown.case_split_index (Index_cases budget_ms)]): with a short asker set, every
   case question goes to it and only the whole forms to the piece's own
   [ask]; a case it leaves undecided ends the piece's case questions (the
   forms then asked whole by [ask]), one it refutes does not; a proof by
   cases needs three [`Valid] answers from it (an always-undecided short
   asker proves nothing by cases, a Z3-backed one proves the valid form and
   not its invalid twin); and resetting the switches clears it *)
let () =
  let phi = cases_phi ~last:true in
  let run ~short ~long forms =
    let n_short = ref 0 and n_long = ref 0 in
    (* no last-resort prover: an earlier block's configuration may have set
       one, and it would prove the valid form after every question here *)
    Inst.undecided_piece_prover := None;
    Inst.case_split_index_forms := true;
    Inst.index_case_ask :=
      Some
        (fun f ->
          incr n_short;
          short f);
    let proved =
      Inst.piece_proved
        ~ask:(fun f ->
          incr n_long;
          long f)
        (List.map forms ~f:(fun f -> Lazy.from_val (Some f)))
    in
    Inst.case_split_index_forms := false;
    Inst.index_case_ask := None;
    (proved, !n_short, !n_long)
  in
  let proved, s, l = run ~short:(fun _ -> `Valid) ~long:(fun _ -> `Undecided) [ phi ] in
  check "case budget: three short case questions prove the form, none whole"
    (proved && s = 3 && l = 0);
  let proved, s, l =
    run ~short:(fun _ -> `Undecided) ~long:(fun _ -> `Undecided) [ phi; phi ]
  in
  check "case budget: an undecided short case stops the cases, forms asked whole"
    ((not proved) && s = 1 && l = 2);
  let proved, s, l =
    run ~short:(fun _ -> `Undecided) ~long:(fun _ -> `Valid) [ phi ]
  in
  check "case budget: the whole form still proves after an undecided case"
    (proved && s = 1 && l = 1);
  let proved, s, l =
    run ~short:(fun _ -> `Invalid ()) ~long:(fun _ -> `Undecided) [ phi; phi ]
  in
  check "case budget: a refuted short case does not stop the next form's cases"
    ((not proved) && s = 2 && l = 2);
  let z3_short f = if is_valid f then `Valid else `Undecided in
  let proved, _, l = run ~short:z3_short ~long:(fun _ -> `Undecided) [ phi ] in
  check "case budget: Z3 short asker proves the valid form by cases"
    (proved && l = 0);
  let proved, _, _ =
    run ~short:z3_short ~long:(fun _ -> `Undecided) [ cases_phi ~last:false ]
  in
  check "case budget: Z3 short asker does not prove the invalid twin"
    (not proved);
  (* the configuration: absent from the shipped file, so [None]; and the
     switch setter clears an asker a ladder left behind *)
  let module Coord = Coordination.Coordinator in
  let ladder =
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "the coordinator configuration did not load as an instance"
    | Error e -> failwith (Error.to_string_hum e)
  in
  check "case budget: shipped configuration has none"
    (Option.is_none (Coordination.ZeroUnknownConfig.Switch.case_split_index_budget ladder.zero_unknown));
  Inst.index_case_ask := Some (fun _ -> `Valid);
  Coord.LadderSwitches.set
    {
      ladder with
      zero_unknown =
        {
          ladder.zero_unknown with
          case_split_index =
            (match ladder.zero_unknown.case_split_index with
            | Index_cases r -> Index_cases { r with budget_ms = Some 3000 }
            | No_index_cases -> No_index_cases);
        };
    };
  check "case budget: the switch setter clears a left-over asker"
    (Option.is_none (Inst.index_case_ask_here ()));
  clear_policies ();
  Inst.index_case_ask := None

(* the size criterion ([index_case_max_size_ratio], set by the coordinator
   from [zero_unknown.case_split_index (Index_cases max_size_ratio)]): a form padded
   with disjuncts the case decides nothing about, so that its case questions
   keep most of its size, asks no case question and is asked whole once; the
   unpadded form, whose cases shrink, is still proved by its three cases with
   no whole question; with the ratio off the padded form is asked by cases as
   before; and the configuration reaches the ref and the setter resets it.
   The ratio is taken between the two forms' largest case-to-form size
   ratios, which are checked to lie on either side of it. *)
let () =
  let base = cases_phi ~last:true in
  let int j = T_int.from_int j in
  (* reads guarded by where k is against len h: each case decides both
     guards and keeps one branch *)
  let small =
    Formula.or_of
      (base
      :: List.init 30 ~f:(fun j ->
             Formula.neq
               (T_bool.ifte (Formula.lt k (len h))
                  (T_int.mk_add (nth h k) (int j))
                  (T_bool.ifte (Formula.eq k (len h))
                     (T_int.mk_add e (int (j + 1)))
                     (T_int.mk_add (nth g (T_int.mk_sub k (len h))) (int j))))
               (nth g (int j))))
  in
  let small = Formula.mk_or small base in
  let padded =
    Formula.or_of
      (base
      :: List.init 40 ~f:(fun j ->
             Formula.neq
               (nth g (int (j + 2)))
               (T_int.mk_add (nth h (int j)) a)))
  in
  let max_ratio phi =
    match Inst.index_split_candidates phi with
    | (i, u) :: _ ->
        let l = len u in
        List.map
          [ T_int.mk_geq i l; T_bool.mk_neq i l; T_int.mk_leq i l ]
          ~f:(fun lit ->
            Float.of_int (Formula.ast_size (Inst.case_form phi lit))
            /. Float.of_int (Formula.ast_size phi))
        |> List.fold ~init:0. ~f:Float.max
    | [] -> Float.infinity
  in
  let rs = max_ratio small and rp = max_ratio padded in
  printf "size criterion: largest case ratio %.3f (small), %.3f (padded)\n" rs
    rp;
  check "size criterion: the padded form's cases shrink less" Float.(rs < rp);
  let ratio = (rs +. rp) /. 2. in
  let run ~ratio ~answer phi =
    Inst.undecided_piece_prover := None;
    Inst.case_split_index_forms := true;
    Inst.index_case_max_size_ratio := ratio;
    let qs = ref [] in
    let proved =
      Inst.piece_proved
        ~ask:(fun f ->
          qs := f :: !qs;
          answer f)
        [ Lazy.from_val (Some phi) ]
    in
    Inst.case_split_index_forms := false;
    Inst.index_case_max_size_ratio := None;
    (proved, List.rev !qs)
  in
  let proved, qs = run ~ratio:(Some ratio) ~answer:(fun _ -> `Valid) padded in
  check "size criterion: padded form asks no case question, only itself"
    (proved
    && List.length qs = 1
    && Stdlib.( = ) (List.hd_exn qs) padded);
  let proved, qs = run ~ratio:None ~answer:(fun _ -> `Valid) padded in
  check "size criterion off: padded form proved by its three cases"
    (proved
    && List.length qs = 3
    && not (List.exists qs ~f:(Stdlib.( = ) padded)));
  let z3_ask f = if is_valid f then `Valid else `Undecided in
  let proved, qs = run ~ratio:(Some ratio) ~answer:z3_ask small in
  check "size criterion: shrinking form still proved by cases"
    (proved
    && List.length qs = 3
    && not (List.exists qs ~f:(Stdlib.( = ) small)));
  let proved, _ =
    run ~ratio:(Some ratio) ~answer:z3_ask (cases_phi ~last:false)
  in
  check "size criterion: invalid twin not proved" (not proved);
  let module Coord = Coordination.Coordinator in
  let ladder =
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "the coordinator configuration did not load as an instance"
    | Error e -> failwith (Error.to_string_hum e)
  in
  check "size criterion: shipped configuration is 0.5"
    (Stdlib.( = ) (Coordination.ZeroUnknownConfig.Switch.case_split_index_max_size_ratio ladder.zero_unknown)
       (Some 0.5));
  Coord.LadderSwitches.set
    {
      ladder with
      zero_unknown =
        {
          ladder.zero_unknown with
          case_split_index =
            (match ladder.zero_unknown.case_split_index with
            | Index_cases r -> Index_cases { r with max_size_ratio = Some 0.25 }
            | No_index_cases -> No_index_cases);
        };
    };
  check "size criterion: the field reaches the switch"
    (Stdlib.( = ) (cand (fun p -> p.Inst.cfg_index_case_max_size_ratio) Inst.index_case_max_size_ratio) (Some 0.25));
  Coord.LadderSwitches.set
    {
      ladder with
      zero_unknown =
        {
          ladder.zero_unknown with
          case_split_index =
            (match ladder.zero_unknown.case_split_index with
            | Index_cases r -> Index_cases { r with max_size_ratio = None }
            | No_index_cases -> No_index_cases);
        };
    };
  check "size criterion: the setter resets it"
    (Option.is_none (cand (fun p -> p.Inst.cfg_index_case_max_size_ratio) Inst.index_case_max_size_ratio));
  clear_policies ()

(* the size test stops building a candidate's cases at the first one past the
   bound: against a reference that builds all three first (the test as it was
   written before), on forms whose candidates pass, fail on their first case
   or fail on a later one, under several ratios and two answers, the outcome
   and the questions asked (built from the same fresh-name state) are the
   same, and the test builds no more case forms than the reference *)
let () =
  let counters =
    Ident.
      [
        tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
        rvar_count; pvar_count; parameter_cout; head_arg_count;
      ]
  in
  let reference ~ratio ~ask phi =
    let size = Formula.ast_size phi in
    let rec candidates = function
      | [] -> `Not_proved
      | (i, u) :: rest -> (
          let l = len u in
          let lits = [ T_int.mk_geq i l; T_bool.mk_neq i l; T_int.mk_leq i l ] in
          let forms = List.map lits ~f:(Inst.case_form phi) in
          let bound = ratio *. Float.of_int size in
          if
            List.for_all forms ~f:(fun f ->
                Float.(of_int (Formula.ast_size f) <= bound))
          then
            let rec cases = function
              | [] -> `Proved
              | f :: more -> (
                  match ask f with
                  | `Valid -> cases more
                  | `Invalid _ -> `Not_proved
                  | _ -> `Undecided)
            in
            match cases forms with
            | `Not_proved -> candidates rest
            | r -> r
          else candidates rest)
    in
    candidates (Inst.index_split_candidates phi)
  in
  let int j = T_int.from_int j in
  let guarded n =
    List.init n ~f:(fun j ->
        Formula.neq
          (T_bool.ifte (Formula.lt k (len h))
             (T_int.mk_add (nth h k) (int j))
             (T_int.mk_add e (int (j + 1))))
          (nth g (int j)))
  in
  let padding n =
    List.init n ~f:(fun j ->
        Formula.neq (nth g (int (j + 2))) (T_int.mk_add (nth h (int j)) a))
  in
  let base = cases_phi ~last:true in
  let phis =
    [
      base;
      cases_phi ~last:false;
      Formula.or_of (base :: guarded 20);
      Formula.or_of (base :: padding 30);
      Formula.or_of ((base :: guarded 10) @ padding 10);
    ]
  in
  let saved = List.map counters ~f:Atomic.get in
  let reset () = List.iter2_exn counters saved ~f:Atomic.set in
  (* Z3's answer to one question can differ between two asks (a pooled
     context's history, a budget at load), so the second oracle remembers its
     answer per question: the eager and the lazy test then see the same
     answers, and a difference is the size test's, not the oracle's. *)
  let z3_memo = ref [] in
  let z3_answer f =
    match List.Assoc.find !z3_memo ~equal:Stdlib.( = ) f with
    | Some a -> a
    | None ->
        let a = if is_valid f then `Valid else `Undecided in
        z3_memo := (f, a) :: !z3_memo;
        a
  in
  let answers = [ (fun _ -> `Valid); z3_answer ] in
  let same = ref 0 and differ = ref 0 in
  List.iter phis ~f:(fun phi ->
      List.iter [ 0.1; 0.5; 0.8; 0.95; 1.0; 2.0 ] ~f:(fun ratio ->
          List.iter answers ~f:(fun answer ->
              let run f =
                reset ();
                let qs = ref [] in
                let r =
                  f ~ask:(fun q ->
                      qs := q :: !qs;
                      answer q)
                in
                (r, List.rev !qs)
              in
              let r1, q1 = run (fun ~ask -> reference ~ratio ~ask phi) in
              Inst.index_case_max_size_ratio := Some ratio;
              let r2, q2 = run (fun ~ask -> Inst.index_cases_outcome ~ask phi) in
              Inst.index_case_max_size_ratio := None;
              if
                Stdlib.( = ) r1 r2
                && List.equal Stdlib.( = ) q1 q2
              then incr same
              else incr differ)));
  printf "lazy size test: %d settings agree, %d differ\n" !same !differ;
  check "lazy size test: outcome and questions as the eager test" (!differ = 0);
  check "lazy size test: settings were compared" (!same >= 60)

let () =
  printf "seq_push_cases: %d ok, %d failed, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
