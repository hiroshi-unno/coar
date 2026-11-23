(* The order of a zero-unknown validity question under
 * zero_unknown.axioms.first.fresh (PCSatCommon.AxiomsFirst.ask).  No
 * solver is asked: [prove] and [native] are stubs that record their calls.
 * Checked:
 *   - switch off: the answer is the native one and the axiom form is never
 *     asked, whatever the formula;
 *   - switch on, a formula the axiom form proves: it is asked first, the
 *     answer is `Valid and the native question is not asked;
 *   - switch on, a formula the axiom form does not prove: it is asked first
 *     and then the native question, whose answer (valid, invalid, timeout) is
 *     returned unchanged;
 *   - switch on, a formula the axiom form does not apply to (no sequence):
 *     only the native question is asked;
 *   - zero_unknown.axioms.first_after_fallback_proof
 *     (AxiomsFirst.After_fallback_proof): off, never armed and [enabled] is
 *     the configured [fresh]; on, armed exactly by a question asked natively
 *     whose native question ran out and whose fallback proved it, armed for
 *     good, firing once; and over a ladder of questions, each asked native
 *     only before the event and axioms first after it, with the same
 *     answers. *)
open Core

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAILED: %s\n" name)

(* a formula: whether it mentions a sequence, whether the axiom form proves
   it, and the native answer *)
type phi = {
  seq : bool;
  axiom_proves : bool;
  native : [ `Valid | `Invalid | `Timeout ];
}

let run ~enabled phi =
  let calls = ref [] in
  let r =
    PCSatCommon.AxiomsFirst.ask ~enabled
      ~applies:(fun p -> p.seq)
      ~prove:(fun p ->
        calls := "axioms" :: !calls;
        p.axiom_proves)
      ~native:(fun p ->
        calls := "native" :: !calls;
        (p.native :> [ `Valid | `Invalid | `Timeout ]))
      phi
  in
  (r, List.rev !calls)

let all =
  List.concat_map [ true; false ] ~f:(fun seq ->
      List.concat_map [ true; false ] ~f:(fun axiom_proves ->
          List.map [ `Valid; `Invalid; `Timeout ] ~f:(fun native ->
              { seq; axiom_proves; native })))

let () =
  List.iter all ~f:(fun p ->
      let name =
        sprintf "seq=%b axiom_proves=%b native=%s" p.seq p.axiom_proves
          (match p.native with
          | `Valid -> "valid"
          | `Invalid -> "invalid"
          | `Timeout -> "timeout")
      in
      (* off: today's behaviour *)
      let r, calls = run ~enabled:false p in
      check ("off, native answer: " ^ name) (Stdlib.( = ) r p.native);
      check ("off, native only: " ^ name)
        (List.equal String.equal calls [ "native" ]);
      (* on *)
      let r, calls = run ~enabled:true p in
      if not p.seq then (
        check ("on, no sequence, native answer: " ^ name)
          (Stdlib.( = ) r p.native);
        check ("on, no sequence, native only: " ^ name)
          (List.equal String.equal calls [ "native" ]))
      else if p.axiom_proves then (
        check ("on, proved by axioms: " ^ name) (Stdlib.( = ) r `Valid);
        check ("on, proved by axioms, native not asked: " ^ name)
          (List.equal String.equal calls [ "axioms" ]))
      else (
        check ("on, not proved, native answer: " ^ name)
          (Stdlib.( = ) r p.native);
        check ("on, axioms asked first: " ^ name)
          (List.equal String.equal calls [ "axioms"; "native" ])));
  (* zero_unknown.axioms.first_after_fallback_proof
     (AxiomsFirst.After_fallback_proof): a ladder's questions in order, each
     described by how its native question and its fallback went *)
  let module A = PCSatCommon.AxiomsFirst.After_fallback_proof in
  let bools = [ true; false ] in
  (* off: never armed, [enabled] is [fresh], [note] never fires *)
  List.iter bools ~f:(fun asked_natively ->
      List.iter bools ~f:(fun native_ran_out ->
          List.iter bools ~f:(fun fallback_proved ->
              let t = A.create ~on:false in
              let fired =
                A.note t ~asked_natively ~native_ran_out ~fallback_proved
              in
              let name =
                sprintf "after-fallback off, natively=%b ran_out=%b proved=%b"
                  asked_natively native_ran_out fallback_proved
              in
              check (name ^ ": not fired") (not fired);
              check (name ^ ": not armed") (not (A.armed t));
              check (name ^ ": enabled is fresh (false)")
                (not (A.enabled t ~fresh:false));
              check (name ^ ": enabled is fresh (true)") (A.enabled t ~fresh:true))));
  (* on: fires exactly on asked natively, ran out, proved by the fallback *)
  List.iter bools ~f:(fun asked_natively ->
      List.iter bools ~f:(fun native_ran_out ->
          List.iter bools ~f:(fun fallback_proved ->
              let t = A.create ~on:true in
              let expected = asked_natively && native_ran_out && fallback_proved in
              let name =
                sprintf "after-fallback on, natively=%b ran_out=%b proved=%b"
                  asked_natively native_ran_out fallback_proved
              in
              check (name ^ ": unarmed before") (not (A.enabled t ~fresh:false));
              let fired =
                A.note t ~asked_natively ~native_ran_out ~fallback_proved
              in
              check (name ^ ": fires iff the event") (Bool.equal fired expected);
              check (name ^ ": armed iff the event")
                (Bool.equal (A.enabled t ~fresh:false) expected);
              (* once armed, armed for good, and [note] fires only once *)
              let again = A.note t ~asked_natively:true ~native_ran_out:true
                  ~fallback_proved:true in
              check (name ^ ": a second event fires only when unarmed")
                (Bool.equal again (not expected));
              check (name ^ ": armed after an event") (A.enabled t ~fresh:false);
              ignore
                (A.note t ~asked_natively:false ~native_ran_out:false
                   ~fallback_proved:false
                  : bool);
              check (name ^ ": stays armed") (A.armed t))));
  (* a ladder of questions: before the event each is asked as with the
     switch off (native only); after it, the axiom form first; the answers
     are those [ask] gives either way *)
  let t = A.create ~on:true in
  let ladder =
    (* (formula, native ran out, fallback proves) *)
    [ ({ seq = true; axiom_proves = false; native = `Valid }, false, false);
      ({ seq = true; axiom_proves = true; native = `Timeout }, true, true);
      ({ seq = true; axiom_proves = true; native = `Timeout }, true, true);
      ({ seq = true; axiom_proves = false; native = `Invalid }, false, false);
      ({ seq = false; axiom_proves = false; native = `Valid }, false, false) ]
  in
  let traces =
    List.map ladder ~f:(fun (p, ran_out, proved) ->
        let r, calls = run ~enabled:(A.enabled t ~fresh:false) p in
        (* the fallback proves after a native timeout, as the coordinator
           reads it *)
        let r = if ran_out && proved then `Valid else r in
        ignore
          (A.note t ~asked_natively:true ~native_ran_out:ran_out
             ~fallback_proved:proved
            : bool);
        (r, calls))
  in
  let expect =
    [ (`Valid, [ "native" ]);
      (`Valid, [ "native" ]);
      (`Valid, [ "axioms" ]);
      (`Invalid, [ "axioms"; "native" ]);
      (`Valid, [ "native" ]) ]
  in
  List.iteri (List.zip_exn traces expect) ~f:(fun k ((r, calls), (r', calls')) ->
      check (sprintf "ladder question %d: answer" k) (Stdlib.( = ) r r');
      check (sprintf "ladder question %d: order" k)
        (List.equal String.equal calls calls'));
  printf "%d checks, %d failed\n" !checks !failures;
  if !failures > 0 then exit 1 else printf "ok\n"
