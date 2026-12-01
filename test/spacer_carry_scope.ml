open Core
module Carry = SPACER.Solver.Carry

let inner_config path =
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg -> (
          match MuStrat.Config.instantiate_ext_files cfg with
          | Ok cfg -> cfg
          | Error e -> failwith (path ^ ": " ^ Error.to_string_hum e))
      | Error msg -> failwith (path ^ ": " ^ msg))
  | _ -> failwith (path ^ ": not a [name, config] pair")

module MuStratScope = MuStrat.Solver.Make (struct
  let config = inner_config "config/solver/mustrat.json"
end)

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

(* The test only stores and compares these opaque sentinels.  It never asks
   Spacer to inspect them as captures, so no Z3 value is fabricated or used. *)
let token n : Carry.t = Stdlib.Obj.magic (n lsl 1)

let same_token expected = function
  | Some actual -> phys_equal expected actual
  | None -> false

let () =
  check "the default scope does not capture counterexamples"
    (not (Carry.capturing ()));
  check "the default scope does not capture undecided queries"
    (not (Carry.capture_undecided ()));
  let outer = token 1 in
  Carry.with_scope ~capturing:true (fun () ->
      check "an enabled operation captures counterexamples" (Carry.capturing ());
      Carry.with_seed (Some outer) (fun () ->
          Carry.with_scope ~capturing:false (fun () ->
              check "a nested operation owns its capture policy"
                (not (Carry.capturing ()));
              check "a nested operation starts without its caller's seed"
                (Option.is_none (Carry.take_seed ())));
          check "the nested operation restores its caller's seed"
            (same_token outer (Carry.take_seed ()))));
  check "normal return restores the default capture policy"
    (not (Carry.capturing ()));
  (try Carry.with_scope ~capturing:true (fun () -> raise Common.Timer.Timeout)
   with Common.Timer.Timeout -> ());
  check "timeout restores the default capture policy" (not (Carry.capturing ()));
  (try Carry.with_capture_undecided (fun () -> raise Exit) with Exit -> ());
  check "exception restores undecided capture"
    (not (Carry.capture_undecided ()));
  let parent = token 2 in
  Carry.with_scope ~capturing:true (fun () ->
      Carry.with_capture_undecided (fun () ->
          Carry.with_seed (Some parent) (fun () ->
              let child =
                Domain.spawn (fun () ->
                    let starts_empty =
                      (not (Carry.capturing ()))
                      && (not (Carry.capture_undecided ()))
                      && Option.is_none (Carry.take_seed ())
                    in
                    let own = token 3 in
                    let owns_state =
                      Carry.with_scope ~capturing:true (fun () ->
                          Carry.with_seed (Some own) (fun () ->
                              Carry.capturing ()
                              && same_token own (Carry.take_seed ())))
                    in
                    starts_empty && owns_state && not (Carry.capturing ()))
              in
              check "a child domain starts empty and owns its state"
                (Domain.join child);
              check "a child domain does not consume its parent's seed"
                (same_token parent (Carry.take_seed ()));
              let parent_policies_unchanged =
                Carry.capturing () && Carry.capture_undecided ()
              in
              check "a child domain does not change its parent's policies"
                parent_policies_unchanged)));
  MuStratScope.rung_carry () := Some ("stale", token 4);
  MuStratScope.with_carry_scope ~capturing:false (fun () ->
      check "a MuStrat operation drops an earlier run's rung carry"
        (Option.is_none !(MuStratScope.rung_carry ()));
      MuStratScope.rung_carry () := Some ("current", token 5));
  check "a MuStrat operation drops its rung carry on return"
    (Option.is_none !(MuStratScope.rung_carry ()));
  (try
     MuStratScope.with_carry_scope ~capturing:false (fun () ->
         MuStratScope.rung_carry () := Some ("exceptional", token 6);
         raise Common.Timer.Timeout)
   with Common.Timer.Timeout -> ());
  check "a MuStrat operation drops its rung carry on timeout"
    (Option.is_none !(MuStratScope.rung_carry ()));
  MuStratScope.rung_carry () := Some ("parent", token 7);
  let child_rung_empty =
    Domain.spawn (fun () -> Option.is_none !(MuStratScope.rung_carry ()))
    |> Domain.join
  in
  check "a child domain does not inherit a native rung carry" child_rung_empty;
  check "the child leaves its parent's rung carry untouched"
    (match !(MuStratScope.rung_carry ()) with
    | Some (name, value) -> String.equal name "parent" && phys_equal value (token 7)
    | None -> false);
  MuStratScope.rung_carry () := None;
  Printf.printf "Spacer carry scope: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
