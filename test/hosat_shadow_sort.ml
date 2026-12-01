open Core

let checks = ref 0
let failures = ref 0

let check name ok =
  Int.incr checks;
  if not ok then (
    Int.incr failures;
    eprintf "FAIL: %s\n%!" name)

module Reduction = HOMCSat.Solver.Make (struct
  let config = Common.Util.config_default HOMCSat.Config.of_yojson "{}"
end)

let with_hosat text f =
  let file = Stdlib.Filename.temp_file "hosat-shadow-sort" ".hosat" in
  Exn.protect
    ~f:(fun () ->
      Out_channel.write_all file ~data:text;
      f (HOSAT.Problem.from_hosat_file file))
    ~finally:(fun () -> try Stdlib.Sys.remove file with Sys_error _ -> ())

let accepts name text =
  with_hosat text @@ fun problem ->
  match Reduction.homc_of_hosat problem with
  | HOMC.Problem.RSFD (_, rules, _) ->
      check name (not (List.is_empty rules))
  | HOMC.Problem.EHMTT _ -> check name false
  | exception exn when not (Common.Timer.is_async exn) -> check name false

let refuses name text =
  with_hosat text @@ fun problem ->
  match Reduction.homc_of_hosat problem with
  | _ -> check name false
  | exception Common.Refusal.Refused _ -> check name true
  | exception exn when not (Common.Timer.is_async exn) -> check name false

let () =
  (* The outer Boolean is unused.  The inner function may be the constant-true
     function, so this closed formula is satisfiable and must reach HOMC. *)
  accepts "a different-sort inner binder shadows the outer binder"
    "_forall x : bool. _exists x : bool -> bool. x(|true|)\n";
  (* Here [x(true)] is ill-sorted because the inner [x] is Boolean.  Looking up
     the outer function sort would let the pre-check pass and fail later in the
     reduction with an internal [Failure], rather than refusing the input. *)
  refuses "an invalid application is checked at the inner binder's sort"
    "_exists x : bool -> bool. _forall x : bool. x(|true|)\n";
  accepts "a same-sort inner binder shadows the outer binder"
    "_forall x : bool. _exists x : bool. x()\n";
  printf "HOSAT shadowed-sort lookup: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
