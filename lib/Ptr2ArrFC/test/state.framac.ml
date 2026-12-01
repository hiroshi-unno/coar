(* [-open Frama_c_kernel] as a statement: a [select] source cannot take it
   from the stanza's flags, which the stub without Frama-C shares. *)
open Frama_c_kernel [@@warning "-33"]

open Ptr2arr_fc

let dirty () =
  Fragment.fnid_typedef := Some "fnid";
  Fragment.nonobj_typedef := Some "nonobj";
  Fragment.number_pointers := true;
  Fragment.address_model := true;
  PointsTo.track_integers := true;
  IntScan.last :=
    Some
      { reading = IntScan.Int;
        eva = "used";
        intervals = Hashtbl.create 1;
        rescued = Hashtbl.create 1;
        bv_sites = [];
        kept = 0;
        nonneg = 0;
        elided = [];
        ext_elided = 0;
        lowhalf = 0 };
  Hashtbl.replace IntScan.alloc_args (1, 0) (Z.zero, Z.one);
  Hashtbl.replace Fragment.byte_unions 1 ();
  Hashtbl.replace Fragment.refused_unions 2 "unsupported shape";
  Hashtbl.replace Transform.offsetof_placeholders 3
    (Cil_const.intType, Cil_types.NoOffset);
  LibModels.printf_sites := 7

let clean () =
  Fragment.start_run ();
  Fragment.start_union_run ();
  PointsTo.start_run ();
  IntScan.start_run ();
  Transform.start_run ();
  LibModels.start_run ()

let check_clean check prefix =
  check (prefix ^ ": function-number typedef cleared")
    (Option.is_none !(Fragment.fnid_typedef));
  check (prefix ^ ": non-object typedef cleared")
    (Option.is_none !(Fragment.nonobj_typedef));
  check (prefix ^ ": number-pointer admission cleared")
    (not !(Fragment.number_pointers));
  check (prefix ^ ": address-model admission cleared")
    (not !(Fragment.address_model));
  check (prefix ^ ": points-to integer tracking cleared")
    (not !(PointsTo.track_integers));
  check (prefix ^ ": integer scan record cleared") (Option.is_none !(IntScan.last));
  check (prefix ^ ": allocation interval evidence cleared")
    (Hashtbl.length IntScan.alloc_args = 0);
  check (prefix ^ ": byte-union classifications cleared")
    (Hashtbl.length Fragment.byte_unions = 0);
  check (prefix ^ ": refused-union classifications cleared")
    (Hashtbl.length Fragment.refused_unions = 0);
  check (prefix ^ ": offsetof placeholders cleared")
    (Hashtbl.length Transform.offsetof_placeholders = 0);
  check (prefix ^ ": printf helper sequence cleared") (!(LibModels.printf_sites) = 0)

let () =
  let bad = ref 0 in
  let check name holds =
    Printf.printf "%s  %s\n" (if holds then "ok" else "FAIL") name;
    if not holds then incr bad
  in
  dirty ();
  clean ();
  check_clean check "next run";
  clean ();
  check_clean check "empty run";
  let child = ref None in
  let spawn _ _ _ =
    let pid = Unix.fork () in
    if pid = 0 then (
      ignore (Sys.signal Sys.sigterm Sys.Signal_ignore);
      Unix.sleepf 30.;
      Unix._exit 0);
    child := Some pid;
    Unix.sleepf 0.05;
    pid
  in
  let started = Unix.gettimeofday () in
  let timeout_result =
    Ptr2arr_cli.run ~spawn ~timeout:0.05 ~exe:"ptr2arr"
      [ "--identity"; "/dev/null" ]
  in
  let elapsed = Unix.gettimeofday () -. started in
  check "timeout discards a TERM-ignoring child"
    (timeout_result = Ptr2arr_cli.Timed_out && elapsed < 1.0);
  check "timed-out child is reaped"
    (match !child with
    | None -> false
    | Some pid -> (
        match Unix.waitpid [ Unix.WNOHANG ] pid with
        | exception Unix.Unix_error (Unix.ECHILD, _, _) -> true
        | _ -> false));
  check "timeout remains classified" (timeout_result = Ptr2arr_cli.Timed_out);
  check "enum literal keeps suffix and radix"
    (EnumConstants.literal "0xffUL" = Some (Z.of_int 255));
  check "malformed enum literal is declined"
    (EnumConstants.literal_with
       (fun _ _ -> raise (Invalid_argument "bad digit"))
       "1"
    = None);
  List.iter
    (fun exn ->
      check "enum literal preserves process control"
        (match
           EnumConstants.literal_with (fun _ _ -> raise exn) "1"
         with
        | exception caught -> caught == exn
        | _ -> false))
    [ Sys.Break; Common.Timer.Timeout ];
  check "ordinary Eva interval failure is declined"
    (IntScan.ival_result_with (fun () -> raise (Failure "Eva")) = None);
  List.iter
    (fun exn ->
      check "Eva interval preserves process control"
        (match IntScan.ival_result_with (fun () -> raise exn) with
        | exception caught -> caught == exn
        | _ -> false))
    [ Sys.Break; Out_of_memory; Stack_overflow ];
  let failures = !bad in
  Printf.printf "ptr2arrfc state: %d ok, %d failed\n" (33 - failures) failures;
  if failures > 0 then failwith "Ptr2ArrFC state checks failed"
