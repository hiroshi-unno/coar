open Core
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name condition =
  if condition then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let () =
  check "ordinary return"
    (match Inst.try_with_sync (fun () -> 7) with Ok 7 -> true | _ -> false);
  let ordinary = Failure "ordinary" in
  check "ordinary exception is a result"
    (match Inst.try_with_sync (fun () -> raise ordinary) with
    | Error exn -> phys_equal exn ordinary
    | Ok _ -> false);
  List.iter
    [ Common.Timer.Timeout; Sys_unix.Break; Stack_overflow; Out_of_memory ]
    ~f:(fun expected ->
      let propagated =
        try
          ignore (Inst.try_with_sync (fun () -> raise expected));
          false
        with actual -> phys_equal actual expected
      in
      check ("propagate " ^ Exn.to_string expected) propagated);
  printf "seqinst_async_exceptions: %d ok, %d violations\n" !ok !bad;
  if !bad <> 0 then exit 1
