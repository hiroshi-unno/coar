(* Exercise the installed deriving plugin through its public reader/printer API. *)
module Character = struct
  type t = { ch : char [@default 'a'] } [@@deriving yojson]
end

let default_reads = ref 0

let decoded_default () =
  incr default_reads;
  match Character.of_yojson (`Assoc [ ("ch", `String "a") ]) with
  | Ok x -> x
  | Error e -> failwith e

module Nested = struct
  type t = {
    child : Character.t [@default decoded_default ()];
    renamed : bool [@key "external"] [@default false];
  }
  [@@deriving yojson]
end

module Inline = struct
  type t =
    | Node of {
        child : Nested.t
            [@default { Nested.child = { Character.ch = 'a' }; renamed = false }];
        enabled : bool [@default false];
      }
    | Empty
  [@@deriving yojson]
end

let custom_to_yojson x = `String (if x then "yes" else "no")
let custom_of_yojson = function
  | `String "yes" -> Ok true
  | `String "no" -> Ok false
  | _ -> Error "expected yes/no"

module Envelope = struct
  type t = {
    payload : Inline.t
        [@default
          Inline.Node
            {
              child =
                { Nested.child = { Character.ch = 'a' }; renamed = false };
              enabled = false;
            }];
    custom : bool
        [@default false]
        [@to_yojson custom_to_yojson]
        [@of_yojson custom_of_yojson];
  }
  [@@deriving yojson]
end

let evaluation_trace = ref []
let fail_default = ref false

let traced_default label =
  evaluation_trace := label :: !evaluation_trace;
  if !fail_default then raise Exit;
  0

module Effects = struct
  type t = {
    first : int [@default traced_default "first"];
    second : int [@default traced_default "second"];
  }
  [@@deriving yojson]
end

module Group = struct
  type left = { left_default : int [@default 1] }
  and right = { right_default : int [@default 2] }
  [@@deriving yojson]
end

module OldDefaults = struct
  type t = { enabled : int [@default 0] } [@@deriving yojson]
end

module NewDefaults = struct
  type t = { enabled : int [@default 1] } [@@deriving yojson]
end

module ThrowingPrinter = struct
  type t = int
  let name = "full_json_throwing_printer_fixture"
  let of_yojson _ = Ok 0
  let to_yojson value =
    if ConfigJsonRuntime.is_full () then failwith "full printer fixture";
    `Int value
  let instantiate value = Ok value
end

module ThrowingRegistration = Common.Util.MakeExtFile (ThrowingPrinter)

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let full = ConfigJsonRuntime.with_full
let is_full = ConfigJsonRuntime.is_full
let character = { Character.ch = 'a' }
let nested = { Nested.child = character; renamed = false }
let inline = Inline.Node { child = nested; enabled = false }
let envelope = { Envelope.payload = inline; custom = false }
let char_json = `Assoc [ ("ch", `String "a") ]
let nested_json = `Assoc [ ("child", char_json); ("external", `Bool false) ]
let inline_json =
  `List [ `String "Node"; `Assoc [ ("child", nested_json); ("enabled", `Bool false) ] ]
let envelope_json =
  `Assoc [ ("payload", inline_json); ("custom", `String "no") ]

let () =
  check "initial ordinary scope" (not (is_full ()));
  check "ordinary config-read failure remains an error"
    (Result.is_error
       (Common.Util.or_error_try_with_sync (fun () ->
            raise (Invalid_argument "bad JSON"))));
  List.iter
    (fun exn ->
      check "config read preserves a process-control exception"
        (match Common.Util.or_error_try_with_sync (fun () -> raise exn) with
        | exception caught -> caught == exn
        | _ -> false))
    [ Sys.Break; Common.Timer.Timeout ];
  List.iter
    (fun exn ->
      check "config mutex preserves a process-control exception"
        (match ConfigJsonRuntime.with_full (fun () -> raise exn) with
        | exception caught -> caught == exn
        | _ -> false);
      check "config mutex reacquires after a process-control exception"
        (ConfigJsonRuntime.with_full ConfigJsonRuntime.is_full))
    [ Sys.Break; Common.Timer.Timeout ];
  List.iter
    (fun exn ->
      check "full serialization preserves a process-control exception"
        (match
           Common.Util.ConfigRegistry.serialize_full (fun () -> raise exn)
         with
        | exception caught -> caught == exn
        | _ -> false);
      check "full serialization restores ordinary scope after control flow"
        (not (is_full ())))
    [ Sys.Break; Common.Timer.Timeout ];
  let registered =
    List.find
      (fun entry -> entry.Common.Util.ConfigRegistry.name = ThrowingPrinter.name)
      !(Common.Util.ConfigRegistry.entries)
  in
  check "registered ordinary printer succeeds"
    (registered.reparse (`Assoc []) = Ok (`Int 0));
  let full_printer_failed =
    try
      ignore (registered.reparse_full (`Assoc []));
      false
    with
    | Common.Util.ConfigRegistry.Full_serialization_failed
        (Failure message) -> message = "full printer fixture"
    | _ -> false
  in
  check "registered full printer failure is fatal evidence" full_printer_failed;
  check "registered printer failure restores ordinary scope" (not (is_full ()));
  let old_value = { OldDefaults.enabled = 0 } in
  let new_value = { NewDefaults.enabled = 1 } in
  let ordinary_old = OldDefaults.to_yojson old_value in
  check "ordinary serializers hide changed defaults"
    (ordinary_old = `Assoc [] && NewDefaults.to_yojson new_value = ordinary_old);
  check "ordinary old output reparses using changed default"
    (NewDefaults.of_yojson ordinary_old = Ok new_value);
  let full_old = full (fun () -> OldDefaults.to_yojson old_value) in
  check "full old output retains old default in new reader"
    (NewDefaults.of_yojson full_old = Ok { NewDefaults.enabled = 0 });
  check "full serializers distinguish changed defaults"
    (full_old <> full (fun () -> NewDefaults.to_yojson new_value));
  let pinned_new =
    match NewDefaults.of_yojson (`Assoc [ ("enabled", `Int 0) ]) with
    | Ok value -> value
    | Error error -> failwith error
  in
  check "explicit old-default pin compares equal in full mode"
    (full_old = full (fun () -> NewDefaults.to_yojson pinned_new));
  check "first member of derived type group"
    (full (fun () -> Group.left_to_yojson { Group.left_default = 1 })
    = `Assoc [ ("left_default", `Int 1) ]);
  check "last member of derived type group"
    (full (fun () -> Group.right_to_yojson { Group.right_default = 2 })
    = `Assoc [ ("right_default", `Int 2) ]);
  check "ordinary nested defaults omitted" (Nested.to_yojson nested = `Assoc []);
  check "ordinary inline defaults omitted"
    (Inline.to_yojson inline = `List [ `String "Node"; `Assoc [] ]);
  check "ordinary envelope defaults omitted"
    (Envelope.to_yojson envelope = `Assoc []);
  check "full nested and renamed fields" (full (fun () -> Nested.to_yojson nested) = nested_json);
  check "full inline payload" (full (fun () -> Inline.to_yojson inline) = inline_json);
  check "full transitive custom serializer"
    (full (fun () -> Envelope.to_yojson envelope) = envelope_json);
  check "full reader preserves value"
    (Envelope.of_yojson envelope_json = Ok envelope);
  check "ordinary reader preserves value"
    (Envelope.of_yojson (`Assoc []) = Ok envelope);
  check "restored ordinary printer" (Envelope.to_yojson envelope = `Assoc []);
  let nondefault = { Character.ch = 'z' } in
  check "nondefault unchanged"
    (Character.to_yojson nondefault = full (fun () -> Character.to_yojson nondefault));
  check "character reader inside full scope"
    (full (fun () -> Character.of_yojson char_json) = Ok character);
  check "invalid character still refused inside full scope"
    (full (fun () -> Character.of_yojson (`Assoc [ ("ch", `String "ab") ]))
    |> function Error _ -> true | Ok _ -> false);
  default_reads := 0;
  ignore (Nested.to_yojson nested);
  let ordinary_reads = !default_reads in
  default_reads := 0;
  ignore (full (fun () -> Nested.to_yojson nested));
  check "default expressions evaluated equally"
    (ordinary_reads = 1 && !default_reads = ordinary_reads);
  let effects = { Effects.first = 0; second = 0 } in
  evaluation_trace := [];
  ignore (Effects.to_yojson effects);
  let ordinary_trace = !evaluation_trace in
  evaluation_trace := [];
  ignore (full (fun () -> Effects.to_yojson effects));
  check "default expression evaluation order unchanged"
    (List.length ordinary_trace = 2 && ordinary_trace = !evaluation_trace);
  fail_default := true;
  let default_raised =
    try
      ignore (full (fun () -> Effects.to_yojson effects));
      false
    with Exit -> true
  in
  fail_default := false;
  check "full printer retains default-expression exceptions" default_raised;
  check "printer exception restores ordinary scope" (not (is_full ()));
  full (fun () ->
      check "outer full scope" (is_full ());
      full (fun () -> check "nested full scope" (is_full ()));
      check "nested restoration retains outer scope" (is_full ());
      (try full (fun () -> raise Exit) with Exit -> ());
      check "nested exception retains outer scope" (is_full ()));
  check "nested restoration leaves ordinary scope" (not (is_full ()));
  (try full (fun () -> raise Exit) with Exit -> ());
  check "exception restores ordinary scope" (not (is_full ()));
  let stage = Atomic.make 0 in
  let worker_ok = Atomic.make false in
  let worker =
    Thread.create
      (fun () ->
        while Atomic.get stage <> 1 do Thread.yield () done;
        Atomic.set worker_ok
          (not (is_full ()) && Character.to_yojson character = `Assoc []);
        full (fun () ->
            Atomic.set worker_ok
              (Atomic.get worker_ok && Character.to_yojson character = char_json));
        Atomic.set worker_ok (Atomic.get worker_ok && not (is_full ()));
        Atomic.set stage 2)
      ()
  in
  full (fun () ->
      Atomic.set stage 1;
      while Atomic.get stage <> 2 do Thread.yield () done;
      check "systhread parent remains full" (is_full ()));
  Thread.join worker;
  check "systhread scope is independent" (Atomic.get worker_ok);
  let stage = Atomic.make 0 in
  let worker =
    Domain.spawn (fun () ->
        while Atomic.get stage <> 1 do Domain.cpu_relax () done;
        let ordinary = not (is_full ()) && Character.to_yojson character = `Assoc [] in
        let complete = full (fun () -> Character.to_yojson character = char_json) in
        let restored = not (is_full ()) in
        Atomic.set stage 2;
        ordinary && complete && restored)
  in
  full (fun () ->
      Atomic.set stage 1;
      while Atomic.get stage <> 2 do Domain.cpu_relax () done;
      check "domain parent remains full" (is_full ()));
  check "domain scope is independent" (Domain.join worker);
  check "final ordinary scope" (not (is_full ()));
  Printf.printf "full configuration JSON: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
