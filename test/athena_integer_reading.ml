(* Athena's reading of a C program's integers, from its configuration
   ([Athena.Config.reading]): the representation and the reading of signed
   overflow each combination of [route], [integers] and [signed_overflow]
   gives, the old spellings read as pairs and the combinations that mean
   nothing refused.  One line per case, then the count; exits 1 when a case
   differs.  Run with ./_build/default/test/athena_integer_reading.exe *)
open Core

let ints : Athena.Config.integers -> string = function
  | Mathematical -> "Mathematical"
  | Modulo -> "Modulo"
  | Bit_vector -> "Bit_vector"
  | Auto -> "Auto"
  | Unbounded -> "Unbounded"
  | Wrapping -> "Wrapping"
  | Wrap_unsigned -> "Wrap_unsigned"
  | Wrap_all -> "Wrap_all"

let so : Athena.Config.signed_overflow option -> string = function
  | None -> "none"
  | Some Wraps -> "Wraps"
  | Some Undefined -> "Undefined"
  | Some Arbitrary_value -> "Arbitrary_value"

(* route, integers, signed_overflow (or none), expected: "INTS/SO" or "refused" *)
let cases =
  [ ("Llvm2lts", "Mathematical", None, "Mathematical/Undefined");
    ("Llvm2lts", "Mathematical", Some "Wraps", "Wrapping/Wraps");
    ("Direct", "Mathematical", Some "Wraps", "Wrapping/Wraps");
    ("Direct", "Mathematical", Some "Arbitrary_value", "Mathematical/Arbitrary_value");
    ("Llvm2lts", "Mathematical", Some "Arbitrary_value", "Mathematical/Arbitrary_value");
    ("Llvm2lts", "Wrapping", Some "Arbitrary_value", "Wrapping/Arbitrary_value");
    ("Llvm2lts", "Unbounded", Some "Arbitrary_value", "refused");
    ("Llvm2lts", "Modulo", Some "Wraps", "Modulo/Wraps");
    ("Llvm2lts", "Bit_vector", Some "Wraps", "Bit_vector/Wraps");
    ("Llvm2lts", "Auto", Some "Wraps", "refused");
    ("Llvm2lts", "Auto", None, "Auto/Undefined");
    ("Llvm2lts", "Unbounded", None, "Unbounded/none");
    ("Llvm2lts", "Unbounded", Some "Undefined", "refused");
    ("Llvm2lts", "Wrap_unsigned", None, "Wrapping/Undefined");
    ("Llvm2lts", "Wrap_unsigned", Some "Undefined", "Wrapping/Undefined");
    ("Llvm2lts", "Wrap_unsigned", Some "Wraps", "refused");
    ("Llvm2lts", "Wrap_all", None, "Wrapping/Wraps");
    ("Llvm2lts", "Wrap_all", Some "Undefined", "refused");
    ("Llvm2lts", "Wrapping", None, "Wrapping/Undefined") ]

let () =
  let bad = ref 0 in
  List.iter cases ~f:(fun (route, integers, overflow, expected) ->
      let json =
        `Assoc
          ([ ("route", `List [ `String route ]); ("integers", `List [ `String integers ]) ]
          @ Option.value_map overflow ~default:[] ~f:(fun o -> [ ("signed_overflow", `List [ `String o ]) ]))
      in
      let got =
        match Athena.Config.of_yojson json with
        | Error e -> "unreadable: " ^ e
        | Ok cfg -> (
            match Athena.Config.reading cfg with
            | Ok (i, s) -> ints i ^ "/" ^ so s
            | Error _ -> "refused")
      in
      let ok = String.equal got expected in
      if not ok then incr bad;
      printf "%s\t%s %s %s\t%s\t%s\n" (if ok then "ok" else "WRONG") route integers
        (Option.value overflow ~default:"-") expected got);
  printf "%d cases, %d not as expected\n" (List.length cases) !bad;
  exit (if !bad = 0 then 0 else 1)
