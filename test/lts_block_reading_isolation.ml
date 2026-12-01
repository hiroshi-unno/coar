open Core

let checks = ref 0
let failures = ref 0

let check name ok =
  Int.incr checks;
  if not ok then (
    Int.incr failures;
    eprintf "FAIL: %s\n%!" name)

let source = "START: start;\nFROM: start;\nx := 1;\ny := x;\nTO: finish;\n"

let read file ?blocks () =
  match
    LTS.Parser.from_file ?blocks ~integers:Ast.IntegerReading.Mathematical file
  with
  | Ok lts -> LTS.Problem.str_of_lts lts
  | Error error -> failwith (Error.to_string_hum error)

let () =
  let file = Stdlib.Filename.temp_file "lts_block_reading" ".t2" in
  Exn.protect
    ~f:(fun () ->
      Out_channel.write_all file ~data:source;
      let sequential = read file ~blocks:LTS.Problem.Sequential () in
      let simultaneous = read file ~blocks:LTS.Problem.Simultaneous () in
      check "the two readings distinguish the dependent assignments"
        (not (String.equal sequential simultaneous));
      check "an omitted file reading is sequential"
        (String.equal sequential (read file ()));
      let start = Atomic.make false in
      let worker blocks expected =
        while not (Atomic.get start) do
          Domain.cpu_relax ()
        done;
        List.init 100 ~f:(fun _ -> String.equal expected (read file ?blocks ()))
        |> List.for_all ~f:Fn.id
      in
      let default = Domain.spawn (fun () -> worker None sequential) in
      let simultaneous_reader =
        Domain.spawn (fun () -> worker (Some LTS.Problem.Simultaneous) simultaneous)
      in
      Atomic.set start true;
      check "concurrent default file reads remain sequential"
        (Domain.join default);
      check "concurrent simultaneous file reads retain their mode"
        (Domain.join simultaneous_reader))
    ~finally:(fun () -> try Stdlib.Sys.remove file with Sys_error _ -> ());
  printf "LTS block-reading isolation: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
