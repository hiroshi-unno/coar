open Core
module S = PCSatCommon.SeqInstantiation

let check name expected actual =
  if not (String.equal expected actual) then
    failwithf "%s: expected %S, got %S" name expected actual ()

let () =
  S.instr_tag := "fallback";
  check "fallback" "fallback" (S.instr_tag_here ());
  S.set_instr_tag "parent";
  let ready = Atomic.make false in
  let release = Atomic.make false in
  let child =
    Domain.spawn (fun () ->
        check "inherited" "parent" (S.instr_tag_here ());
        S.set_instr_tag "child";
        Atomic.set ready true;
        while not (Atomic.get release) do
          Domain.cpu_relax ()
        done;
        check "child isolated" "child" (S.instr_tag_here ());
        S.with_instr_tag "nested" (fun () ->
            check "nested" "nested" (S.instr_tag_here ()));
        check "nested restored" "child" (S.instr_tag_here ()))
  in
  while not (Atomic.get ready) do
    Domain.cpu_relax ()
  done;
  check "parent isolated" "parent" (S.instr_tag_here ());
  Atomic.set release true;
  Domain.join child;
  check "parent retained" "parent" (S.instr_tag_here ());
  print_endline "seq instrumentation scope: 7/7"
