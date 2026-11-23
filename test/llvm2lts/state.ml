let failures = ref 0

let check name condition =
  if condition then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

let () =
  Llvm2lts.Scope.start_run ~external_no_effect:true;
  Llvm2lts.Scope.note_external "parent-f";
  Llvm2lts.Scope.note_external_variable "parent-v";
  Llvm2lts.Ir.start_run ~floats_held:true;
  Llvm2lts.Ir.note_float_seen ();
  Llvm2lts.Ir.note_external_widened ();
  let release = Atomic.make false in
  let child =
    Domain.spawn (fun () ->
        while not (Atomic.get release) do
          Domain.cpu_relax ()
        done;
        let inherited =
          ( Llvm2lts.Scope.external_no_effect (),
            Llvm2lts.Scope.assumed_externals (),
            Llvm2lts.Scope.assumed_external_variables (),
            Llvm2lts.Ir.floats_held (),
            Llvm2lts.Ir.floats_seen (),
            Llvm2lts.Ir.externals_widened () )
        in
        Llvm2lts.Scope.note_external "child-f";
        Llvm2lts.Scope.finish_run ();
        Llvm2lts.Ir.finish_run ();
        ( inherited,
          Llvm2lts.Scope.assumed_externals (),
          Llvm2lts.Scope.external_no_effect (),
          Llvm2lts.Ir.floats_held () ))
  in
  Llvm2lts.Scope.start_run ~external_no_effect:false;
  Llvm2lts.Scope.note_external "next-parent-f";
  Llvm2lts.Ir.start_run ~floats_held:false;
  Atomic.set release true;
  let ( ( policy, functions, variables, floats_held, floats_seen,
          externals_widened ),
        child_functions,
        child_policy_after,
        child_floats_after ) =
    Domain.join child
  in
  check "child inherited its parent's external policy" policy;
  check "child inherited only the completed external assumptions"
    (functions = [ "parent-f" ] && variables = [ "parent-v" ]);
  check "child inherited its parent's float policy and output flags"
    (floats_held && floats_seen && externals_widened);
  check "child updates stayed in the child"
    (child_functions = [ "parent-f"; "child-f" ]
    && Llvm2lts.Scope.assumed_externals () = [ "next-parent-f" ]);
  check "finishing the child disabled only the child's policies"
    ((not child_policy_after) && not child_floats_after
    && not (Llvm2lts.Scope.external_no_effect ())
    && not (Llvm2lts.Ir.floats_held ()));
  check "starting the next parent run cleared only its own output flags"
    ((not (Llvm2lts.Ir.floats_seen ()))
    && not (Llvm2lts.Ir.externals_widened ()));
  Printf.printf "%d ok, %d failed\n" (6 - !failures) !failures;
  if !failures <> 0 then exit 1
