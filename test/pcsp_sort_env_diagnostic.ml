open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let envs : SMT.Problem.envs =
  {
    decl_reading = Synthesize;
    uni_sort = Set.Poly.empty;
    uni_senv = Map.Poly.empty;
    exi_senv = Map.Poly.empty;
    dep_map = Map.Poly.empty;
    kind_map = Map.Poly.empty;
    fenv = Map.Poly.empty;
    lifted_universals = Map.Poly.empty;
    dtenv = Map.Poly.empty;
    candidates = Map.Poly.empty;
  }

let conflicting_formula () =
  let x = Ident.Tvar "same" in
  let p = Ident.Pvar "same" in
  Formula.and_of
    [
      Formula.eq (Term.mk_var x T_int.SInt) (T_int.mk_int Z.zero);
      Formula.mk_atom (Atom.mk_pvar_app p [] []);
    ]

let capture f =
  let stem = Filename_unix.temp_file "pcsp_sort_env_diagnostic" "" in
  let out_path = stem ^ ".out" in
  let err_path = stem ^ ".err" in
  Sys_unix.remove stem;
  Out_channel.flush stdout;
  Out_channel.flush stderr;
  let saved_out = Caml_unix.dup Caml_unix.stdout in
  let saved_err = Caml_unix.dup Caml_unix.stderr in
  let out_fd =
    Caml_unix.openfile out_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  let err_fd =
    Caml_unix.openfile err_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  let result =
    Exn.protect
      ~f:(fun () ->
        Caml_unix.dup2 out_fd Caml_unix.stdout;
        Caml_unix.dup2 err_fd Caml_unix.stderr;
        try Ok (f ()) with exn -> Error exn)
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Out_channel.flush stderr;
        Caml_unix.dup2 saved_out Caml_unix.stdout;
        Caml_unix.dup2 saved_err Caml_unix.stderr;
        List.iter [ saved_out; saved_err; out_fd; err_fd ] ~f:Caml_unix.close)
  in
  let output = In_channel.read_all out_path in
  let error = In_channel.read_all err_path in
  Sys_unix.remove out_path;
  Sys_unix.remove err_path;
  (result, output, error)

let () =
  let result, output, error =
    capture (fun () -> PCSP.Problem.make [ conflicting_formula () ] envs)
  in
  check "duplicate sort key propagates"
    (match result with Error _ -> true | Ok _ -> false);
  check "sort environment leaves stdout empty" (String.is_empty output);
  check "sort environment is written to stderr"
    (String.is_substring error ~substring:"same");
  printf "PCSP sort-environment diagnostic: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
