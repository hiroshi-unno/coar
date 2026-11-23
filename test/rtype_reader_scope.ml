open Core
open Ast
open Ast.LogicOld

let ready = Atomic.make 0

let worker config env =
  Rtype.set_cgen_config config;
  Rtype.set_renv env;
  Atomic.incr ready;
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done;
  (Rtype.get_cgen_config (), Rtype.get_renv ())

let () =
  let base = Rtype.default_cgen_config in
  let parent_env = Rtype.Env.mk_empty () in
  let left_env =
    Rtype.Env.add_phi (Rtype.Env.mk_empty ()) (Formula.mk_true ())
  in
  let right_env =
    Rtype.Env.add_phi (Rtype.Env.mk_empty ()) (Formula.mk_false ())
  in
  Rtype.set_cgen_config base;
  Rtype.set_renv parent_env;
  let left =
    Domain.spawn (fun () -> worker { base with never_fail = true } left_env)
  in
  let right =
    Domain.spawn (fun () -> worker { base with never_fail = false } right_env)
  in
  let left_config, left_got = Domain.join left in
  let right_config, right_got = Domain.join right in
  if not left_config.never_fail then failwith "left reader lost its config";
  if right_config.never_fail then failwith "right reader lost its config";
  if not (phys_equal left_got left_env) then
    failwith "left reader lost its environment";
  if not (phys_equal right_got right_env) then
    failwith "right reader lost its environment";
  if (Rtype.get_cgen_config ()).never_fail then
    failwith "child changed parent config";
  if not (phys_equal (Rtype.get_renv ()) parent_env) then
    failwith "child changed parent environment";
  printf "6 rtype-reader scope checks, 0 violations\n"
