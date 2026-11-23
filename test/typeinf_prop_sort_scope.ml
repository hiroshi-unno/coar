open Core
open Ast
open Ast.LogicOld

let ready = Atomic.make 0

let worker sort =
  Typeinf.set_prop_sort sort;
  Atomic.incr ready;
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done;
  (Typeinf.get_prop_sort (), Typeinf.sort_of_name (DTEnv.mk_empty ()) "prop")

let is_bool = function T_bool.SBool -> true | _ -> false
let is_real = function T_real.SReal -> true | _ -> false

let () =
  Typeinf.set_prop_sort T_real.SReal;
  let bool_reader = Domain.spawn (fun () -> worker T_bool.SBool) in
  let real_reader = Domain.spawn (fun () -> worker T_real.SReal) in
  let bool_stored, bool_read = Domain.join bool_reader in
  let real_stored, real_read = Domain.join real_reader in
  if not (is_bool bool_stored) then
    failwith "Boolean reader lost its installed prop sort";
  if not (is_bool bool_read) then
    failwith "Boolean reader parsed prop under another reader's mode";
  if not (is_real real_stored) then
    failwith "real reader lost its installed prop sort";
  if not (is_real real_read) then
    failwith "real reader parsed prop under another reader's mode";
  if not (is_real (Typeinf.get_prop_sort ())) then
    failwith "child reader changed the parent prop sort";
  printf "5 prop-sort scope checks, 0 violations\n"
