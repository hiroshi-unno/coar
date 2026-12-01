open Core
open Ast.LogicOld
module R = PCSatCommon.RelationPin

let int n = T_int.mk_int (Z.of_int n)

let fixed_length_formula () =
  let s = Ast.Ident.Tvar "s" in
  let seq_sort = T_seq.SSeq T_int.SInt in
  let sv = Term.mk_var s seq_sort in
  Formula.mk_forall
    [ (s, seq_sort) ]
    (Formula.or_of
       [
         Formula.neq (T_seq.mk_len T_int.SInt sv) (int 2);
         Formula.eq (T_seq.mk_nth T_int.SInt sv (int 0)) (int 0);
       ])

let unchanged_formula () =
  let x = Ast.Ident.Tvar "x" in
  let xv = Term.mk_var x T_int.SInt in
  Formula.mk_forall [ (x, T_int.SInt) ] (Formula.eq xv (int 0))

let rounds = 2_000

let check_many name expected formula =
  let wrong = ref 0 in
  for _ = 1 to rounds do
    let _, changed = R.expand_fixed_length_binders_changed formula in
    if not (Bool.equal changed expected) then Int.incr wrong
  done;
  (name, !wrong)

let () =
  let changed = fixed_length_formula () in
  let unchanged = unchanged_formula () in
  let d1 = Domain.spawn (fun () -> check_many "changed" true changed) in
  let d2 = Domain.spawn (fun () -> check_many "unchanged" false unchanged) in
  let results = [ Domain.join d1; Domain.join d2 ] in
  List.iter results ~f:(fun (name, wrong) ->
      printf "%s: %d calls, %d wrong local results\n" name rounds wrong);
  let failures = List.sum (module Int) results ~f:snd in
  if failures <> 0 then exit 1
