(* Does [Logic.ExtTerm.str_of] print every symbol and sort that carries sorts
   of its own -- a tuple tester and its negation (whose component sorts are
   printed), and a sort quantified over a sort variable -- without raising?
   The printer of the generic term module is a stub that raises, and a printer
   defined later than the code that calls it leaves that stub in scope there;
   the validator keys each problem clause by its printed form, so such a raise
   ended a whole solve on a valid input whose clauses test a tuple. *)
open Core
open Ast
open Logic

let failures = ref 0
let checks = ref 0

let expect name f =
  incr checks;
  match f () with
  | s -> printf "ok   %s: %s\n" name s
  | exception exn ->
      incr failures;
      printf "FAIL %s: %s\n" name (Exn.to_string exn)

let () =
  let sorts = [ IntTerm.SInt; BoolTerm.SBool ] in
  let x = Ident.Tvar "x" in
  List.iter
    [ ("is_tuple", ExtTerm.IsTuple sorts); ("not_is_tuple", ExtTerm.NotIsTuple sorts) ]
    ~f:(fun (name, sym) ->
      expect name (fun () ->
          ExtTerm.str_of (Term.mk_apps (Term.mk_con sym) [ Term.mk_var x ])));
  let a = Ident.Svar "a" in
  let poly = Sort.mk_forall a (Sort.mk_arrow (Sort.SVar a) (Sort.SVar a)) in
  expect "forall_sort" (fun () -> ExtTerm.str_of_sort poly);
  expect "tuple_of_forall_sort" (fun () ->
      ExtTerm.str_of_sort (TupleTerm.STuple [ IntTerm.SInt; poly ]));
  printf "%d checks, %d failed\n" !checks !failures;
  if !failures > 0 then exit 1
