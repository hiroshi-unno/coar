(* Two domains hammer the process-global structures that solver domains write
   concurrently: [LogicOld.add_dummy_term] (an
   [Atomic] list, formerly read-modify-write without retry) and
   [Evaluator]'s validity cache (a [Hashtbl], formerly unguarded).  Before the
   fix the first lost entries and the second lost or corrupted them; after it
   every entry survives. *)
open Core
open Ast
open Ast.LogicOld

let n = 20_000

exception Miss

let formula i j =
  Formula.mk_atom (T_int.mk_geq (T_int.mk_int (Z.of_int i)) (T_int.mk_int (Z.of_int j)))

let worker d () =
  for i = 0 to n - 1 do
    add_dummy_term (Ident.Tvar (sprintf "stress_%d_%d" d i)) T_int.SInt;
    ignore (Evaluator.is_valid_aux (fun _ -> true) (formula d i))
  done

(* The environment bracket, which no benchmark can state, because the property
   is about two domains and not about any input.  A pass that must REPLACE the
   global datatype and function environments for the duration of a query -- as
   the finite-instantiation preprocessing does -- may be run by only one domain
   at a time, and asks here whether it is alone.  Two things have to hold and
   neither is visible from a verdict: a second taker must be refused while the
   first holds it, and releasing must make it available again.  Getting the
   first wrong lets two domains install datatypes over each other; getting the
   second wrong strands it and silently disables that pass for the rest of the
   process, which costs answers and reports nothing. *)
let check_env_bracket () =
  let first = LogicOld.try_enter_env_bracket () in
  let second_while_held = LogicOld.try_enter_env_bracket () in
  LogicOld.leave_env_bracket ();
  let after_release = LogicOld.try_enter_env_bracket () in
  LogicOld.leave_env_bracket ();
  (* and it must be refused from ANOTHER domain too, which is the case it
     exists for: the single-domain checks above would pass on a plain [ref]
     that the compiler is free to reorder around a domain boundary *)
  let held_across_domains =
    let taken = LogicOld.try_enter_env_bracket () in
    let d = Stdlib.Domain.spawn (fun () -> LogicOld.try_enter_env_bracket ()) in
    let other = Stdlib.Domain.join d in
    LogicOld.leave_env_bracket ();
    taken && not other
  in
  let ok =
    first && (not second_while_held) && after_release && held_across_domains
  in
  printf "env bracket: %s (first=%b second_while_held=%b after_release=%b across_domains=%b)\n"
    (if ok then "ok" else "VIOLATION")
    first second_while_held after_release held_across_domains;
  ok

let () =
  let bracket_ok = check_env_bracket () in
  let ds = List.init 2 ~f:(fun d -> Stdlib.Domain.spawn (worker d)) in
  List.iter ds ~f:Stdlib.Domain.join;
  let terms =
    List.count (get_dummy_term_senv ()) ~f:(fun (Ident.Tvar name, _) ->
        String.is_prefix name ~prefix:"stress_")
  in
  printf "dummy terms: %d of %d\n" terms (2 * n);
  let misses = ref 0 in
  for d = 0 to 1 do
    for i = 0 to n - 1 do
      match Evaluator.is_valid_aux (fun _ -> raise Miss) (formula d i) with
      | _ -> ()
      | exception Miss -> incr misses
      | exception _ -> incr misses
    done
  done;
  printf "cache misses: %d of %d\n" !misses (2 * n);
  (* Both numbers have an expected value -- every dummy term survives and the
     cache loses nothing -- so anything else is a failure and has to be one the
     exit status shows.  Printing it and exiting 0 means a script that runs this
     reports success while the globals are losing entries. *)
  if terms <> 2 * n || !misses > 0 || not bracket_ok then exit 1
