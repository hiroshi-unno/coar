(* Every operator the SMT-LIB2 reader declares n-ary must have an application to
   more than two arguments in a benchmark, and this is what says so.

   The reader answers "what arity rule does this operator carry" from one table
   per operator.  A row saying [:chainable] or [:left-assoc] is a claim about
   how an application folds, and a claim that nothing applies is a claim nothing
   checks -- which is how every operator came to be in the binary lists and none
   in the n-ary folds, so that [(= 1 1 1)] and [(- 9 3 2)] were answered with
   "<op> is not bound".  The corpus cannot state this: it has no file that
   systematically applies each operator at its declared arity, and the one that
   does was written as a reproducer and can fall behind the table silently.

   Build and run with
     dune build test/smtlib_arity.exe && ./_build/default/test/smtlib_arity.exe *)

open Core
open SMT

let reproducer = "benchmarks/SMT/simple/nary_operators_sat.smt2"
let ok = ref 0
let violations = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr violations;
    print_endline @@ "FAIL " ^ name)

(* every operator applied to three or more arguments anywhere in the file *)
let rec applied_n_ary acc = function
  | Sexp.Atom _ -> acc
  | Sexp.List ts ->
      let acc =
        match ts with
        | Sexp.Atom op :: (_ :: _ :: _ :: _ as _args) -> Set.add acc op
        | _ -> acc
      in
      List.fold ts ~init:acc ~f:applied_n_ary

let () =
  if not (Sys_unix.file_exists_exn reproducer) then (
    (* reported rather than skipped: a filter that drops a missing input is a
       check that cannot fail *)
    printf "MISSING %s\n" reproducer;
    exit 1);
  let applied =
    List.fold ~init:(Set.empty (module String)) ~f:applied_n_ary
    @@ Sexp.load_sexps reproducer
  in
  let declared =
    List.map Smtlib2.pred_sym2_table ~f:(fun (op, (ar, _)) -> (op, ar))
    @ List.map Smtlib2.fun_sym2_table ~f:(fun (op, (ar, _)) -> (op, ar))
    @ Smtlib2.connective_arity_table
  in
  List.iter declared ~f:(fun (op, ar) ->
      match ar with
      | Smtlib2.Binary -> ()
      | _ ->
          check
            (sprintf "%s is declared n-ary and is applied to three arguments in %s"
               op reproducer)
            (Set.mem applied op));

  (* the reverse direction: an n-ary application in the reproducer whose
     operator no table declares is either a connective the reader hands its
     whole list (and, or, xor, distinct, the quantifiers) or a row that was
     removed and left the file behind *)
  let handed_whole_list =
    Set.of_list
      (module String)
      [ "and"; "or"; "xor"; "distinct"; "assert"; "set-logic"; "check-sat" ]
  in
  Set.iter applied ~f:(fun op ->
      if not (Set.mem handed_whole_list op) then
        check
          (sprintf "%s is applied to three arguments and some table declares it"
             op)
          (List.Assoc.mem declared op ~equal:String.equal));

  printf "%d ok, %d violations\n" !ok !violations;
  if !violations > 0 then exit 1
