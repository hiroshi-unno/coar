(* An instrument, not a check: for each input, how many array arguments the
   published instantiation heuristic can account for, and how many it gives up
   on.

   The heuristic's completeness theorem is conditional -- strongly complete
   whenever the walk did not have to give up -- so the give-up count is the one
   number that says whether a failure to answer may be attributed to the index
   set or must be cleared of it.  Nothing else in this tree can report it: the
   module is reached by no configuration, so a corpus run of any size produces
   none of this, and running a solver produces a verdict rather than a reason.

   It solves nothing and parses only, so it costs milliseconds per file and can
   be run on a machine that is busy.  Reading:

     args     array arguments of an abstractable atom, over every clause
     ok       arguments the walk accounted for
     top      arguments it gave up on -- the completeness hypothesis fails here
     idxs     distinct index terms offered, summed over the accounted arguments
     reachable-arrays
              printed with NO-ARRAY-UNKNOWN: how many arrays the LIVE route's
              path rule would find in the same unknowns.  A positive number is
              the gap between the two rules, measured rather than asserted
     live-paths
              printed for a reached file: the same count, so that a change to
              which arrays CAN carry cells -- since 2026-09-24 a curried array
              indexed by a quantified sort can -- is visible on the files the
              abstraction reaches, where the columns above cannot show it
     width    the widest atomic predicate in the file, as a number of distinct
              indices of ONE array observed in ONE atom -- which is exactly what
              an m-cell abstraction can state, so [width > m] says the space
              cannot express a relation the problem writes down
     over-m   atoms wider than the [m] given with -m (default 1)
     <shape>= arguments in which that give-up shape fired.  An argument may give
              up for more than one reason, so these need not sum to [top], and
              the three are repaired in different places: a non-store-chain
              argument is one the rule cannot see the array of at all, an opaque
              use is the array handed whole to a constructor or a predicate, and
              a bound index is one that exists but is not usable where the atom
              stands

   A file with [top] zero is one where the published heuristic is known to offer
   enough indices; a file with [top] positive is one where it is not known to,
   which is a different statement from "the indices are wrong".

   ONE FILE PER PROCESS, and the tool refuses more than one rather than letting
   you find out.  The term representation keeps its datatype and function
   environments as process globals that a frontend overwrites blindly, so
   reading a second input corrupts the first one's sorts -- and the way that
   surfaces here is as a parse failure on the LATER files, which reads exactly
   like "this tool cannot read those inputs".  Measured: 61 of 124 files
   reported unreadable in one process, every one of them fine on its own.

     dune build test/cell_instantiation_census.exe
     for f in benchmarks/CHC/quantified-inv/*.smt2; do \
       ./_build/default/test/cell_instantiation_census.exe "$f"; done *)
open Core
module Silent = Common.Debug.Make ((val Common.Debug.Config.disable))
open Ast
module CA = Preprocessing.CellAbstraction
module CellQual = PCSatCommon.CellQual

let print_none = Silent.print

let census m file =
  (* a path that does not exist must not read as a file that cannot be parsed:
     the two are a typo and a tool limitation, and reporting them alike sends a
     reader to look for the second when it is the first *)
  if not (Sys_unix.file_exists_exn file) then printf "%s\tNO-SUCH-FILE\n" file
  else
  match
    try Some (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true ~skolem_pred:true file)
    with _ -> None
  with
  | None -> printf "%s\tPARSE-ERROR\n" file
  | Some pcsp -> (
      (* the parser returns the raw formula set; the abstraction reads clauses *)
      let pcsp = PCSP.Problem.to_cnf pcsp in
      let exi_senv = PCSP.Problem.senv_of pcsp in
      let targets = CA.targets_of ~m:1 exi_senv in
      (* The live route keys cells on the arrays an unknown can REACH through
         single-constructor selectors, filtered to those a cell can be built
         for; the count needs the argument sorts only.  Computed for every file:
         for one the abstraction never sees it is the gap between the two rules
         (this corpus wraps every array in a tuple), and for one it reaches it is
         what a change to cellability -- a curried array, a quantified-sort
         index -- moves. *)
      let paths =
        Map.Poly.fold exi_senv ~init:0 ~f:(fun ~key:_ ~data:sort acc ->
            acc
            + List.length
                (CellQual.array_paths
                   (List.map (Logic.Sort.args_of sort) ~f:Logic.ExtTerm.to_old_sort)))
      in
      if Map.Poly.is_empty targets then
        (* The abstraction keys on array-SORTED parameters while the live route
           keys on the arrays a predicate can REACH through single-constructor
           selectors, and this corpus wraps every array in a tuple -- so a file
           the abstraction never sees may be one the live route has cells for.
           Counting the paths says which, and needs the argument sorts only. *)
        printf "%s\tNO-ARRAY-UNKNOWN\treachable-arrays=%d\n" file paths
      else
        let args = ref 0 and top = ref 0 and idxs = ref 0 in
        let width = ref 0 and over = ref 0 in
        (* per shape, the number of ARGUMENTS in which it fired; an argument may
           give up for more than one reason, so these need not sum to [top] *)
        let shapes = Hashtbl.Poly.create () in
        Set.iter (PCSP.Problem.clauses_of pcsp) ~f:(fun (_, ps, ns, phi) ->
            let ctx = CA.context_of exi_senv targets ps ns phi in
            (* the arrays this clause's unknowns are abstracted over, by their
               base variable, which is what a width is measured for *)
            let avars =
              Set.to_list (Set.union ps ns)
              |> List.concat_map ~f:(fun atom ->
                     if not (CA.is_target targets atom) then []
                     else
                       List.filter_map (CA.array_args_of exi_senv atom)
                         ~f:(fun (_, arg) ->
                           Option.map (CA.store_chain arg) ~f:fst))
              |> List.dedup_and_sort ~compare:Stdlib.compare
            in
            List.iter (CA.atoms_of phi) ~f:(fun atom ->
                let w, _ = CA.max_width_of ~avars atom in
                if w > !width then width := w;
                if w > m then incr over);
            Set.iter (Set.union ps ns) ~f:(fun atom ->
                if CA.is_target targets atom then
                  List.iter (CA.array_args_of exi_senv atom)
                    ~f:(fun (_, arg) ->
                      incr args;
                      let r = CA.relevant ~arg ~ctx in
                      if CA.top r then (
                        incr top;
                        List.iter r.CA.gave_up ~f:(fun g ->
                            Hashtbl.Poly.update shapes g ~f:(function
                              | None -> 1
                              | Some n -> n + 1)))
                      else idxs := !idxs + List.length r.CA.idxs)));
        let breakdown =
          [ CA.Not_a_store_chain; CA.Opaque_use; CA.Bound_index ]
          |> List.map ~f:(fun g ->
                 sprintf "%s=%d" (CA.str_of_give_up g)
                   (Option.value ~default:0 (Hashtbl.Poly.find shapes g)))
          |> String.concat ~sep:" "
        in
        printf
          "%s\targs=%d\tok=%d\ttop=%d\tidxs=%d\twidth=%d\tover-m=%d\tlive-paths=%d\t%s\n"
          file !args (!args - !top) !top !idxs !width !over paths breakdown)

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ file ] -> census 1 file
  | [ "-m"; n; file ] -> census (Int.of_string n) file
  | [] -> print_endline "usage: cell_instantiation_census.exe [-m N] <file.smt2>"
  | _ :: _ ->
      (* refusing is the whole point: the globals below this make a second file
         in one process corrupt the first one's sorts, and it surfaces as a
         parse failure that reads like a tool limitation *)
      print_endline
        "one file per process: the datatype environment is a process global.  \
         Use:  for f in <files>; do cell_instantiation_census.exe \"$f\"; done";
      exit 2
